# Fairness: Rocq roadmap

Status (2026-12-13): steps 1 and 3 to 8 are done. [Exception.v](Exception.v),
[SilLTS.v](SilLTS.v), [VisLTS.v](VisLTS.v), [Traces.v](Traces.v) and
[Refinement.v](Refinement.v) have silent kinds and ✓ and are compiled, and
[LCoalg.v](LCoalg.v) needed no change. [Simulation.v](Simulation.v) is finished, with a ✓ clause
in the game and soundness for traces with ✓; a copy of it compiles against the current files,
but `Simulation.vo` itself had not been rebuilt when this was written. Step 9
([TraceExamples.v](TraceExamples.v)) is next: it has not been updated since 2026-10-28, so it is
expected not to build against the new files (not checked by running the build). Step 2 was
skipped.

History: written 2026-11-26; reorganized 2026-11-27 for a single pass, with decisions 1 to 3;
2026-11-28, fobs as the grounding notion; 2026-11-30, decision 4 (per-class divergence dropped);
2026-12-10, decision 5, which removes the path type, fobs on runs and the fair simulation from
the main line, and moves `Fair` from a deferred track onto it; 2026-12-11, decision 6 (no mixed
pairs, so [Sig.v](Sig.v) goes back to its earlier label set) and decision 7 (no protocol is
required to accept anything; being live is a property, with its own step 17); 2026-12-13,
decision 8 (`refines` relates systems with different kind types).

This file is the companion to the plan, which describes the design; this file says in which
order to build it.

## What "single pass" means here

- Each existing file is opened once and left finished. New files are created once, in
  `_CoqProject` order. Every decision that affects a file's contents is settled before the pass
  reaches that file.
- Silent kinds and ✓ are added to each existing file in the same visit: ✓ goes straight into
  `Tsil`, `Tvis` and `Tr`, with no temporary trace type.
- The build is broken from step 5 until step 9, while the existing files downstream of
  [VisLTS.v](VisLTS.v) are updated in order. During that stretch, compile file by file, e.g.
  `perl -e 'alarm 590; exec @ARGV' make comobj/TraceExamples.vo`. After step 9 the whole
  existing development builds again.

## Principles

- Silent kinds are structured: a silent step carries its kind (its class, or none) in the label
  type itself, not through a predicate on labels. Silent kinds are encoded as `option K`:
  `ex None` is an untagged silent step and `ex (Some k)` a silent step of class k.
- Exceptions are more general than silent steps, so [Exception.v](Exception.v) defines no
  notations for silent steps. Each notation is defined in the file where it makes sense.
- New code builds on [Exception.v](Exception.v). [SilEvents.v](SilEvents.v) is kept as a legacy
  file for the code that already uses it.
- Steps 1 to 12 work at the level of communicating objects: a single label set and a coalgebra
  α : S → convex_set (Tsil (K, E) S), with no signatures and no arrow A ⊸ B. Fairness, the
  scheduler and `Fair` are general infrastructure for labelled transition systems with classes.
  Signatures, composition and live protocols come after (steps 13 to 17).
- State things over `α : S -> convex_set (Tsil (K, E) S)` where possible, as `sil_star` and
  `diverges` already do, rather than over the `SilLTS` record.
- There are no runs as data. Label sequences are elements of `Tr`, obtained with the existing
  `traces` from the system with every step made visible (step 10).
- Fairness is defined by a predicate; ℕ appears only in `Sched`, which is one realization
  (step 12). No definition outside step 12 mentions deadlines.
- Names already in the compiled files are fixed. Other names below (files, types, constructors,
  definitions) are placeholders, to be confirmed before writing code.

## Working conventions

- Build under a time limit (see above). New files go into `_CoqProject` after the files they
  import; the final order is listed at the end.
- Fixpoints are opaque: state an unfolding lemma (like `diverges_unfold`) and a
  coinduction/induction principle for every `gfp`/`lfp`, and work through those.
- To unfold a hypothesis `H : sim_ α β true s t`, write `apply (proj1 sim_unfold) in H` or
  `rewrite sim_unfold in H`. `apply sim_unfold in H` uses the lemma right to left and fails with
  "Cannot infer the implicit parameter β": the hypothesis is a `gfp` of the coinduction library,
  which unfolds to a `forall` over the chain, and `apply … in` matches its conclusion. Folding
  with `apply sim_unfold in H` is fine.
- Follow the typeclass discipline for every new or changed carrier (`Tr` with ✓, deadline
  states): carrier Externs for DCPO-like classes, bot-lemmas in both forms, run the probes in
  `structures/TypeclassProbes.v`.
- Within a file, skeleton first (definitions with empty bodies, lemma statements with
  `Admitted`), then fill in.

## Decisions

### Made

1. Silent kinds and the exception type.
   - `Exc` lives in its own file, [Exception.v](Exception.v), which imports `structures.Posets`
     for `;;`. It is used by all new code.
   - The core is term-level, as ordinary polymorphic definitions, because classes vary at the
     term level (protocol records, relabelling, composites).
   - `Exc K L := ev (l : L) | ex (e : K)`, exceptions first.
   - Functorial action: `ex_fmap` on exceptions and `ev_fmap` on events, each with identity and
     composition laws.
   - Monad structure for fixed K: `exc_ext`, `exc_kl_compose g f := f ;; exc_ext g`,
     `exc_kl_emb`, with the monad and Kleisli laws. Laws are stated at the level of functions
     with `;;`, mirroring the set monad in
     [structures/SemiLattices.v](../structures/SemiLattices.v).
   - `ex_fmap` is a monad morphism: `ex_fmap_ev` and `ex_fmap_ext`. Relabelling kinds relies on
     this.
   - Silent kinds are `option K`, with no wrapper type.
   - `Sil L` becomes an abbreviation for `Exc (option Empty_set) L`. [SilEvents.v](SilEvents.v)
     stays as a legacy file: its only change is that abbreviation (step 2, not yet done).
   - Notations live where they make sense, not in Exception.v (see Principles).
2. The label category for systems with kinds is graded, with total kind maps.
   - Objects are pairs (K, E). A morphism (K, E) → (K′, E′) is a total map K → K′ on kinds
     together with a map E → Exc (option K′) E′ on events.
   - It is `ExcBase`, a `Category` module in Exception.v, with
     `compose g f := (fst f ;; fst g, snd f ;; graded_exc_ext g)`: it relabels the kinds of the
     first map's silent results, then extends with `exc_ext`.
   - Plain maps embed into it through `ExcEmb`, a functor from `Prod SET SET`. `TsilF`'s map
     and pure relabellings go through this embedding.
   - It is the label category that `LCoalg` is instantiated with for silent systems, and
     `TsilF : Bifunctor ExcBase PPoset PPoset`.
   - Set_ε is its full subcategory at K = Empty_set, matching `Sil = Exc (option Empty_set)`.
   - With total kind maps, forgetting kinds (ɛ[k] ↦ ɛ[∅]) is not a morphism of this category,
     because there is no map K → Empty_set. Saturation does not need it to be: it splices every
     silent step directly in `vstep`. Classes are relabelled along total maps where needed, for
     instance in the unit and associativity laws of composition.
3. Completion (✓) is a case of the shapes, not a label.
   - `Tsil` and `Tvis` have a ✓ summand, and `Tr` has a ✓ constructor, with no temporary trace
     type (all done). This is the drafts' Σ = {⊥, ✓}.
   - The cases are ordered ↺, ✓, then the steps (2026-12-11): `Tsil` and `Tvis` are
     `lift (unit + step)`, so ✓ is `lift_el (inl tt)` and a case analysis gives the two cases with
     no successor state first. `Tr` lists its constructors in the same order: `Tr_div`,
     `Tr_done`, `Tr_step`.
   - ✓ is the third way a run can end, besides `↺` and going on forever. Finite fair runs that
     stop at rest need it: without it they would read as divergence (`t ⋅ ↺`) or vanish, since a
     state with no transitions has no traces.
   - As a summand, label maps cannot hide or rename it, composition handles it by one rule (the
     composite offers ✓ only if both sides do), and "✓ only at the end" holds by typing. In
     `Tr_lce`, ✓ is maximal, with only `↺` below it.
   - Rejected: ✓ as an ordinary label (E + 1, with a sink that repeats ✓ forever).
4. Per-class divergence is dropped.
   - Classes serve fairness only and are never observed. Observations are fair traces with ✓
     and ↺ (divergence of the whole system), so refinement needs no relabelling map.
   - The paper's per-agent ÷ is recovered at the embedding (step 19). Fair traces already show
     which calls are never answered.
   - Consequences: there are no markers anywhere and `Tr` needs no marker summand.
   - See plan §16 for what was tried.
5. The two-layer design (2026-12-10, plan §0).
   - Layer 1: protocols with classes. Every step records the class it serves, every
     state the classes it enables, and ✓ is offered exactly where none is enabled. Fairness is a
     predicate on sequences of entries.
   - Layer 2: `Sched` and `Fair`. `Fair σ` is a plain system whose `traces (louden _)` are the
     fair traces of σ (the realization theorem).
   - Refinement is inclusion of fair traces. By the realization theorem it is the existing
     `refines` between `Fair σ` and `Fair σ′`.
   - Removed from the roadmap: the path type and `is_run`, fobs on runs, the fair simulation as
     the way to prove refinement, and the deferred track (its `Fair` is now step 12).
   - ✓ has a single source: it is a transition of the coalgebra, present exactly at the states
     at rest. The earlier "run that stops by choice" is gone.
6. No mixed pairs (2026-12-11, plan §1).
   - The labels of σ : A ⊸ B are the drafts' [A & B]: one-sided events and same-sign pairs.
     Joins (A⁺×B⁻) and all-own pairs (A⁻×B⁺) are excluded, so every pair is a relay and every
     own visible move is one-sided.
   - In Rocq the label set is `[A && B]`, the flattened product signature
     (A⁻ && B⁻) + (A⁺ && B⁺), in which a mixed pair cannot be written. This is what
     [Sig.v](Sig.v) had before commit 9f3c175 (2026-11-27), which replaced it by the full
     product `[A] && [B]`. Step 13 restores it.
   - Consequences: a step has at most one initiator and serves at most one class; a classed
     composite step is silent or has a one-sided Own label; the synchronous replication example
     is gone; the IOA embedding of shared outputs changes (step 19).
7. Acceptance is a property, not a requirement (2026-12-11, plan §3 and §7).
   - A protocol may refuse a move of a neighbour. An owed move that is refused forever makes
     the run unfair, so the run is discarded. There are no dead states, no reserved class and no
     ⟨T⟩.
   - The category, the composition lemma and refinement need no condition on protocols.
   - `live` is a property: every reachable state accepts every move of a neighbour, and from
     every reachable state the protocol can choose its own moves so that the run is fair,
     whatever its neighbours do. It is preserved by composition and rules out magic. It is asked
     of the implementation side of a refinement.
   - `Atomic(T) = T ; cc`, where T refuses calls while it is busy.
   - The version of 2026-12-10 required every protocol to accept everything and used dead
     states in atomic cores. The two have the same power (plan §16).
8. `refines` relates systems with different kind types (2026-12-13; formerly open decision 5).
   - `refines α β` is stated for `α : SilLTS (Kα, E) Sα` and `β : SilLTS (Kβ, E) Sβ`: the same
     events, any two kind types. `louden` forgets kinds, so both sides become visible systems
     over E and their traces are compared directly.
   - Reflexivity and transitivity are proved at that generality.
   - Consequence: `Fair σ` and `Fair σ′`, which come from protocols with unrelated class sets,
     are compared by `refines` as they are. `Fair` does not have to erase kinds.

### Still open

1. Choice. Sequences are data, while transitions are facts in `Prop`. Building a sequence from
   existence proofs requires a choice principle. This is needed in the bridge lemma (step 10,
   from loudened traces to sequences) and in the realization theorem (step 12, where a deadline
   is the distance to the next discharge). `structures/DCPOExtra.v`, which the comobj files
   already import, uses `Stdlib.Logic.ClassicalEpsilon` and `ClassicalChoice`, so this would add
   no axiom to the development. To confirm before step 10.
2. Pointed state spaces with discrete components. The states of `Fair` are pairs of a state and
   a deadline function K → ℕ, and deadlines are discrete, so the pair needs a pointed
   construction that fits the typeclass discipline. Settle it before step 12.
3. The encoding of classed systems (plan §4, §15). Proposed:
   - the events of a classed system over (K, L) are `option K * L`, so a visible step records
     the class it serves, and a silent step records it in its tag;
   - `en : S -> set K` is a field of the record, with well-formedness conditions: every class
     served by a step leaving s is in `en s`, and ✓ is offered at s iff `en s` is empty. The
     converse is not required: in a composite, a class whose move the other side refuses is
     enabled with no step serving it;
   - a constructor derives both from a system and a class map on its labels, for base
     protocols.

   The alternative, a class map on labels only, does not cover composites, where the class of a
   visible step is not determined by its label. Settle it before step 11.
4. One class per step, or a set (plan §15). The roadmap assumes at most one. Settle it before
   step 11.
5. Settled on 2026-12-13: see decision 8. The numbers of the other open decisions are kept.
6. How an explicit ↺ transition of one component composes (plan §15). Settle it before step 15.
7. Whether class sets are required to be countable (plan §15). Only step 17 needs it.
8. How composition is defined on `[A && B]` (plan §15). The drafts give two routes in
   `Untitled.txt`: Approach I defines composition once on signatures and transports it, and
   Approach II uses windowed label objects. A third is to embed `[A && B]` into the full product
   `[A] && [B]`, compose there with the plain table, and show that the result has no mixed pair
   (polarity coherence). Settle it before step 14.
9. The exact form of the second condition of `live` (plan §7, §15). It is a game: the protocol
   must be able to keep its run fair whatever its neighbours do. Candidates: a strategy for the
   protocol's own moves; or a restriction of its own moves together with a progress measure that
   inputs cannot increase. Settle it before step 17.

## The pass

### Step 1: [Exception.v](Exception.v) (done)

- Written and compiled: `Exc`, `ex_fmap`, `ev_fmap` and their laws; `exc_ext`,
  `exc_kl_compose`, `exc_kl_emb`; the monad and Kleisli laws; `ex_fmap_ev`, `ex_fmap_ext`;
  `graded_exc_ext`; `ExcBase` (decision 2) with its category laws; `ExcExt`, the faithful functor
  `ExcBase` → `SET` sending (K, E) to `Exc (option K) E`; `ExcEmb`, the embedding of plain maps
  as a functor from `Prod SET SET`.

### Step 2: [SilEvents.v](SilEvents.v) (legacy, not done)

- Nothing done so far depends on it: SilLTS and VisLTS import Exception.v directly. It is needed
  before [Sig.v](Sig.v) is revisited (step 13), which is the only file still importing SilEvents.
- Import Exception.v and replace the inductive `Sil` by the abbreviation
  `Sil L := Exc (option Empty_set) L`. This requires moving `comobj/Exception.v` before
  `comobj/SilEvents.v` in `_CoqProject` (it is currently listed after).
- Its existing notations (`⇑`, `'x`, ɛ) are redefined here for the abbreviated type.
- Keep its Set_ε category (`SilentEventsBase`), product (`silProd`) and coproduct structure
  working on the abbreviated type. No new development goes here.
- Compiles when: SilEvents and Sig build.

### Step 3: [LCoalg.v](LCoalg.v) (done, unchanged)

- It is generic in the label category and the bifunctor, and needed no change.

### Step 4: [SilLTS.v](SilLTS.v) (done)

- Written and compiled: `Tsil (K, E) S` with transitions labelled by `Exc (option K) E` and the
  ✓ summand; `Tsil_map` and `TsilF` over `ExcBase`; the notations ɛ[∅], ɛ[k], `'x`, ✓ and ↺;
  `sil_star`, `sil_plus` and `diverges`, which count every silent step whatever its kind;
  `sil_loop`.
- Added on 2026-12-13, while doing step 8: `sil_star_preorder`, so `reflexivity` and
  `transitivity` work on silent paths; `sil_star_step`; `sil_plus_trans`.

### Step 5: [VisLTS.v](VisLTS.v) (done)

- Written and compiled: `Tvis E S` with the ✓ summand; `TvisF`; `Tsil_copair`, `tvis_tsil`,
  `tsil_tvis`; `vis_step`, `vstep`, `Φ_louden` and `louden`, which splice every silent step
  whatever its kind and pass ✓ through; the `louden_*` lemmas, including `louden_done`;
  `louden_loud`, `louden_idem`.
- `louden` is a least fixpoint by transfinite iteration, so infinite silent branching is
  handled. Step 12 relies on this.

### Step 6: [Traces.v](Traces.v) (done)

- Written and compiled: `Tr` with the constructors `Tr_div`, `Tr_done`, `Tr_step`;
  bisimulation; `Tr_lce`, in which ✓ is related only to itself, so a trace ending in ✓ is
  maximal and prefixing comes from ↺ alone; `Tr_hd`, `Tr_tl`, `Tr_dsup` and the DCPO structure;
  `Tr_unfold` and `Tr_fold` with their pre-continuity; `Tr_ana` and its uniqueness.
- `λ_Tvis_set`, `set_Tvis`, `Φ_traces`, `traces_at` and `traces` with ✓; `traces_at_mem` and
  `traces_at_coind` have the ✓ case.

### Step 7: [Refinement.v](Refinement.v) (done)

- Written and compiled: `refines` as inclusion of `traces (louden α)` in `traces (louden β)`,
  for systems over the same events and any two kind types (decision 8), with `refines_refl` and
  `refines_trans`.

### Step 8: [Simulation.v](Simulation.v) (done)

- Written: the game `simF_` and the simulation `sim_`, `sim`, between systems over the same
  events and any two kind types, as for `refines`. Silent steps of any kind count as silent.
- The ✓ clause: when α offers ✓ at `sα`, β must reach a state offering ✓ by silent steps,
  `exists sβ', β ⊢ sβ -ɛ*-> sβ' /\ β ⊢ sβ' -✓->`. This is the same latitude the visible clause
  gives β. Nothing is required afterwards, since nothing follows ✓. Requiring ✓ at `sβ` itself
  would also be sound, but rejects a β that has silent steps left before it comes to rest.
- `sim_sil_star`, `sim_div_divpres`, `sim_divpres`, `soundness_at`, and `soundness`: a
  simulation gives `refines`. The ✓ case of `soundness_at` follows α's silent path with
  `sim_sil_star` and uses the ✓ clause at the pair reached.
- Still to do: rebuild `Simulation.vo`, which dates from 2026-10-28.

### Step 9: [TraceExamples.v](TraceExamples.v) (next)

- Re-prove the examples with ✓ in the shapes. Their systems have no ✓ transitions, so their
  trace sets should not change.
- Compiles when: the whole existing development builds again and the probes pass.

### Step 10: new file, sequences and observations (placeholder `Sequences.v`)

- `expose α`: the visible system in which every step of α, silent or not, is an event. Its
  `traces` are the label sequences of α. ✓ and ↺ pass through.
- Temporal operators on `Tr`: `ev` (`lfp`) and `alw` (`gfp`), "infinitely often" as
  `alw (ev P)`, suffixes, with unfolding and (co)induction principles.
- `observe`, relating a sequence to a trace: a `gfp` over an inductive layer that skips
  finitely many silent entries before a visible one; an infinite silent tail or ↺ gives ↺; ✓
  gives ✓.
- Bridge lemma: `traces (louden α)` is the set of observations of `traces (expose α)`. It uses
  the `louden_*` lemmas and `traces_at_mem`/`traces_at_coind`; the direction from loudened
  traces to sequences needs open decision 1. It can stay `Admitted` without blocking step 11.
- Compiles when: the file builds (the bridge lemma may still be admitted).

### Step 11: new file, classed systems and fairness (placeholder `Fairness.v`)

- Classed systems, following open decisions 3 and 4: the record, `serves`, `en`, the
  well-formedness conditions, and the constructor from a system and a class map.
- Entries (E, c, v) and the sequences of a classed system, as `traces` of its exposed system
  paired with `en`.
- `fair`: the sequence ends with ✓ or ↺, or every class is infinitely often served or not
  enabled, `forall k, alw (ev (ok_at k)) w`.
- Fair traces: the observations of the fair sequences.
- Refinement ⊑ as inclusion of fair traces, for classed systems with the same labels and any
  class types; reflexivity and transitivity.
- Lemmas: fairness is closed under suffixes; with no classes every sequence is fair and the
  fair traces are `traces (louden α)`.
- Compiles when: the file builds.

### Step 12: new file, the scheduler (placeholder `Sched.v`)

- Deadline states and a pointed state space for them (open decision 2).
- `Sched K`: states `K -> nat`; a step labelled (E, c, E′) requires a smaller deadline for
  every class in E and E′ that c does not serve.
- `Fair`: the classed system run in step with `Sched`, started from every deadline function,
  with ✓ as in the system and no classes. The `trans_pc` obligation.
- Realization theorem, in two parts:
  - the sequences of `Fair α`, with deadlines forgotten, are the fair sequences of α.
    Soundness: an unfair sequence would make a deadline decrease forever. Completeness: take as
    deadline the distance to the next entry that serves or disables the class (open decision 1);
  - `traces (louden (Fair α))` are the fair traces of α, by the bridge lemma of step 10.
- Corollary: α ⊑ α′ iff `refines (Fair α) (Fair α′)`. The simulation of step 8 then proves ⊑.
- Test: the example P of plan §5, whose `Fair` has traces `aⁿ✓`.
- Optional: `inev` and the notion of realization (plan §9), with `Fair` as an instance.
- Compiles when: the file builds with the realization theorem proven, or admitted until open
  decision 1 is settled.

### Step 13: [Sig.v](Sig.v)

- Requires step 2.
- Restore the label section of the version before commit 9f3c175 (decision 6): events of A ⊸ B
  as `[A && B]`, `projL := Prod.p1 + Prod.p1` and `projR := Prod.p2 + Prod.p2`,
  `destruct_lolli_event` with its six cases, the lemmas `projL_ProjR_eq` and `projL_projR_eps`,
  and the `unfold_proj*` tactics.
  - It is not a plain checkout of the old file: that version says `SilentEvents`, which is now
    `SilEvents`. With that renaming applied, the old file differs from the current one only in
    this section and one removed comment. `SilEvents.v` itself has only changed by the renaming
    since.
  - Nothing imports Sig.v today, so nothing else is affected.
- The Own / Relay / Env classifier on `[A && B]`: Own is A⁻ and B⁺, Relay is the pairs, Env is
  A⁺ and B⁻.

### Step 14: new file, label composition

- The synchronize-and-hide table of the drafts on `[A && B]`, following open decision 8, with
  silent kinds propagating through the exception structure. In `ExcBase` this is a morphism into
  the object (kinds of the composite, `[A && C]`).
- A composite step serves the class of the component that initiates it. Lemma: at most one
  component does, and a step that serves a class is silent or has a one-sided Own label
  (plan §1).

### Step 15: new file, protocols and composition

- Protocols: a record bundling the state type, its order, the class type K_σ, and a classed
  system over `[A && B]` (steps 11 and 13). Well-formedness: classes only on own moves. Nothing
  requires a protocol to accept a move (decision 7).
- Composition: pairs of states, classes K_σ + K_τ, the three kinds of steps, `en` as the sum, ✓
  when both sides offer it, no idle steps. A class of one side stays enabled when the other side
  refuses its move.
- The identity: one state, relays only, no classes.
- Lemmas: the identity is neutral and composition is associative, up to renaming of classes.

### Step 16: new file, the composition lemma

- Merge of sequences, synchronized on B.
- The fair sequences of σ ; τ are the merges of a fair sequence of σ and a fair sequence of τ
  that agree on B, where a component that moves finitely often ends with its ✓. The lemma is
  stated for arbitrary protocols.
- Refinement is preserved by composition, so protocols form a category up to refinement.

### Step 17: new file, live protocols

- `accepts`: a state accepts a neighbour's move by a one-sided step or by a relay.
- `live`, following open decision 9: every reachable state accepts every move of a neighbour,
  and from every reachable state the protocol can keep its run fair whatever its neighbours do.
- A protocol that never refuses is live (open decision 7).
- The identity is live, and live protocols are closed under composition.
- A live protocol is free of magic: every finite run extends to a fair one.
- Optional: a protocol that refuses a move has the same fair traces in every context as one
  that accepts it and can never be at rest afterwards (plan §3).

### Step 18: new file, copycats and atomic specifications

- The fair, shared-class and stalling copycats. They are live, and idempotent up to fair-trace
  equivalence.
- A sequential type T as a protocol that refuses calls while it is busy, with the behaviour
  chosen for calls it cannot serve yet (plan §11).
- `T ; cc` is live and has the atomic traces, with the copycat's progress guarantee.
- Linearizability as I ⊑ T ; cc, for a live I.
- The example σ₀ of plan §10: fixed by the copycat, and not live.

### Step 19: new files, examples and embeddings

- Identity, V ; C_fair.
- The IOA embedding (α″ with the dual signature on its source), and agreement with IOA fair
  behaviours for input-enabled automata, with ✓ and ↺ forgotten. A shared output is a one-sided
  move that composition hides; keeping it visible, by a relay on the receiver's side, is still
  to be worked out (plan §12).
- The live linearizability paper's model: each layer's classes are its agents; its traces are
  obtained from fair traces by Funcdiv, which adds ÷_α to each call left pending; the embedding
  commutes with composition.

## Later

- A simulation rule for ⊑ stated on classed systems, in which deadlines are not chosen by hand
  (plan §15). Until then, refinements are proved with the existing simulation on `Fair`, or
  from the composition lemma.
- ⊛, for lock-freedom and wait-freedom (plan §16).

## `_CoqProject` order after the pass

Exception, SilEvents, Sig, LCoalg, SilLTS, VisLTS, Traces, Refinement, Simulation,
TraceExamples, sequences and observations, classed systems and fairness, the scheduler, label
composition, protocols and composition, the composition lemma, live protocols, copycats and
atomic specifications, examples and embeddings.

## Risks

- Step 9 touches the last existing file that uses `Tvis` or `Tr`, TraceExamples, and the build
  stays broken until it is done.
- The bridge lemma (step 10) relates a transfinite least fixpoint (`louden`) to sequences, and
  may be the hardest proof before step 12. It can stay admitted without blocking steps 11
  and 12.
- The realization theorem (step 12) is the link between the two layers. Until it is proven,
  refinement as inclusion of fair traces and `refines` on `Fair` are two different notions.
- Deadline states (open decision 2) must fit the typeclass discipline.
- The encoding of classed systems (open decision 3) decides what steps 11, 12, 14 and 15 state.
- The composition lemma (step 16) is the main proof of layer 1. Everything about composition
  being a congruence depends on it.
- `Fair σ` is not live, and `Fair σ ; Fair τ` is not `Fair (σ ; τ)`. `Fair` must be applied
  last (plan §9); nothing in steps 13 to 18 should compose realized systems.
- The definition of `live` (open decision 9) is a game. It is harder to state and to use in
  Rocq than a condition on single states, and steps 17 and 18 depend on it. With infinitely many
  enabled classes it may also need countability (open decision 7).
- Vacuous refinements are excluded by a hypothesis, not by the model. A theorem that concludes
  something about an implementation from I ⊑ S must assume that I is live.
- Without all-own pairs, an IOA output that the partner consumes and that stays visible outside
  is no longer one step of its sender. The embedding of step 19 has to be reworked.
