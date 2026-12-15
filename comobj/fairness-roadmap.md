# Fairness: Rocq roadmap

Status (2026-12-15): decision 9 removes the silent kinds from the transition systems, in a
second visit to [SilLTS.v](SilLTS.v), [VisLTS.v](VisLTS.v), [Refinement.v](Refinement.v) and
[Simulation.v](Simulation.v) (steps 4, 5, 7 and 8 below). SilLTS is done, in commit ccebad9, and
`make` reports `comobj/SilLTS.vo` as up to date. VisLTS is in progress, with uncommitted
changes. Refinement and Simulation still have kinds. [LCoalg.v](LCoalg.v) and
[Traces.v](Traces.v) are not affected, and [Exception.v](Exception.v) is no longer needed.
[TraceExamples.v](TraceExamples.v) (step 9) has not been updated since 2026-10-28.

History: written 2026-11-26; reorganized 2026-11-27 for a single pass, with decisions 1 to 3;
2026-11-28, fobs as the grounding notion; 2026-11-30, decision 4 (per-class divergence dropped);
2026-12-10, decision 5, which removes the path type, fobs on runs and the fair simulation from
the main line, and moves `Fair` from a deferred track onto it; 2026-12-11, decision 6 (no mixed
pairs, so [Sig.v](Sig.v) goes back to its earlier label set) and decision 7 (no protocol is
required to accept anything; being live is a property, with its own step 17); 2026-12-13,
decision 8 (`refines` relates systems with different kind types); 2026-12-14, decision 9 (the
transition systems have no kinds, and a system with classes is a visible system whose events
carry them; this supersedes decisions 1, 2 and 8) and decision 10 (the class is recorded on
each step and `en` is part of the record; formerly open decision 3); 2026-12-15, decision 11
(the labels are the full product, with forks and joins; this supersedes decision 6 and settles
open decisions 4, 8 and 10).

This file is the companion to the plan, which describes the design; this file says in which
order to build it.

## What "single pass" means here

- Each existing file is opened once and left finished. New files are created once, in
  `_CoqProject` order. Every decision that affects a file's contents is settled before the pass
  reaches that file.
- ✓ went straight into `Tsil`, `Tvis` and `Tr`, with no temporary trace type. The silent kinds
  added in the same visit are the exception to "opened once": decision 9 removes them, in a
  second visit to SilLTS, VisLTS, Refinement and Simulation.
- During the second visit the build is broken downstream of [SilLTS.v](SilLTS.v) until each
  file has been updated, in order. Compile file by file, e.g.
  `perl -e 'alarm 590; exec @ARGV' make comobj/VisLTS.vo`. After step 9 the whole existing
  development builds again.

## Principles

- The transition systems know nothing about classes (decision 9). `SilLTS E` has one silent
  step, `VisLTS E` has none, and `louden`, `traces`, `refines` and the simulation are stated for
  an arbitrary event type.
- A system with classes is a visible system whose events carry them: a set of classes, together
  with a visible label or ɛ. Whether a step is silent is read off its event, and a silent step
  keeps its classes.
- [SilEvents.v](SilEvents.v) is the label category of silent systems, as it was before the
  exception type. No file of the pass needs [Exception.v](Exception.v).
- Steps 3 to 12 work at the level of communicating objects: a single label set and a coalgebra,
  with no signatures and no arrow A ⊸ B. Fairness, the scheduler and `Fair` are general
  infrastructure for labelled transition systems with classes. Signatures, composition and live
  protocols come after (steps 13 to 17).
- State things over `α : S -> convex_set (Tsil E S)` where possible, as `sil_star` and
  `diverges` already do, rather than over the `SilLTS` record.
- There are no runs as data. Label sequences are elements of `Tr`, obtained with the existing
  `traces`: a system with classes already has every step as an event (step 11).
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

1. Superseded by decision 9 (2026-12-14). Silent kinds were carried by an exception type,
   `Exc K L := ev (l : L) | ex (e : K)` in [Exception.v](Exception.v), with its functorial
   actions and monad structure; a silent kind was an `option K`. The file is complete and
   compiled, and nothing in the pass needs it any more.
2. Superseded by decision 9. The label category for systems with kinds was the graded category
   `ExcBase` of Exception.v: objects (K, E), and as morphisms a total map on kinds together with
   a map E → Exc (option K′) E′. Silent systems go back to `SilEvents`, whose morphisms are maps
   E → Sil E′.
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
6. Superseded by decision 11 (2026-12-15). From 2026-12-11 the labels of σ : A ⊸ B were the
   drafts' [A & B], one-sided events and relays only. In Rocq that is `[A && B]`, the flattened
   product signature (A⁻ && B⁻) + (A⁺ && B⁺), which [Sig.v](Sig.v) had before commit 9f3c175
   (2026-11-27) and which step 13 was going to restore.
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
8. Superseded by decision 9. `refines` was stated for two systems over the same events and any
   two kind types (2026-12-13; formerly open decision 5), so that `Fair σ` and `Fair σ′` could
   be compared although their class sets are unrelated. With no kinds, `refines` compares two
   systems over the same events, and `Fair σ` and `Fair σ′` are such systems.
9. The transition systems have no kinds. Classes live in the events of the systems that have
   them (2026-12-14, plan §3 and §13).
   - `Tsil E S` is `lift (unit + Sil E * S)`: ↺, ✓, or a step labelled by a visible event `'x`
     or by ɛ. `Sil` and the label category `SilEvents` are those of
     [SilEvents.v](SilEvents.v). `Tvis E S` does not change.
   - This is the shape from before the exception type (commit 6b5b39a) with ✓ added. It is not a
     plain revert: ✓ and the order of the cases (decision 3) came later and stay. It is the
     current files with `Exc (option K) E` replaced by `Sil E`.
   - A system with classes is a visible system over the events `C * Sil L`: a class component,
     and a visible label or ɛ. `(c, 'x)` is a visible step and `(c, ɛ)` a silent one. For at
     most one class per step, C is `option K`.
   - It is a visible system, and not a silent system over `option K * L`, because the silent
     step of a silent system carries no class, and a hidden move must keep the class it served
     (plan §4).
   - Forgetting classes maps `snd` over the events and gives a silent system over L.
     `Tsil L S` and `Tvis (Sil L) S` are the same carrier, but the two coalgebra records are
     distinct, so the conversion repackages the fields (step 10).
   - `Fair` produces a silent system over L (step 12).
   - Consequences: Exception.v is not needed; decisions 1, 2 and 8 are superseded; `expose` is
     not needed, and the bridge lemma of step 10 is a statement about silent systems alone;
     whether a step carries one class or a set (open decision 4) does not concern steps 3
     to 10.
10. The class is recorded on each step, and `en` is part of the record (2026-12-14; formerly
    open decision 3; plan §3 and §4).
    - A classed system over classes K and labels L is a visible system over `C * Sil L`
      together with `en : S -> set K`.
    - Conditions: every class on a step leaving s is in `en s`, and ✓ is offered at s iff `en s`
      is empty. The converse of the first is not required: in a composite, a class whose move
      the other side refuses is enabled with no step carrying it.
    - Neither piece can be derived in a composite. The class of a visible step is not
      determined by its label, because one label can come from either component. `en` is not
      determined by the steps, because a refused move leaves none.
    - A class map on labels is not part of the record. A constructor builds the classed events
      and `en` from a system and a class map, for systems written by hand.
    - Fairness and the scheduler only ask whether a step serves a class k. Steps 11 and 12 take
      this as a predicate `serves : C -> K -> Prop` (for `option K`, `c = Some k`), so they do
      not depend on open decision 4.
    - Set aside: a dead state in place of `en`, and a class map in place of the class on each
      step (plan §16).
11. The labels of a protocol are the full product (2026-12-15, plan §1, §4 and §10).
    - The labels of σ : A ⊸ B are the one-sided events and all pairs: relays (a⁻, b⁻) and
      (a⁺, b⁺), forks (a⁻, b⁺) and joins (a⁺, b⁻). In Rocq this is `[A] && [B]`, which
      [Sig.v](Sig.v) has today, so step 13 no longer changes the label set.
    - Label composition is the plain table on the product, with no argument about signs. This
      settles open decision 8.
    - A step carries a set of classes: the class component C of decisions 9 and 10 is `set K`,
      with `serves c k := c k`. A composite step carries the classes of both steps. This
      settles open decision 4.
    - The label of a composite step does not say who initiates, so no well-formedness condition
      ties classes to labels. What remains is decision 10's condition that every class on a
      step is enabled.
    - Negation is a morphism: `n_A : A ⊸ A^⊥`, made of forks and joins, with `n_A ; n_{A^⊥}`
      the identity. It is not live.
    - The protocols without forks and joins, with at most one class on a step and only on own
      or silent steps, are a sub-class closed under composition (plan §1). Whether it is defined
      in Rocq is open decision 12.
    - This supersedes decision 6 and settles open decision 10.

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
3. Settled on 2026-12-14: see decision 10.
4. Settled on 2026-12-15: a set (decision 11).
5. Settled on 2026-12-13 (decision 8), and moot since decision 9. The numbers of the other open
   decisions are kept.
6. How an explicit ↺ transition of one component composes (plan §15). Settle it before step 15.
7. Whether class sets are required to be countable (plan §15). Only step 17 needs it.
8. Settled on 2026-12-15: the plain table on the product (decision 11).
9. The exact form of the second condition of `live` (plan §7, §15). It is a game: the protocol
   must be able to keep its run fair whatever its neighbours do. Candidates: a strategy for the
   protocol's own moves; or a restriction of its own moves together with a progress measure that
   inputs cannot increase. Settle it before step 17.
10. Settled on 2026-12-15: forks and joins are part of the model (decision 11).
11. Whether protocols written by hand are restricted: a class only on moves the protocol
    initiates, and at most one class on a step (plan §15). Settle it before step 15.
12. Whether the sub-class without forks and joins is defined in Rocq, with the label set
    `[A && B]` and its inclusion into `[A] && [B]` (decision 11). It is needed only if results
    are wanted for that sub-class.

## The pass

### Step 1: [Exception.v](Exception.v) (done, no longer needed)

- Written and compiled: `Exc`, `ex_fmap`, `ev_fmap` and their laws; `exc_ext`,
  `exc_kl_compose`, `exc_kl_emb`; the monad and Kleisli laws; `ex_fmap_ev`, `ex_fmap_ext`;
  `graded_exc_ext`; `ExcBase` with its category laws; `ExcExt`, the faithful functor
  `ExcBase` → `SET` sending (K, E) to `Exc (option K) E`; `ExcEmb`, the embedding of plain maps
  as a functor from `Prod SET SET`.
- Since decision 9, no file of the pass imports it once steps 4 and 5 are redone. Whether it
  stays in the repository and in `_CoqProject` is not decided.

### Step 2: [SilEvents.v](SilEvents.v) (nothing to do)

- The change planned here, replacing the inductive `Sil` by an abbreviation over `Exc`, is
  cancelled by decision 9.
- The file is used as it is; it has not changed since commit 6b5b39a. It provides `Sil` with
  `'x` and ɛ, the category `SilEvents` whose morphisms are maps E → Sil E′, and the product
  `silProd`. It is the label category of [SilLTS.v](SilLTS.v) again (step 4), and
  [Sig.v](Sig.v) already uses it.

### Step 3: [LCoalg.v](LCoalg.v) (done, unchanged)

- It is generic in the label category and the bifunctor, and needed no change.

### Step 4: [SilLTS.v](SilLTS.v) (done)

- Written and compiled, with the second visit of decision 9 done in commit ccebad9:
  `Tsil E S := lift (unit + Sil E * S)`, with transitions labelled by a visible event `'x` or
  by ɛ, and the ✓ summand; `Tsil_map` and `TsilF` over `SilEvents`, and `SilLTS` as
  `LCoalg SilEvents TsilF`; the notations for ✓ and ↺; `sil_star`, `sil_plus`, `diverges` and
  `sil_loop`; `sil_star_preorder`, `sil_star_step` and `sil_plus_trans`.

### Step 5: [VisLTS.v](VisLTS.v) (done with kinds; second visit in progress)

- Current state, compiled: `Tvis E S` with the ✓ summand; `TvisF`; `Tsil_copair`, `tvis_tsil`,
  `tsil_tvis`; `vis_step`, `vstep`, `Φ_louden` and `louden`, which splice every silent step
  whatever its kind and pass ✓ through; the `louden_*` lemmas, including `louden_done`;
  `louden_loud`, `louden_idem`.
- Second visit (decision 9): `Tvis` and `TvisF` do not change. Everything that mentions `Tsil`
  loses the kind type and has one silent case where it now has two: `Tsil_copair`, `tvis_tsil`,
  `tsil_tvis`, `VisLTS_to_SilLTS`, `vis_step`, `vstep`, `Φ_louden`, `louden` and the `louden_*`
  lemmas. No statement changes otherwise.
- `louden` is a least fixpoint by transfinite iteration, so infinite silent branching is
  handled. Step 12 relies on this.
- Compiles when: VisLTS builds.

### Step 6: [Traces.v](Traces.v) (done)

- Written and compiled: `Tr` with the constructors `Tr_div`, `Tr_done`, `Tr_step`;
  bisimulation; `Tr_lce`, in which ✓ is related only to itself, so a trace ending in ✓ is
  maximal and prefixing comes from ↺ alone; `Tr_hd`, `Tr_tl`, `Tr_dsup` and the DCPO structure;
  `Tr_unfold` and `Tr_fold` with their pre-continuity; `Tr_ana` and its uniqueness.
- `λ_Tvis_set`, `set_Tvis`, `Φ_traces`, `traces_at` and `traces` with ✓; `traces_at_mem` and
  `traces_at_coind` have the ✓ case.
- Not affected by decision 9: it works on visible systems and mentions no silent step. It only
  has to be rebuilt after step 5.

### Step 7: [Refinement.v](Refinement.v) (done with kinds; second visit to do)

- Current state, compiled: `refines` as inclusion of `traces (louden α)` in `traces (louden β)`,
  for systems over the same events and any two kind types, with `refines_refl` and
  `refines_trans`.
- Second visit (decision 9): `α : SilLTS E Sα` and `β : SilLTS E Sβ`, with no kind types.
- Compiles when: Refinement builds.

### Step 8: [Simulation.v](Simulation.v) (done with kinds; second visit to do)

- Current state, compiled: the game `simF_` and the simulation `sim_`, `sim`, between systems
  over the same events and any two kind types, as for `refines`. Silent steps of any kind count
  as silent.
- The ✓ clause: when α offers ✓ at `sα`, β must reach a state offering ✓ by silent steps,
  `exists sβ', β ⊢ sβ -ɛ*-> sβ' /\ β ⊢ sβ' -✓->`. This is the same latitude the visible clause
  gives β. Nothing is required afterwards, since nothing follows ✓. Requiring ✓ at `sβ` itself
  would also be sound, but rejects a β that has silent steps left before it comes to rest.
- `sim_sil_star`, `sim_div_divpres`, `sim_divpres`, `soundness_at`, and `soundness`: a
  simulation gives `refines`. The ✓ case of `soundness_at` follows α's silent path with
  `sim_sil_star` and uses the ✓ clause at the pair reached.
- Second visit (decision 9): the kind types `Kα` and `Kβ` go, and a silent step is ɛ. The
  game, the ✓ clause and the lemmas keep their statements.
- Compiles when: Simulation builds.

### Step 9: [TraceExamples.v](TraceExamples.v)

- Not updated since 2026-10-28, and not listed in `_CoqProject`. It is updated once, after the
  second visit, so it never sees the kinds.
- Re-prove the examples with ✓ in the shapes. Their systems have no ✓ transitions, so their
  trace sets should not change.
- Compiles when: the whole existing development builds again and the probes pass.

### Step 10: new file, sequences and observations (placeholder `Sequences.v`)

- The conversion between a silent system over E and a visible system over `Sil E`, in both
  directions. The carriers `Tsil E S` and `Tvis (Sil E) S` coincide, but the two records are
  distinct, so each direction repackages the fields. Seen as a visible system, a silent system
  has every step as an event, and its `traces` are its label sequences, in `Tr (Sil E)`. This
  replaces `expose`.
- Temporal operators on `Tr`: `ev` (`lfp`) and `alw` (`gfp`), "infinitely often" as
  `alw (ev P)`, suffixes, with unfolding and (co)induction principles.
- `observe`, relating a sequence in `Tr (Sil E)` to a trace in `Tr E`: a `gfp` over an inductive
  layer that skips finitely many ɛ entries before a visible one; an infinite silent tail or ↺
  gives ↺; ✓ gives ✓.
- Bridge lemma: for a silent system α, `traces (louden α)` is the set of observations of the
  traces of α seen as a visible system. It uses the `louden_*` lemmas and
  `traces_at_mem`/`traces_at_coind`; the direction from loudened traces to sequences needs open
  decision 1. It can stay `Admitted` without blocking step 11.
- Compiles when: the file builds (the bridge lemma may still be admitted).

### Step 11: new file, classed systems and fairness (placeholder `Fairness.v`)

- Classed systems, following decision 10: a record with a visible system over `C * Sil L`,
  `en : S -> set K` and the two conditions, parametrized by `serves : C -> K -> Prop`. How the
  conditions treat the bottom state is fixed here.
- The constructor from a system and a class map on its labels, for systems written by hand.
- Forgetting classes: `snd` mapped over the events, then the conversion of step 10, giving a
  silent system over L.
- Entries (E, c, v) and the sequences of a classed system: its `traces` as a visible system,
  with `en` of the state each step leaves paired into the event. This is a relabelling that
  depends on the state.
- `fair`: the sequence ends with ✓ or ↺, or every class is infinitely often served or not
  enabled, `forall k, alw (ev (ok_at k)) w`.
- Fair traces: the observations of the fair sequences, with E and c dropped.
- Refinement ⊑ as inclusion of fair traces, for classed systems with the same labels and any
  class types; reflexivity and transitivity.
- Lemmas: fairness is closed under suffixes; with no classes every sequence is fair and the
  fair traces are `traces (louden _)` of the system with its classes forgotten.
- Compiles when: the file builds.

### Step 12: new file, the scheduler (placeholder `Sched.v`)

- Deadline states and a pointed state space for them (open decision 2).
- `Sched K`: states `K -> nat`; a step labelled (E, c, E′) requires a smaller deadline for
  every class in E and E′ that c does not serve.
- `Fair`: the classed system run in step with `Sched`, started from every deadline function,
  with ✓ as in the system. It is a silent system over L: an event `(c, x)` keeps only `x`. The
  `trans_pc` obligation.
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

- The label set stays `[A] && [B]` (decision 11). `projL`, `projR`, `destruct_lolli_event`, the
  lemmas `projL_ProjR_eq` and `projL_projR_eps`, and the `unfold_proj*` tactics are used as they
  are. Nothing imports Sig.v today.
- A classifier of labels by kind: one-sided Own (A⁻, B⁺), one-sided Env (A⁺, B⁻), relay, fork
  and join. It describes protocols written by hand; for a composite the label does not say who
  initiates (plan §4).
- Optional (open decision 12): the label set `[A && B]` of the version before commit 9f3c175,
  with its inclusion into `[A] && [B]`.

### Step 14: new file, label composition

- The synchronize-and-hide table on the product (decision 11): two labels with the same B move
  give an element of `Sil ([A] && [C])`, made of the A part of the first and the C part of the
  second, which is ɛ when the B move was all there was.
- On classed events: two steps synchronize on the B move alone. Their class components are not
  compared, since they belong to different class types. The composite step carries the classes
  of both, as a set over K_σ + K_τ.
- Optional (open decision 12): labels of `[A && B]` and `[B && C]` compose to a label of
  `[A && C]`.

### Step 15: new file, protocols and composition

- Protocols: a record bundling the state type, its order, the class type K_σ, and a classed
  system over `[A] && [B]` (steps 11 and 13), so its events are `set K_σ * Sil ([A] && [B])`.
  There is no well-formedness condition beyond decision 10 (see open decision 11). Nothing
  requires a protocol to accept a move (decision 7).
- Composition: pairs of states, classes K_σ + K_τ, the three kinds of steps, `en` as the sum, ✓
  when both sides offer it, no idle steps. A class of one side stays enabled when the other side
  refuses its move.
- The identity: one state, relays only, no classes.
- The negation `n_A : A ⊸ A^⊥`: one state, a fork for each A⁻ event, a join for each A⁺ event,
  no classes.
- Lemmas: the composite is a protocol, that is, the conditions of decision 10 are preserved;
  the identity is neutral and composition is associative, up to renaming of classes;
  `n_A ; n_{A^⊥}` is the identity.

### Step 16: new file, the composition lemma

- Merge of sequences, synchronized on B.
- The fair sequences of σ ; τ are the merges of a fair sequence of σ and a fair sequence of τ
  that agree on B, where a component that moves finitely often ends with its ✓. The lemma is
  stated for arbitrary protocols.
- Refinement is preserved by composition, so protocols form a category up to refinement.

### Step 17: new file, live protocols

- `accepts`: a state accepts a neighbour's move by a one-sided step or by a relay. Taking it
  only in a join does not count.
- `live`, following open decision 9: every reachable state accepts every move of a neighbour,
  and from every reachable state the protocol can keep its run fair whatever its neighbours do.
- A protocol written by hand that never refuses is live (open decision 7).
- The identity is live, and live protocols are closed under composition.
- `n_A` is not live.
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
  move that composition hides. One that stays visible is a fork of its sender; the details are
  still to be worked out (plan §12).
- The live linearizability paper's model: each layer's classes are its agents; its traces are
  obtained from fair traces by Funcdiv, which adds ÷_α to each call left pending; the embedding
  commutes with composition.

## Later

- A simulation rule for ⊑ stated on classed systems, in which deadlines are not chosen by hand
  (plan §15). Until then, refinements are proved with the existing simulation on `Fair`, or
  from the composition lemma.
- ⊛, for lock-freedom and wait-freedom (plan §16).

## `_CoqProject` order after the pass

SilEvents, Sig, LCoalg, SilLTS, VisLTS, Traces, Refinement, Simulation, TraceExamples, sequences
and observations, classed systems and fairness, the scheduler, label composition, protocols and
composition, the composition lemma, live protocols, copycats and atomic specifications, examples
and embeddings.

Today the comobj entries are SilEvents, Exception, Sig, LCoalg, SilLTS, VisLTS, Traces,
Refinement and Simulation. Exception.v can stay where it is: nothing after it will import it.

## Risks

- The second visit (steps 4, 5, 7 and 8) reopens finished files. It removes cases and changes no
  statement, but every proof that takes a silent label apart has to be touched again.
- Step 9 touches the last existing file that uses `Tvis` or `Tr`, TraceExamples.
- The bridge lemma (step 10) relates a transfinite least fixpoint (`louden`) to sequences, and
  may be the hardest proof before step 12. It can stay admitted without blocking steps 11
  and 12.
- The realization theorem (step 12) is the link between the two layers. Until it is proven,
  refinement as inclusion of fair traces and `refines` on `Fair` are two different notions.
- Deadline states (open decision 2) must fit the typeclass discipline.
- The conversion between silent systems over E and visible systems over `Sil E` (step 10) sits
  under every later step. The carriers coincide but the records do not, so it has to be checked
  that the typeclass instances found for one are found for the other.
- Pairing `en` into the events (step 11) is a relabelling that depends on the state. Its
  pre-continuity has to be checked for state spaces that are not flat.
- The composition lemma (step 16) is the main proof of layer 1. Everything about composition
  being a congruence depends on it.
- `Fair σ` is not live, and `Fair σ ; Fair τ` is not `Fair (σ ; τ)`. `Fair` must be applied
  last (plan §9); nothing in steps 13 to 18 should compose realized systems.
- The definition of `live` (open decision 9) is a game. It is harder to state and to use in
  Rocq than a condition on single states, and steps 17 and 18 depend on it. With infinitely many
  enabled classes it may also need countability (open decision 7).
- Vacuous refinements are excluded by a hypothesis, not by the model. A theorem that concludes
  something about an implementation from I ⊑ S must assume that I is live.
- With forks and joins a label does not say who initiates (decision 11). A lemma that reads
  ownership off a label holds for protocols written by hand, or for the sub-class without forks
  and joins, and not for composites in general.
- Events contain a set of classes and are compared with `eq`, so equal sets have to be equal as
  terms. Set extensionality is already used in `structures/DCPOCDLs.v`.
