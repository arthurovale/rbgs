# Fairness: Rocq roadmap

Status (2026-12-03): step 1 done and compiled ([Exception.v](Exception.v)), except for its
position in `_CoqProject`; step 4 started ([SilLTS.v](SilLTS.v) builds on Exception.v, with ✓);
step 2 not done. Written 2026-11-26, reorganized 2026-11-27
for a single pass, updated 2026-11-27 with decisions 1 to 3, 2026-11-28 (fobs is the grounding
notion, a fair simulation sound for it is on the main line, and Fair_p moves to a deferred
track), and 2026-11-30 with decision 4 (per-class divergence is dropped: classes serve fairness
only, and observations are fair traces with ✓ and ↺). Companion to
[fairness-plan.md](fairness-plan.md), which describes the design; this file says in which order
to build it.

## What "single pass" means here

- Each existing file is opened once and left finished. New files are created once, in
  `_CoqProject` order. Every decision that affects a file's contents is settled before the pass
  reaches that file.
- Silent kinds and ✓ are therefore added to each existing file in the same visit: ✓ goes
  straight into `Tsil`, `Tvis` and `Tr`, with no temporary trace type.
- The fair simulation goes into a new file, so [Simulation.v](Simulation.v) is visited once.
- fobs is the grounding notion, and refinement is proved with a fair simulation that is sound for
  it (step 12). Fair_p forms a deferred track, whose goal is to show that ordinary refinement and
  simulation applied to `Fair_p _` agree with the main line. Signatures and protocols still come
  last on the main line.
- The build is broken from step 2 until step 11, while the existing files downstream of
  [SilEvents.v](SilEvents.v) are updated in order. During that stretch, compile file by file,
  e.g. `perl -e 'alarm 590; exec @ARGV' make comobj/SilLTS.vo`. After step 11 the whole existing
  development builds again.

## Principles

- Silent kinds are structured: a silent step carries its kind (its class, or none) in the label
  type itself, not through a predicate on labels. Silent kinds are encoded as `option K`:
  `ex None` is an untagged silent step and `ex (Some k)` a silent step of class k.
- Exceptions are more general than silent steps, so [Exception.v](Exception.v) defines no
  notations for silent steps. Each notation is defined in the file where it makes sense.
- New code builds on [Exception.v](Exception.v). [SilEvents.v](SilEvents.v) is kept as a legacy
  file for the code that already uses it.
- Steps 1–12 and the deferred track work at the level of communicating objects: a single label
  set E and a coalgebra α : S → convex_set (Tsil (K, E) S), with no signatures and no arrow
  A ⊸ B. Everything there is general infrastructure for labelled transition systems with silent
  kinds and classes, and, in the deferred track, budgets.
- State things over `α : S -> convex_set (Tsil (K, E) S)` where possible, as `sil_star` and
  `diverges` already do, rather than over the `SilLTS` record, so the same lemmas apply to
  budgeted systems.
- Names already in [Exception.v](Exception.v) are fixed. Other names below (files, types,
  constructors, definitions) are placeholders, to be confirmed before writing code.

## Working conventions

- Build under a time limit (see above). New files go into `_CoqProject` after the files they
  import; the final order is listed at the end.
- Fixpoints are opaque: state an unfolding lemma (like `diverges_unfold`) and a
  coinduction/induction principle for every `gfp`/`lfp`, and work through those.
- Follow the typeclass discipline for every new or changed carrier (`Tsil`/`Tvis` with kinds and
  ✓, budget states): carrier Externs for DCPO-like classes, bot-lemmas in both forms, run the
  probes in `structures/TypeclassProbes.v`.
- Within a file, skeleton first (definitions with empty bodies, lemma statements with
  `Admitted`), then fill in.

## Decisions

### Made

1. Silent kinds and the exception type.
   - `Exc` lives in its own file, [Exception.v](Exception.v), which imports `structures.Posets`
     for `;;`. It is used by all new code from now on.
   - The core is term-level, as ordinary polymorphic definitions, because classes vary at the
     term level (protocol records, relabelling, composites).
   - `Exc K L := ev (l : L) | ex (e : K)`, exceptions first.
   - Functorial action: `ex_fmap` on exceptions and `ev_fmap` on events, each with identity and
     composition laws.
   - Monad structure for fixed K: `exc_ext`, `exc_kl_compose g f := f ;; exc_ext g`,
     `exc_kl_emb`, with `exc_monad_runital`, `exc_monad_lunital`, `exc_monad_assoc` and
     `exc_kl_compose_id_left`, `exc_kl_compose_id_right`, `exc_kl_compose_assoc`. Laws are stated
     at the level of functions with `;;`, mirroring the set monad in
     [structures/SemiLattices.v](../structures/SemiLattices.v).
   - `ex_fmap` is a monad morphism: `ex_fmap_ev` and `ex_fmap_ext`. Relabelling kinds relies on
     this.
   - Silent kinds are `option K`, with no wrapper type.
   - `Sil L` becomes an abbreviation for `Exc (option Empty_set) L` (option (a)).
     [SilEvents.v](SilEvents.v) stays as a legacy file: its only change is that abbreviation, so
     the code that uses it keeps working on the same type.
   - Notations live where they make sense, not in Exception.v (see Principles).
2. The label category for systems with kinds is graded, with total kind maps.
   - Objects are pairs (K, E). A morphism (K, E) → (K′, E′) is a total map K → K′ on kinds
     together with a map E → Exc (option K′) E′ on events.
   - It is `ExcBase`, defined directly as a `Category` module in Exception.v. Composition sends
     (g_K, g_E) after (f_K, f_E) to (f_K ;; g_K, exc_kl_compose g_E (f_E ;; ex_fmap (option_map g_K))):
     it relabels the kinds of the first map's silent results, then extends with `exc_ext`.
   - Plain maps embed into it: a pair (f_K, f_E) of functions goes to (f_K, f_E ;; ev), as a
     functor from `Prod SET SET`. `TsilF`'s map and pure relabellings go through this embedding.
   - It is the label category `Lab` that `LCoalg` is instantiated with for silent systems, and
     `TsilF : Bifunctor Lab PPoset PPoset`.
   - Set_ε is its full subcategory at K = Empty_set, matching `Sil = Exc (option Empty_set)`.
   - With total kind maps, forgetting kinds (ɛ[k] ↦ ɛ) is not a morphism of this category,
     because there is no map K → Empty_set. Saturation does not need it to be: it splices every
     silent step directly in `vstep`. Classes are relabelled along total maps where needed, for
     instance in the unit and associativity laws of composition.
3. Completion (✓) is a case of the shapes, not a label.
   - `Tsil` and `Tvis` get a `done` summand and `Tr` a `done` constructor, added in the first
     visit to each file, with no temporary trace type. This is the drafts' Σ = {⊥, ✓}.
   - ✓ is the third way a run can end, besides `↺` and going on forever. Finite fair runs that
     stop at a quiescent state need it: without it they would read as divergence (`t ⋅ ↺`) or
     vanish, since a state with no transitions has no traces.
   - As a summand, label maps cannot hide or rename it, composition handles it by one rule (the
     composite offers ✓ only if both sides do), and "✓ only at the end" holds by typing. In
     `Tr_lce`, `done` is maximal, with only `↺` below it.
   - Rejected: ✓ as an ordinary label (E + 1, with a sink that repeats ✓ forever). It would leave
     the existing files untouched, but composition would still have to special-case ✓,
     refinement maps would need to preserve it, and "✓ only as the final tail" would become an
     invariant to prove.
   - The constructor names and the ✓ notation are chosen where the notations are defined
     (steps 4 to 6).
4. Per-class divergence is dropped.
   - Classes serve fairness only and are never observed. Observations are fair traces with ✓
     and ↺ (divergence of the whole system), so refinement is plain inclusion of fobs, with no
     relabelling map, and composition is congruent as in IOA.
   - The paper's per-agent ÷ is recovered at the embedding (step 16). In the paper, ÷ completes
     a call that never returns in a well-scheduled trace, its position does not matter, and
     composition adds ÷ to every call left pending after composing without ÷ (Funcdiv). fobs
     already shows which calls are never answered.
   - What is lost: telling apart, for one agent while others continue, spinning forever from
     being stuck. The paper does not make that distinction.
   - Rejected along the way (2026-11-25 to 2026-11-30): per-protocol classes with markers and
     refinement up to relabelling (the classes of visible moves become observable after
     hiding); agents named by the signatures, with hiding as binding, only injective renamings
     and markers as a set at the end of each trace (compositional, but it needed visible
     composite steps to carry the agents of their hidden parts, and the paper does not need it).
     See plan §13.
   - Consequences: there are no markers anywhere, `Tr` needs no marker summand, and the
     divergence marking D is gone from the deferred track.

### Still open

1. Choice. Paths are data, while transitions are facts in `Prop`. Building a path from existence
   proofs (needed in the directions "every trace comes from a run") requires a choice principle
   such as `Stdlib.Logic.IndefiniteDescription`. Decide whether that axiom is acceptable; if not,
   those directions need a relational formulation. With fobs as the grounding notion this is on
   the main line: the validation lemma (step 8) and the soundness of the fair simulation
   (step 12) both build paths. Settle it by step 12 at the latest; the validation lemma can stay
   admitted until then.
2. Pointed state spaces with discrete components. Budgets (D1) are discrete, so S together with
   them needs a pointed construction that fits the typeclass discipline. Only the deferred track
   needs it, so it can be settled when that track starts.
3. Fairness of composite runs without budgets. A composite run is fair if its projections are
   fair for each component, judged with that component's own enabledness: a move σ offers that τ
   refuses forever keeps σ's class active, so the run is unfair and excluded (with budgets it
   was a dead end). Either fobs of a composite is defined by projecting runs onto the
   components, or fobs takes the activeness of states as a parameter (by default derived from
   α's own transitions) and composition adds the components' activeness. Settle it before
   step 8: the second option changes how `enabled` is stated there.
   - With projection, composite labels carry no classes.
   - With activeness, a composite step must record the classes it discharges, including a visible
     step whose hidden part discharges a class (S ; chan shows R's recv and hides S's send).
     `Exc` labels cannot attach a kind to a visible step, so this needs either labels that can
     (changing decisions 1 and 2) or composites that split such a step into the visible step
     followed by a silent step carrying the class.

## The pass

### Step 1: [Exception.v](Exception.v) (new, done)

- Written and compiled: `Exc`, `ex_fmap`, `ev_fmap` and their laws; `exc_ext`,
  `exc_kl_compose`, `exc_kl_emb`; the monad and Kleisli laws; `ex_fmap_ev`, `ex_fmap_ext`;
  `graded_exc_ext`; `ExcBase` (decision 2) with its category laws; `ExcExt`, the faithful functor
  `ExcBase` → `SET` sending (K, E) to `Exc (option K) E`; `ExcEmb`, the embedding of plain maps
  as a functor from `Prod SET SET`.
- No notations for silent steps go here (see Principles). Forgetting kinds is not needed:
  saturation splices every silent step directly.
- Still to do: move `comobj/Exception.v` before `comobj/SilEvents.v` in `_CoqProject` (it is
  currently listed after).

### Step 2: [SilEvents.v](SilEvents.v) (legacy)

- Import Exception.v and replace the inductive `Sil` by the abbreviation
  `Sil L := Exc (option Empty_set) L`.
- Its existing notations (`⇑`, `'x`, ɛ) are redefined here for the abbreviated type.
- Keep its Set_ε category (`SilentEventsBase`), product (`silProd`) and coproduct structure
  working on the abbreviated type. No new development goes here.
- Compiles when: SilEvents builds. [Sig.v](Sig.v) is not imported by anything; check whether it
  still builds (it only uses ɛ and the Set_ε product). If it does, leave it for step 13; if not,
  do step 13 now, since its contents do not depend on anything in between.

### Step 3: [LCoalg.v](LCoalg.v)

- Expected to need no change: it is generic in the label category and the bifunctor, and the
  graded category is a `Category` whose objects are the pairs (K, E). Touch it only if something
  does not fit.

### Step 4: [SilLTS.v](SilLTS.v)

- Build on Exception.v (with its graded category) instead of re-exporting SilEvents.
- `Tsil (K, E) S`: transitions labelled by `Exc (option K) E`, plus the `done` summand.
- `TsilF` over the graded label category: its map relabels the kinds of silent steps along the
  kind map, and events along the event map, through `exc_ext` (an event may be sent to a silent
  step of some kind, which is how hiding into a class is expressed). Pure relabellings go through
  the embedding of plain maps into `ExcBase`.
- The notations for silent systems are defined here: visible steps, tagged silent steps (ɛ[k]),
  untagged silent steps, ✓, and `↺`.
- Typeclass instances and bot-lemmas for the new `Tsil`, in both forms.
- `sil_star`, `sil_plus`, `diverges`: every silent step, of any kind, counts as silent; ✓ is not
  a silent step. These are kind-blind on purpose: they define divergence of the whole system,
  which is the only divergence observed (decision 4), and what `louden` and
  [Simulation.v](Simulation.v) use.
- `sil_loop` and the other examples updated.
- Compiles when: SilLTS builds and the probes involving `Tsil` pass.

### Step 5: [VisLTS.v](VisLTS.v)

- `Tvis E S` with the `done` summand; `TvisF`; typeclass instances and bot-lemmas.
- `Tsil_copair`, `tvis_tsil`, `tsil_tvis` for kinds and ✓.
- `vstep`/`Φ_louden`/`louden`: splice every silent step whatever its kind (saturation forgets
  kinds), and pass ✓ through. Update the `louden_*` lemmas and `VisLTS_to_SilLTS`.
- `Tvis` otherwise does not change: visible systems have no silent steps, so no kinds. On the
  main line, saturation serves the validation lemma of step 8; in the deferred track it computes
  the traces of `Fair_p σ`.
- Compiles when: VisLTS builds and the probes involving `Tvis` pass.

### Step 6: [Traces.v](Traces.v)

- `Tr` with a `done` constructor; bisimulation, `Tr_lce`, `Tr_dsup`, fold/unfold, `Tr_ana`.
- `set_Tvis`, `Φ_traces`, `traces_at`, `traces` with ✓.
- Compiles when: Traces builds.

### Step 7: new file, runs (placeholder `Runs.v`)

- `path` (coinductive: stop at s, error at s, ✓ at s, step s e p with e a label with kinds) and
  `hd`. "Stop" is a run that ends by choice (fairness decides later whether that is allowed);
  "✓" is a run that takes a `done` transition.
- `is_run α` as a `gfp`; temporal operators `ev` (`lfp`) and `alw` (`gfp`); "infinitely often"
  as `alw (ev P)`; suffixes.
- Unfolding and (co)induction principles; closure of `alw` and `is_run` under suffixes.
- Bridges: `α ⊢ s -ɛ*-> t` corresponds to finite silent path prefixes; `diverges α s` corresponds
  to a run from s ending in an error or being an infinite silent path. These are kind-blind
  because the notions they validate are.
- Compiles when: Runs builds with the bridge lemmas proven.

### Step 8: new file, fobs (placeholder `Fobs.v`)

In this order within the file:

1. Observations: `obs : path -> Tr E -> Prop`, a `gfp` over an inductive layer that skips
   finitely many silent steps (any kind) before a visible step; an error or an infinite silent
   tail gives `↺`; a `done` transition gives ✓. Then `runtraces α`.
2. Validation lemma: `runtraces α = traces (louden α)`. It uses the `louden_*` lemmas and
   `traces_at_mem`/`traces_at_coind`; the direction from traces to runs needs open decision 1.
   It may be the hardest proof here and can be left `Admitted` without blocking the rest of the
   file.
3. Classes and fairness: a class map `cls : E -> set K` on the system's own visible moves; the
   obligation map (`g (ev x) := cls x`, `g ɛ[k] := {k}`, `g ɛ := ∅`); `enabled` (derived from
   α's transitions or supplied, per open decision 3), `quiescent`, `ok_at`,
   `fair p := forall k, alw (ev (ok_at k)) p`; a run that stops by choice at a quiescent state
   observes ✓. Then `fobs α`, the observations of fair runs. Lemmas: fairness is closed under
   suffixes; a finite fair run that stops by choice ends quiescent; with no classes every run is
   fair.

- Compiles when: Fobs builds (the validation lemma may still be admitted).

### Step 9: [Refinement.v](Refinement.v)

- Move it after `Fobs.v` in `_CoqProject` and import it.
- The existing `refines` (inclusion of `traces (louden α)`), updated for ✓.
- Refinement: `α ⊑ α′` iff `fobs α ⊆ fobs α′`, for systems with the same labels (their class
  types may differ); reflexivity and transitivity are immediate.
- Compiles when: Refinement builds.

### Step 10: [Simulation.v](Simulation.v)

- Silent steps of any kind count as silent; a ✓ transition must be matched by a ✓ transition,
  possibly after silent steps.
- Soundness restated for traces with ✓.
- The fair simulation is not done here (step 12).
- Compiles when: Simulation builds.

### Step 11: [TraceExamples.v](TraceExamples.v)

- Re-prove the examples with ✓ in the shapes. Their systems have no ✓ transitions, so their
  trace sets should not change.
- Compiles when: the whole existing development builds again and the probes pass.

### Step 12: new file, fair simulation (placeholder `FairSim.v`)

- A simulation between α over (K, E) and α′ over (K′, E), sound for refinement (step 9): if α′
  simulates α, then `fobs α ⊆ fobs α′`.
- Same pattern as [Simulation.v](Simulation.v): a `gfp` of a game, with obligations that must be
  met within finitely many steps stated inductively inside it, as `divpresInd` is now. Beyond
  what the existing simulation checks, it has to:
  - match ✓ with ✓, possibly after silent steps;
  - keep the simulating run of α′ fair whenever the run of α is fair (candidate: delayed
    simulation, where each pending obligation of α′ is discharged within finitely many steps).
  Divergence of the whole system is matched as the existing simulation already does.
- The exact definition is worked out in this step; the requirements above are what soundness
  needs.
- Lemmas: soundness, which builds α′'s run from α's run and the simulation (open decision 1);
  reflexivity; transitivity, if it holds.
- Compiles when: FairSim builds with soundness proven, or admitted until open decision 1 is
  settled.

### Step 13: [Sig.v](Sig.v)

(Unless already done right after step 2.)

- Events of A ⊸ B as `SilentEvents.Prod.omap [A] [B]`, so `projL`/`projR` become the product
  projections, replacing `[A && B]`. The legacy Set_ε product still applies, since `Sil` is now
  the abbreviation for `Exc (option Empty_set)`.
- The Own / Relay / Env classifier.
- The label disciplines (no joins, no all-own pairs, no mixed pairs) as predicates. Their closure
  under composition needs label composition, so it is proven in step 14.

### Step 14: new file, label composition

- The synchronize-and-hide table for pairs, with silent kinds propagating through the exception
  structure. In the graded category this is a morphism into the object (kinds of the composite,
  [A] & [C]).
- Which classes a composite step discharges, and whether its label records it, follows open
  decision 3. With projection, a composite silent step can keep the tag of the silent step it
  comes from (in K_σ + K_τ), and a fully hidden synchronization is untagged; fairness is read off
  the projections.
- Closure of the label disciplines under composition.

### Step 15: new file, protocols and composition

- Protocols: a record bundling the state type, its order, the class type K_σ, the class map on
  own visible moves, and the coalgebra over `Tsil (K_σ, [A] & [B])` (plus activeness, if open
  decision 3 goes that way); well-formedness (obligations only on own moves).
- Plain idling saturation (no budgets), `step`, composite classes K_σ + K_τ, unit and
  associativity up to relabelling of classes.
- Fairness of composite runs: judged per component, with each component's own enabledness
  (open decision 3).
- Main lemmas: compositionality of fobs (the fobs of a composite is the merge of the components'
  fobs, synchronized on B with B hidden, ending with ✓ if both do and with ↺ if it has finitely
  many visible labels while a component runs forever), and refinement preserved by composition.
  Optionally, the fair simulation of step 12 preserved by composition.

### Step 16: new files, examples and embeddings

- Identity, copycats (fair and stalling), the rendezvous channel, synchronous replication,
  V ; C_fair.
- The IOA embedding (α″ with the dual signature on its source), and agreement with IOA fair
  behaviours for input-enabled automata, with ✓ and ↺ forgotten.
- The live linearizability paper's model: each layer's classes are its agents; its traces are
  obtained from fobs by Funcdiv, which adds ÷_α to each call left pending; the embedding
  commutes with composition.

## Deferred track: Fair_p and the equivalence

Done after the main line, in this order. These files use the main line; nothing on the main line
uses them.

### D1: new file, Fair_p (placeholder `Fair.v`)

- Budget states and a pointed state space for them (open decision 2).
- `Fair cls α`: moves allowed only if every other active budget is positive; fresh budgets by
  countable choice; every other step uses up a unit; ✓ at states with no active class; silent
  steps keep their kinds. The `trans_pc` obligation.
- Main lemmas: observations of all runs of `Fair cls α` equal `fobs α` (lifting a fair run needs
  countable choice of budgets; projecting a budgeted run is direct); then
  `traces (louden (Fair cls α)) = fobs α`, by the validation lemma of step 8 applied to
  `Fair cls α`.

### D2: new file, equivalence with the main line (placeholder)

- Ordinary refinement (`refines`, inclusion of `traces (louden _)`) between `Fair σ` and
  `Fair σ′` coincides with refinement on fobs. This follows from D1.
- The existing simulation of [Simulation.v](Simulation.v), applied to `Fair σ` and `Fair σ′`,
  and the fair simulation of step 12 prove the same refinements. The exact form (each kind of
  simulation inducing the other, or only agreement of the refinements they prove) is to be
  worked out.

## `_CoqProject` order after the pass

Exception, SilEvents, Sig, LCoalg, SilLTS, VisLTS, Traces, Runs, Fobs, Refinement, Simulation,
fair simulation, label composition, protocols and composition, TraceExamples, examples and
embeddings. Deferred track: Fair, equivalence, after the fair simulation.

## Risks

- Steps 2–11 touch every file that uses `Sil`, `Tsil` or `Tvis`, and the build stays broken
  until step 11. Keeping `Sil` as an abbreviation with the same notations should limit the churn
  to places that name constructors directly.
- Choice for constructing paths (open decision 1) is on the main line: the validation lemma of
  step 8 and the soundness of the fair simulation in step 12 both need it.
- The validation lemma in step 8 may be the hardest proof before the fair simulation; it can
  stay admitted without blocking fobs.
- The fair simulation (step 12) is a new definition, and its soundness is the main proof of the
  main line.
- Fairness of composite runs without budgets (open decision 3) decides what fobs and protocols
  must expose, and whether composite labels must record classes.
- Pointed state spaces with discrete components (open decision 2) must fit the typeclass
  discipline; only the deferred track needs them.
- In the deferred track, infinitely many classes interact with budgets (countable choice).
