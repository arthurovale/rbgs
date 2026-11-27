# Fairness and per-class divergence: Rocq roadmap

Status: step 1 started ([Exception.v](Exception.v)). Written 2026-11-26, reorganized 2026-11-27
for a single pass, updated 2026-11-27 with decisions 1 to 3. Companion to
[fairness-plan.md](fairness-plan.md), which describes the design; this file says in which order
to build it.

## What "single pass" means here

- Each existing file is opened once and left finished. New files are created once, in
  `_CoqProject` order. Every decision that affects a file's contents is settled before the pass
  reaches that file.
- Silent kinds and ✓ are therefore added to each existing file in the same visit: ✓ goes
  straight into `Tsil`, `Tvis` and `Tr`, with no temporary trace type.
- Class-aware simulation goes into a new file, so [Simulation.v](Simulation.v) is visited once.
- The reference semantics (fobs) still comes before Fair_p and D, and signatures and protocols
  still come last.
- The build is broken from step 2 until step 11, while the existing files downstream of
  [SilEvents.v](SilEvents.v) are updated in order. During that stretch, compile file by file,
  e.g. `perl -e 'alarm 590; exec @ARGV' make comobj/SilLTS.vo`. After step 11 the whole existing
  development builds again.

## Principles

- Silent kinds are structured: a silent step carries its kind (its class, or none) in the label
  type itself, not through a predicate on labels. Silent kinds are encoded as `option K`:
  `ex None` is an untagged silent step and `ex (Some k)` a silent step of class k.
- Exceptions are more general than silent steps, so [Exception.v](Exception.v) defines no
  notations for silent steps or markers. Each notation is defined in the file where it makes
  sense: silent-step notations with the silent systems, marker notations with the markers.
- New code builds on [Exception.v](Exception.v). [SilEvents.v](SilEvents.v) is kept as a legacy
  file for the code that already uses it.
- Steps 1–14 work at the level of communicating objects: a single label set E and a coalgebra
  α : S → convex_set (Tsil (K, E) S), with no signatures and no arrow A ⊸ B. Everything there is
  general infrastructure for labelled transition systems with silent kinds, classes, budgets and
  markers.
- State things over `α : S -> convex_set (Tsil (K, E) S)` where possible, as `sil_star` and
  `diverges` already do, rather than over the `SilLTS` record, so the same lemmas apply to
  budgeted and marked systems.
- Names already in [Exception.v](Exception.v) are fixed. Other names below (files, types,
  constructors, definitions) are placeholders, to be confirmed before writing code.

## Working conventions

- Build under a time limit (see above). New files go into `_CoqProject` after the files they
  import; the final order is listed at the end.
- Fixpoints are opaque: state an unfolding lemma (like `diverges_unfold`) and a
  coinduction/induction principle for every `gfp`/`lfp`, and work through those.
- Follow the typeclass discipline for every new or changed carrier (`Tsil`/`Tvis` with kinds and
  ✓, budget states, mode states): carrier Externs for DCPO-like classes, bot-lemmas in both
  forms, run the probes in `structures/TypeclassProbes.v`.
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
     silent step directly in `vstep`. Refinement relabels along total maps.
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

### Still open

1. Markers. One marker per class, ÷[k], with several markers that become due at the same point
   emitted in any order (alternative: one set-valued marker per point). With infinitely many
   classes this can produce an infinite run of markers at one point; either restrict to finitely
   many classes or accept it. Their representation and notation are settled in step 8, where they
   are introduced: a marker notation on a plain `ex k` would also match `ex None` and
   `ex (Some k)` when printing, so markers need either their own wrapper or a separate scope.
2. Choice. Paths are data, while transitions are facts in `Prop`. Building a path from existence
   proofs (needed in the directions "every trace comes from a run") requires a choice principle
   such as `Stdlib.Logic.IndefiniteDescription`. Decide whether that axiom is acceptable; if not,
   those directions need a relational formulation.
3. Pointed state spaces with discrete components. Budgets (step 12) and marking modes (step 13)
   are discrete, so S together with them needs a pointed construction that fits the typeclass
   discipline. This only affects new files, so it can be settled just before step 12.

## The pass

### Step 1: [Exception.v](Exception.v) (new, started)

- Written (not yet compiled): `Exc`, `ex_fmap`, `ev_fmap` and their laws; `exc_ext`,
  `exc_kl_compose`, `exc_kl_emb`; the monad and Kleisli laws; `ex_fmap_ev`, `ex_fmap_ext`; the
  definitions of `ExcBase` (decision 2); the embedding of plain maps into `ExcBase`.
- Still to add:
  - the proofs of `ExcBase`'s category laws;
  - laws for `option_map` (identity and composition) at the level of functions with `;;`, if the
    category-law proofs need them.
- No notations for silent steps or markers go here (see Principles). Forgetting kinds is not
  needed: saturation splices every silent step directly.
- Move `comobj/Exception.v` before `comobj/SilEvents.v` in `_CoqProject` (it is currently listed
  after).
- Compiles when: Exception.v builds. Nothing existing has changed yet.

### Step 2: [SilEvents.v](SilEvents.v) (legacy)

- Import Exception.v and replace the inductive `Sil` by the abbreviation
  `Sil L := Exc (option Empty_set) L`.
- Its existing notations (`⇑`, `'x`, ɛ) are redefined here for the abbreviated type.
- Keep its Set_ε category (`SilentEventsBase`), product (`silProd`) and coproduct structure
  working on the abbreviated type. No new development goes here.
- Compiles when: SilEvents builds. [Sig.v](Sig.v) is not imported by anything; check whether it
  still builds (it only uses ɛ and the Set_ε product). If it does, leave it for step 15; if not,
  do step 15 now, since its contents do not depend on anything in between.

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
  a silent step. These stay kind-blind on purpose: they define global divergence (the whole
  system can go silent forever), which is what `louden` and [Simulation.v](Simulation.v) use.
  Per-class divergence is a property of runs, introduced in step 8.
- `sil_loop` and the other examples updated.
- Compiles when: SilLTS builds and the probes involving `Tsil` pass.

### Step 5: [VisLTS.v](VisLTS.v)

- `Tvis E S` with the `done` summand; `TvisF`; typeclass instances and bot-lemmas.
- `Tsil_copair`, `tvis_tsil`, `tsil_tvis` for kinds and ✓.
- `vstep`/`Φ_louden`/`louden`: splice every silent step whatever its kind (saturation forgets
  kinds), and pass ✓ through. Update the `louden_*` lemmas and `VisLTS_to_SilLTS`.
- `Tvis` otherwise does not change: visible systems have no silent steps, so no kinds. Kinds are
  used up before saturation (by Fair_p and D), and markers reach `Tvis` as ordinary labels, by
  instantiating its label set with the marked labels of step 8.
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

1. Observations without classes: `obs : path -> Tr E -> Prop`, a `gfp` over an inductive layer
   that skips finitely many silent steps (any kind) before a visible step; an error or an
   infinite silent tail gives `↺`; a `done` transition gives ✓. Then `runtraces α`.
2. Validation lemma: `runtraces α = traces (louden α)`. It uses the `louden_*` lemmas and
   `traces_at_mem`/`traces_at_coind`; the direction from traces to runs needs open decision 2.
   It may be the hardest proof here and can be left `Admitted` without blocking the rest of the
   file.
3. Classes and fairness: a visible class map `cls : E -> set K`; the structural obligation map
   (`g (ev x) := cls x`, `g ɛ[k] := {k}`, `g ɛ := ∅`); `enabled`, `quiescent`, `ok_at`,
   `fair p := forall k, alw (ev (ok_at k)) p`; a run that stops by choice at a quiescent state
   observes ✓. Lemmas: fairness is closed under suffixes; a finite fair run that stops by choice
   ends quiescent; with no classes every run is fair.
4. Markers: `eps_k`, `vis_k`, `div_from k p := alw (not (vis_k k)) p /\ alw (ev (eps_k k)) p`;
   marked labels (events plus one marker per class, as an `Exc` whose exception part is the
   markers; their representation and the notation ÷[k] are defined here, open decision 1);
   observations emitting ÷[k] at the start and right after a visible step of k when `div_from k`
   holds of the rest. Then `fobs α`. Lemmas: no visible step of class k after ÷[k]; with no
   classes there are no markers.
5. Relabelling of traces along a total map h : K → K′: `ex_fmap` on the markers, applied through
   traces, and its functoriality (from `ex_fmap_id` and `ex_fmap_compose`).

- Compiles when: Fobs builds (the validation lemma may still be admitted).

### Step 9: [Refinement.v](Refinement.v)

- Move it after `Fobs.v` in `_CoqProject` and import it.
- The existing `refines` (inclusion of `traces (louden α)`), updated for ✓.
- Refinement up to relabelling: `σ ⊑ σ′` iff there is a total h with every relabelled trace of
  σ in `fobs σ′`; reflexivity and transitivity.
- Compiles when: Refinement builds.

### Step 10: [Simulation.v](Simulation.v)

- Silent steps of any kind count as silent; a ✓ transition must be matched by a ✓ transition,
  possibly after silent steps.
- Soundness restated for traces with ✓.
- Class-aware simulation is not done here (step 14).
- Compiles when: Simulation builds.

### Step 11: [TraceExamples.v](TraceExamples.v)

- Re-prove the examples with ✓ in the shapes. Their systems have no ✓ transitions, so their
  trace sets should not change.
- Compiles when: the whole existing development builds again and the probes pass.

### Step 12: new file, Fair_p (placeholder `Fair.v`)

- Budget states and a pointed state space for them (open decision 3).
- `Fair cls α`: moves allowed only if every other active budget is positive; fresh budgets by
  countable choice; every other step uses up a unit; ✓ at states with no active class; silent
  steps keep their kinds. The `trans_pc` obligation.
- Main lemma: observations of all runs of `Fair cls α` equal the observations of fair runs of α,
  without markers. Lifting a fair run needs countable choice of budgets; projecting a budgeted
  run is direct.

### Step 13: new file, D (placeholder `Marking.v`)

- Per-class modes: normal mode with a counter bounding the ɛ[k] steps between visible steps of k,
  and divergent mode; a "may guess" flag for the canonical position.
- `D α`, whose visible labels are the marked labels of step 8, i.e. the graded object
  (K, marked labels), adding ÷[k] transitions; in divergent mode, k's visible steps are
  disabled and Fair_p's budget (or a separate deadline) forces k to keep taking ɛ[k] steps.
- Lemmas: observations of runs of `D α` equal the marked observations of runs of α; central
  theorem `traces (louden (D (Fair cls α))) = fobs α`.

### Step 14 (optional): new file, simulation with classes

- A simulation that also maps classes (giving the relabelling h) and preserves divergence of
  classes; soundness with respect to refinement up to relabelling.

### Step 15: [Sig.v](Sig.v)

(Unless already done right after step 2.)

- Events of A ⊸ B as `SilentEvents.Prod.omap [A] [B]`, so `projL`/`projR` become the product
  projections, replacing `[A && B]`. The legacy Set_ε product still applies, since `Sil` is now
  the abbreviation for `Exc (option Empty_set)`.
- The Own / Relay / Env classifier.
- The label disciplines (no joins, no all-own pairs, no mixed pairs) as predicates. Their closure
  under composition needs label composition, so it is proven in step 16.

### Step 16: new file, label composition

- The synchronize-and-hide table for pairs, with silent kinds propagating through the exception
  structure: a hidden step carries its initiators' classes, and a hidden join carries both, so a
  composite's kinds are sets of classes from K_σ + K_τ. In the graded category this is a morphism
  into the object (classes of the composite, [A] & [C]).
- Closure of the label disciplines under composition.

### Step 17: new file, protocols and composition

- Protocols: a record bundling the state type, its order, the class type K_σ, the class map on
  own visible moves, and the coalgebra over `Tsil (K_σ, [A] & [B])`; well-formedness
  (obligations only on own moves).
- Idling saturation that uses up budgets, `step`, composite classes K_σ + K_τ, unit and
  associativity up to relabelling of classes.
- Main lemmas: compositionality of fobs (the traces of a composite are the composite of the
  traces, with markers passing through), and refinement preserved by composition.

### Step 18: new files, examples and embeddings

- Identity, copycats (fair and stalling), the rendezvous channel, synchronous replication,
  V ; C_fair.
- The IOA embedding (α″ with the dual signature on its source), and agreement with IOA fair
  behaviours for input-enabled automata.
- The live linearizability paper's model (agents as classes, relabelling along ∇ before D).

## `_CoqProject` order after the pass

Exception, SilEvents, Sig, LCoalg, SilLTS, VisLTS, Traces, Runs, Fobs, Refinement, Simulation,
Fair, Marking, (simulation with classes), label composition, protocols and composition,
TraceExamples, examples and embeddings.

## Risks

- Steps 2–11 touch every file that uses `Sil`, `Tsil` or `Tvis`, and the build stays broken
  until step 11. Keeping `Sil` as an abbreviation with the same notations should limit the churn
  to places that name constructors directly.
- Choice for constructing paths (open decision 2) affects steps 8, 12 and 13.
- The validation lemma in step 8 may be the hardest proof before Fair_p; it can stay admitted
  without blocking fobs.
- Pointed state spaces with discrete components (open decision 3) must fit the typeclass
  discipline.
- Infinitely many classes interact with marker emission (open decision 1) and budgets.
