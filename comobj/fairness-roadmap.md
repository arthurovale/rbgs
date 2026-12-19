# Fairness: Rocq roadmap

Status (2026-12-18): steps 1 to 8 are done. The second visit of decision 9 is finished:
[SilLTS.v](silent/SilLTS.v), [VisLTS.v](silent/VisLTS.v), [Refinement.v](silent/Refinement.v) and
[Simulation.v](silent/Simulation.v) have no silent kinds (commits ccebad9 and a84291c). `make` reports
the nine comobj files of `_CoqProject` as up to date, and none of them has an `Admitted`. The
last traces of the kinds went in commit 03ee53e: VisLTS.v no longer imports Exception.v, and
Simulation.v no longer declares `Kα` and `Kβ`. Step 9 has no file any more, because
TraceExamples.v was removed in commit 72c9e02.
Decision 12 (2026-12-17) changes Sig.v, the operations and the composition lemma, and adds the
\*-autonomous structure. Decision 13 (2026-12-17) factors the model into three layers.
Decision 14 (2026-12-17) states the first two layers without fairness, and amends
decision 10. None of this has been started.
Decision 15 (2026-12-18) puts the steps in the order of the layers, processes first, and
renumbers the steps after 9 (table in "The pass"). Step 10, label composition, is the next
step with work to do. Open decisions 6 and 15 have to be settled before step 11.

History: written 2026-11-26; reorganized 2026-11-27 for a single pass, with decisions 1 to 3;
2026-11-28, fobs as the grounding notion; 2026-11-30, decision 4 (per-class divergence dropped);
2026-12-10, decision 5, which removes the path type, fobs on runs and the fair simulation from
the main line, and moves `Fair` from a deferred track onto it; 2026-12-11, decision 6 (no mixed
pairs, so [Sig.v](Sig.v) goes back to its earlier label set) and decision 7 (no protocol is
required to accept anything; being live is a property, with its own step, now 20); 2026-12-13,
decision 8 (`refines` relates systems with different kind types); 2026-12-14, decision 9 (the
transition systems have no kinds, and a system with classes is a visible system whose events
carry them; this supersedes decisions 1, 2 and 8) and decision 10 (the class is recorded on
each step and `en` is part of the record; formerly open decision 3); 2026-12-15, decision 11
(the labels are the full product, with forks and joins; this supersedes decision 6 and settles
open decisions 4, 8 and 10); 2026-12-17, decision 12 (signatures with neutral events, an arrow
as a protocol on A^⊥ ⊗ B, the operations ⊗ and ⅋ on protocols, and the \*-autonomous structure
as a step of its own, now 12; a compact closed version that changed composition was written
the same day and set aside) and decision 13 (three layers: processes, protocols and fair
protocols) and decision 14 (the first two layers are stated without fairness; the condition
of decision 10 that ties ✓ to `en` is dropped); 2026-12-18, decision 15 (the steps follow the
layers, processes first; the steps after 9 are renumbered, two of them are split, and open
decision 16 is settled).

This file is the companion to the plan, which describes the design; this file says in which
order to build it.

## What "single pass" means here

- Each existing file is opened once and left finished. New files are created once, in
  `_CoqProject` order. Every decision that affects a file's contents is settled before the pass
  reaches that file.
- ✓ went straight into `Tsil`, `Tvis` and `Tr`, with no temporary trace type. The silent kinds
  added in the same visit were the exception to "opened once": decision 9 removed them, in a
  second visit to SilLTS, VisLTS, Refinement and Simulation, which is finished.
- The existing development builds. Compile new files one at a time under a time limit, e.g.
  `perl -e 'alarm 590; exec @ARGV' make comobj/silent/Simulation.vo`.

## Principles

- The transition systems know nothing about classes (decision 9). `SilLTS E` has one silent
  step, `VisLTS E` has none, and `louden`, `traces`, `refines` and the simulation are stated for
  an arbitrary event type.
- A system with classes is a visible system whose events carry them: a set of classes, together
  with a visible label or ɛ. Whether a step is silent is read off its event, and a silent step
  keeps its classes.
- [SilEvents.v](silent/SilEvents.v) is the label category of silent systems, as it was before the
  exception type. No file of the pass needs [Exception.v](Exception.v).
- Steps 3 to 8, 13, 16 and 17 work at the level of communicating objects: a single label set
  and a coalgebra, with no signatures and no arrow A ⊸ B. Sequences, fairness, the scheduler
  and `Fair` are general infrastructure for labelled transition systems, with classes from
  step 16 on. They do not use composition.
- The steps after 9 follow the three layers of decision 13 (decision 15): processes in
  steps 10 to 14, signatures with polarity in step 15, and fair protocols from step 16 on. An
  operation is defined once, for processes, over event types that may carry more than the
  label, so that the steps of a fair protocol, whose events also carry classes, come from the
  same definition. Polarity appears only in [Sig.v](Sig.v) and in what is stated with it.
- State things over `α : S -> convex_set (Tsil E S)` where possible, as `sil_star` and
  `diverges` already do, rather than over the `SilLTS` record.
- There are no runs as data. Label sequences are elements of `Tr`, obtained with the existing
  `traces`: a system with classes already has every step as an event (step 16).
- Fairness is defined by a predicate; ℕ appears only in `Sched`, which is one realization
  (step 17). No definition outside step 17 mentions deadlines.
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
   - The paper's per-agent ÷ is recovered at the embedding (step 22). Fair traces already show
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
     the way to prove refinement, and the deferred track (its `Fair` is now step 17).
   - ✓ has a single source: it is a transition of the coalgebra, present exactly at the states
     at rest. The earlier "run that stops by choice" is gone.
   - These two are not the three layers of decision 13. Both belong to its third layer: the
     fair protocols, and their realization.
6. Superseded by decision 11 (2026-12-15). From 2026-12-11 the labels of σ : A ⊸ B were the
   drafts' [A & B], one-sided events and relays only. In Rocq that is `[A && B]`, the flattened
   product signature (A⁻ && B⁻) + (A⁺ && B⁺), which [Sig.v](Sig.v) had before commit 9f3c175
   (2026-11-27) and which step 15 was going to restore.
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
     [SilEvents.v](silent/SilEvents.v). `Tvis E S` does not change.
   - This is the shape from before the exception type (commit 6b5b39a) with ✓ added. It is not a
     plain revert: ✓ and the order of the cases (decision 3) came later and stay. It is the
     files of 2026-12-14 with `Exc (option K) E` replaced by `Sil E`, and was done on 2026-12-15
     (steps 4, 5, 7 and 8).
   - A system with classes is a visible system over the events `C * Sil L`: a class component,
     and a visible label or ɛ. `(c, 'x)` is a visible step and `(c, ɛ)` a silent one. For at
     most one class per step, C is `option K`.
   - It is a visible system, and not a silent system over `option K * L`, because the silent
     step of a silent system carries no class, and a hidden move must keep the class it served
     (plan §4).
   - Forgetting classes maps `snd` over the events and gives a silent system over L.
     `Tsil L S` and `Tvis (Sil L) S` are the same carrier, but the two coalgebra records are
     distinct, so the conversion repackages the fields (step 13).
   - `Fair` produces a silent system over L (step 17).
   - Consequences: Exception.v is not needed; decisions 1, 2 and 8 are superseded; `expose` is
     not needed, and the bridge lemma of step 13 is a statement about silent systems alone;
     whether a step carries one class or a set (open decision 4) does not concern steps 3
     to 8 and 13.
10. The class is recorded on each step, and `en` is part of the record (2026-12-14; formerly
    open decision 3; plan §3 and §4).
    - A classed system over classes K and labels L is a visible system over `C * Sil L`
      together with `en : S -> set K`.
    - Conditions: every class on a step leaving s is in `en s`, and ✓ is offered at s iff `en s`
      is empty. The converse of the first is not required: in a composite, a class whose move
      the other side refuses is enabled with no step carrying it.
    - The second condition is dropped by decision 14, which derives ✓ from `en`.
    - Neither piece can be derived in a composite. The class of a visible step is not
      determined by its label, because one label can come from either component. `en` is not
      determined by the steps, because a refused move leaves none.
    - A class map on labels is not part of the record. A constructor builds the classed events
      and `en` from a system and a class map, for systems written by hand.
    - Fairness and the scheduler only ask whether a step serves a class k. Steps 16 and 17 take
      this as a predicate `serves : C -> K -> Prop` (for `option K`, `c = Some k`), so they do
      not depend on open decision 4.
    - Set aside: a dead state in place of `en`, and a class map in place of the class on each
      step (plan §16).
11. The labels of a protocol are the full product (2026-12-15, plan §1, §4 and §10).
    - The labels of σ : A ⊸ B are the one-sided events and all pairs: relays (a⁻, b⁻) and
      (a⁺, b⁺), forks (a⁻, b⁺) and joins (a⁺, b⁻). In Rocq this is `[A] && [B]`, which
      [Sig.v](Sig.v) has today, so step 15 no longer changes the label set.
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
12. Signatures have a third part, and an arrow is a protocol on one signature (2026-12-17, plan
    §1 and §10).
    - A signature is (A⁻, A⁺, A^·): the events initiated by the client, those initiated by the
      provider, and the neutral events, which have a part initiated by each. A signature
      written by hand has no neutral events.
    - A ⊗ B has the events `[A] && [B]`. A pair of two − events is −, a pair of two + events is
      +, and every other pair is neutral. A^⊥ exchanges − and + and has the same events. The
      unit has no events.
    - A protocol is defined on one signature X, with events `set K * Sil [X]`. An arrow A ⊸ B
      is a protocol on A^⊥ ⊗ B. Its label set is `[A] && [B]`, as before. For signatures
      written by hand, the + events are A⁻, B⁺ and the forks, the − events are A⁺, B⁻ and the
      joins, and the neutral events are the relays.
    - Composition does not change: a step of σ alone, a step of τ alone, or one of each
      synchronized on B.
    - Protocols have two operations that put them side by side. Both have the steps of σ and
      the steps of τ. σ ⊗ τ also joins a step of each when both touch their targets, and σ ⅋ τ
      when both touch their sources. On signatures the two are the same operation.
    - Goal: the protocols form a \*-autonomous category (step 12). It is not compact closed.
      The structure was worked out by hand and is not taken from the literature (plan §10).
    - `live` stays a property of an arrow, with a neighbour on each side. The unit and counit
      are not live. Whether live protocols are closed under ⊗ or ⅋ is open decision 14.
    - Set aside the same day: a compact closed version, with one operation that joins any two
      steps, and a fourth kind of step in composition (plan §16).
    - How signatures are represented in Rocq is open decision 13.
13. The model has three layers (2026-12-17, plan §0).
    - Processes: a signature is a set of events, and a process is a transition system over
      it. An arrow from E to F is a process over `E && F`. Composition, the identity, the
      side-by-side operations and all their laws are defined and proved here.
    - Protocols: a signature is a set of events with a polarity for each. Polarity adds no
      arrows and no operations, only what is stated with it: the dual, the kinds of pairs,
      accepting every move of a neighbour, the protocols without forks and joins, the stalling
      copycat and sequential objects.
    - Fair protocols: the steps carry classes and the states carry `en` (decision 10). The
      operations are those of processes with the classes carried along. Fairness, fair
      refinement, the composition lemma, `Sched` and `Fair`, the rest of `live` and the fair
      copycat are here.
    - A fair protocol with no classes has the traces of the protocol under it. This is a
      lemma (decision 14).
    - Forgetting classes and forgetting polarities commute with every operation. The two
      refinements are not related by forgetting classes (plan §0).
    - The signatures of processes are the objects of `SilEvents`. Its product `&&` gives the
      pairs and its sum `+` the event type without pairs. Both are already in
      [SilEvents.v](silent/SilEvents.v).
    - The steps by layer, in the numbering of decision 15. Processes: steps 2 to 14.
      Protocols: step 15 and parts of 20 and 21. Fair protocols: steps 16 to 19, the rest of
      20 and 21, and 22.
    - The order of the steps follows the layers since decision 15.
14. The first two layers are free of fairness (2026-12-17, plan §0).
    - A process, and so a protocol, may stop after any finite run. Its traces are its finite
      visible sequences, each followed by ✓, its infinite ones, and its divergences. These
      layers have no ✓ to place, no `en` and no notion of being at rest.
    - Being at rest and the restriction of ✓ belong to fair protocols: a fair protocol is at
      rest at s when `en s` is empty, and its sequences end with ✓ only there.
    - This amends decision 10. The record of a classed system keeps the condition that every
      class on a step leaving s is in `en s`. The condition that ✓ is offered at s iff `en s`
      is empty goes: the fair semantics reads `en`, and the ✓ of the stored system is not
      used.
    - Forgetting classes (decision 9) then gives the protocol under a fair protocol with no
      adjustment.
    - Trace refinement of processes is preserved by composition, by merging traces and with
      no fairness. It is proved before the fair layer (step 14).
    - Lemma: a fair protocol with no classes has the traces of the protocol under it.
    - How the ✓ case of `Tsil` and `Tvis` is treated in the first two layers is open
      decision 15.
    - Set aside (plan §16): ✓ placed by the author with traces as they are, which needs
      fairness to compose; and ✓ placed by the author with unfinished runs observed, as in
      CSP.
15. The steps follow the layers (2026-12-18). This settles open decision 16.
    - Processes come first: label composition, processes with their operations, the
      \*-autonomous structure, sequences and observations, and the composition lemma for
      processes. Then signatures with polarity, and then fair protocols.
    - Reason: the process steps depend only on steps 2 to 8, which are done. The
      \*-autonomous structure is the least checked part of the design, and the other two
      layers reuse the operations of processes.
    - Two steps are split, because their parts belong to different layers: the operations
      (steps 11 and 18) and the composition lemma (steps 14 and 19). Each part is a file of
      its own.
    - Sequences and observations (step 13) come after the \*-autonomous structure. Nothing
      before step 14 needs them.
    - Steps 20 and 21 each have a part about protocols and a part about fair protocols. They
      are not split.
    - Steps 1 to 9 keep their numbers and the later ones are renumbered. The table at the
      start of "The pass" gives the earlier numbers. Every step number in this file, also in
      the text of earlier decisions, is in the new numbering.

### Still open

1. Choice. Sequences are data, while transitions are facts in `Prop`. Building a sequence from
   existence proofs requires a choice principle. This is needed in the bridge lemma (step 13,
   from loudened traces to sequences) and in the realization theorem (step 17, where a deadline
   is the distance to the next discharge). `structures/DCPOExtra.v`, which the comobj files
   already import, uses `Stdlib.Logic.ClassicalEpsilon` and `ClassicalChoice`, so this would add
   no axiom to the development. To confirm before step 13.
2. Pointed state spaces with discrete components. The states of `Fair` are pairs of a state and
   a deadline function K → ℕ, and deadlines are discrete, so the pair needs a pointed
   construction that fits the typeclass discipline. Settle it before step 17.
3. Settled on 2026-12-14: see decision 10.
4. Settled on 2026-12-15: a set (decision 11).
5. Settled on 2026-12-13 (decision 8), and moot since decision 9. The numbers of the other open
   decisions are kept.
6. How an explicit ↺ transition of one component composes (plan §15). Settle it before step 11.
7. Whether class sets are required to be countable (plan §15). Only step 20 needs it.
8. Settled on 2026-12-15: the plain table on the product (decision 11).
9. The exact form of the second condition of `live` (plan §7, §15). It is a game: the protocol
   must be able to keep its run fair whatever its neighbours do. Candidates: a strategy for the
   protocol's own moves; or a restriction of its own moves together with a progress measure that
   inputs cannot increase.
   A third candidate is not a game (plan §15): `live` relative to a set of providers on each
   interface, defined by orthogonality. A provider and a client are orthogonal when their
   composite is free of magic. Closure under composition then needs only the laws of
   composition. It makes an object a signature with such a set, it says nothing below fair
   protocols, so the first condition of `live` stays, and which sets to take is not worked
   out.
   Settle it before step 20.
10. Settled on 2026-12-15: forks and joins are part of the model (decision 11).
11. Whether protocols written by hand are restricted: a class only on moves the protocol
    initiates, and at most one class on a step (plan §15). Settle it before step 18.
12. Whether the sub-class without forks and joins is defined in Rocq, with the label set
    `[A && B]` and its inclusion into `[A] && [B]` (decision 11). It is needed only if results
    are wanted for that sub-class.
13. How signatures are represented (decision 12). Settle it before step 15.
    - Three types, with `[A]` their sum. Then `[A ⊗ B]` is only isomorphic to `[A] && [B]`, by
      regrouping fifteen summands, and `[A^⊥]` is only isomorphic to `[A]`.
    - One type of events with a polarity function into a type with three elements. Then
      `[A ⊗ B]` is `[A] && [B]` and `[A^⊥]` is `[A]` by definition, and the polarity of a pair
      is computed. This is the recommendation.
      It is also what decision 13 needs: forgetting polarities then commutes with ⊗ and with
      the dual by definition.
14. Whether live protocols are closed under ⊗ or ⅋, and what `accepts` asks on an interface
    that is a tensor (plan §15). Only step 20 needs it.
15. How the first two layers treat the ✓ case of `Tsil` and `Tvis` (decision 14). The shapes
    have it (decision 3), and these layers give it no meaning. Settle it before step 11.
    Step 16 depends on it too.
    - A process is a system that offers ✓ at every state. Then `traces` and `refines` apply as
      they are, and the operations preserve the property.
    - Or a process is any system, and its traces are those of the system with ✓ added at
      every state.
    - Either way the fair layer needs the opposite operation: from a classed system and `en`,
      the system that offers ✓ exactly where `en` is empty. The sequences of step 16 and
      `Fair` are taken from that one.
16. Settled on 2026-12-18: the order of work follows the layers (decision 15).

## The pass

Steps 10 to 22 follow the layers (decision 15): processes in steps 10 to 14, signatures with
polarity in step 15, and fair protocols from step 16 on. Until 2026-12-18 the steps after 9
had other numbers:

| Before | Now | Step |
|---|---|---|
| 14 | 10 | label composition |
| 15, first part | 11 | processes with their operations |
| 17 | 12 | the \*-autonomous structure |
| 10 | 13 | sequences and observations |
| 16, first part | 14 | the composition lemma for processes |
| 13 | 15 | Sig.v |
| 11 | 16 | classed systems and fairness |
| 12 | 17 | the scheduler |
| 15, second part | 18 | fair protocols with their operations |
| 16, rest | 19 | the composition lemma for fair protocols |
| 18 | 20 | live protocols |
| 19 | 21 | copycats and atomic specifications |
| 20 | 22 | examples and embeddings |

### Step 1: [Exception.v](Exception.v) (done, no longer needed)

- Written and compiled: `Exc`, `ex_fmap`, `ev_fmap` and their laws; `exc_ext`,
  `exc_kl_compose`, `exc_kl_emb`; the monad and Kleisli laws; `ex_fmap_ev`, `ex_fmap_ext`;
  `graded_exc_ext`; `ExcBase` with its category laws; `ExcExt`, the faithful functor
  `ExcBase` → `SET` sending (K, E) to `Exc (option K) E`; `ExcEmb`, the embedding of plain maps
  as a functor from `Prod SET SET`.
- Since decision 9 nothing uses it, and no file imports it any more. It is still in the
  repository and in `_CoqProject`, and is still compiled. Whether it stays is not decided.

### Step 2: [SilEvents.v](silent/SilEvents.v) (done)

- The change planned here, replacing the inductive `Sil` by an abbreviation over `Exc`, is
  cancelled by decision 9.
- The file was adjusted on 2026-12-15: `Sil`, its constructors and the notations `⇑` and `'x`
  moved out of the module `SilentEventsBase` to the top level, and `id` and `compose` became
  plain definitions.
- It provides `Sil` with `'x` and ɛ, the category `SilEvents` whose morphisms are maps
  E → Sil E′, and the product `silProd`. It is the label category of [SilLTS.v](silent/SilLTS.v)
  (step 4), and [Sig.v](Sig.v) uses it.

### Step 3: [LCoalg.v](silent/LCoalg.v) (done, unchanged)

- It is generic in the label category and the bifunctor, and needed no change.

### Step 4: [SilLTS.v](silent/SilLTS.v) (done)

- Written and compiled, with the second visit of decision 9 done in commit ccebad9:
  `Tsil E S := lift (unit + Sil E * S)`, with transitions labelled by a visible event `'x` or
  by ɛ, and the ✓ summand; `Tsil_map` and `TsilF` over `SilEvents`, and `SilLTS` as
  `LCoalg SilEvents TsilF`; the notations for ✓ and ↺; `sil_star`, `sil_plus`, `diverges` and
  `sil_loop`; `sil_star_preorder`, `sil_star_step` and `sil_plus_trans`.

### Step 5: [VisLTS.v](silent/VisLTS.v) (done)

- Written and compiled, with the second visit of decision 9 done in commit a84291c: `Tvis E S`
  with the ✓ summand; `TvisF`; `Tsil_copair`, `tvis_tsil`, `tsil_tvis`; `VisLTS_to_SilLTS`;
  `vis_step`, `vstep`, `Φ_louden` and `louden`, which splice silent steps and pass ✓ through;
  the `louden_*` lemmas, including `louden_done`; `louden_loud`, `louden_idem`.
- `louden` is a least fixpoint by transfinite iteration, so infinite silent branching is
  handled. Step 17 relies on this.

### Step 6: [Traces.v](silent/Traces.v) (done)

- Written and compiled: `Tr` with the constructors `Tr_div`, `Tr_done`, `Tr_step`;
  bisimulation; `Tr_lce`, in which ✓ is related only to itself, so a trace ending in ✓ is
  maximal and prefixing comes from ↺ alone; `Tr_hd`, `Tr_tl`, `Tr_dsup` and the DCPO structure;
  `Tr_unfold` and `Tr_fold` with their pre-continuity; `Tr_ana` and its uniqueness.
- `λ_Tvis_set`, `set_Tvis`, `Φ_traces`, `traces_at` and `traces` with ✓; `traces_at_mem` and
  `traces_at_coind` have the ✓ case.
- Not affected by decision 9: it works on visible systems and mentions no silent step. It is
  rebuilt against the current VisLTS.

### Step 7: [Refinement.v](silent/Refinement.v) (done)

- Written and compiled: `refines` as inclusion of `traces (louden α)` in `traces (louden β)`,
  for `α : SilLTS E Sα` and `β : SilLTS E Sβ`, with `refines_refl` and `refines_trans`. The kind
  types went in commit a84291c.

### Step 8: [Simulation.v](silent/Simulation.v) (done)

- Written and compiled: the game `simF_` and the simulation `sim_`, `sim`, between two silent
  systems over the same events. The kind types went in commit a84291c.
- The ✓ clause: when α offers ✓ at `sα`, β must reach a state offering ✓ by silent steps,
  `exists sβ', β ⊢ sβ -ɛ*-> sβ' /\ β ⊢ sβ' -✓->`. This is the same latitude the visible clause
  gives β. Nothing is required afterwards, since nothing follows ✓. Requiring ✓ at `sβ` itself
  would also be sound, but rejects a β that has silent steps left before it comes to rest.
- `sim_sil_star`, `sim_div_divpres`, `sim_divpres`, `soundness_at`, and `soundness`: a
  simulation gives `refines`. The ✓ case of `soundness_at` follows α's silent path with
  `sim_sil_star` and uses the ✓ clause at the pair reached.

### Step 9: TraceExamples.v (no file)

- The file was removed from the repository in commit 72c9e02 (2026-12-13), and its compiled
  leftovers were deleted on 2026-12-15. The last version is
  `git show 72c9e02^:comobj/TraceExamples.v`; it predates ✓.
- Whether the examples are rewritten against the current files is not decided. If they are:
  their systems have no ✓ transitions, so their trace sets should not change.

### Step 10: new file, label composition

- Layer: processes (decision 13). The labels are those of `X && B` and `B && Y` for event
  types X, B and Y. Nothing in this step mentions polarity.
- The synchronize-and-hide table on the product (decision 11): two labels with the same B move
  give an element of `Sil ([A] && [C])`, made of the A part of the first and the C part of the
  second, which is ɛ when the B move was all there was.
- On classed events: two steps synchronize on the B move alone. Their class components are not
  compared, since they belong to different class types. The composite step carries the classes
  of both, as a set over K_σ + K_τ.
- The associativity, symmetry and unit bijections of `&&` and of `+` on event types. They are
  the product and the sum of `SilEvents`, so they come from its structure. They were first
  planned for Sig.v (step 15).
- Optional (open decision 12): labels of `[A && B]` and `[B && C]` compose to a label of
  `[A && C]`.

### Step 11: new file, processes with their operations

- Layer: processes (decision 13). Open decisions 6 and 15 are settled before this step.
- A process over an event type is a silent system (step 4). An arrow from E to F is a process
  over `E && F`.
- Composition: pairs of states, the three kinds of steps, ✓ when both sides offer it, no idle
  steps. It is written so that an event may carry more than its label (step 10), which is how
  fair protocols reuse it.
- Side by side: σ ⊗ τ joins a step of each side when both touch their targets, σ ⅋ τ when both
  touch their sources, and interleaving joins nothing (decision 12, plan §10).
- Turning an arrow around: an arrow from E to F read as an arrow from F to E.
- Relabelling a process along a bijection of events, and the process of a bijection f: one
  state, a step (x, f x) for each event x. The identity is the process of the identity
  bijection.
- The unit and the counit: the identity, relabelled onto another event type.
- Isomorphism of processes: a bijection of states that preserves the start state, the steps
  and ✓. It implies equal traces. The lemmas below and the laws of step 12 are stated up to
  it.
- Lemmas: the identity is neutral and composition is associative; composing with the process
  of a bijection is relabelling along it; turning around reverses composition and exchanges ⊗
  and ⅋.

### Step 12: new file, the \*-autonomous structure

- Layer: processes (decision 13). The laws are proved for processes. Fair protocols get them
  through step 18, up to renaming of classes.
- The laws of this step are stated up to isomorphism of processes, like those of step 11.
- ⊗ preserves identities and composition: id_A ⊗ id_B = id_{A ⊗ B}, and
  (σ ; σ′) ⊗ (τ ; τ′) = (σ ⊗ τ) ; (σ′ ⊗ τ′). The same for ⅋, by turning arrows around.
- Interleaving preserves composition, and preserves identities for `+`, the event type without
  pairs.
- The associativity, symmetry and unit bijections of step 10, as processes of bijections, are
  natural and coherent, so ⊗ is a symmetric monoidal structure, and so is interleaving with
  `+`. By the relabelling lemma of step 11, most of this reduces to relabellings and to
  equations between bijections of events.
- `curry`: a process over `(C && A) && B` read as one over `C && (A && B)`, a relabelling along
  associativity. It is compatible with composition in C, in B and in A (the three equations of
  plan §10). With turning around, and with the unit as dualizing object, this makes the
  processes a \*-autonomous category.
- With steps 18 and 19, the structure passes to fair protocols up to fair-trace
  equivalence.
- Optional: the snake identities with ⊗ on one side and ⅋ on the other,
  (id_A ⊗ η_A) ; (ε_A ⅋ id_A) = id_A and (η_A ⊗ id_{A^⊥}) ; (id_{A^⊥} ⅋ ε_A) = id_{A^⊥}; with
  the same operation on both sides the composite has no steps.
- Compiles when: the file builds.

### Step 13: new file, sequences and observations (placeholder `Sequences.v`)

- Layer: processes (decision 13). The step is about a single system. It is placed just before
  its first use, in step 14.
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
  decision 1. It can stay `Admitted` without blocking steps 14 and 16.
- Compiles when: the file builds (the bridge lemma may still be admitted).

### Step 14: new file, the composition lemma for processes

- Layer: processes (decision 13). The step uses no classes and no fairness (decision 14).
- Merge of sequences, synchronized on B.
- The traces of σ ; τ are the merges of a trace of σ and a trace of τ that agree on B. The
  merge hides the moves on B, so the statement goes through `observe` and the bridge lemma of
  step 13.
- Trace refinement is preserved by composition, so processes form a category up to trace
  refinement.

### Step 15: [Sig.v](Sig.v)

- Layer: protocols (decision 13). Steps 10 to 14 work on event types and do not need this
  file. Step 18 is the first that imports it.
- Signatures with three parts (decision 12), in the representation of open decision 13: the
  events `[A]`, the polarity of an event, the dual A^⊥, the tensor A ⊗ B with its polarity
  table, and the unit.
- Today Sig.v has signatures as pairs of types, with `[A]` their sum, `«A»` their product, and
  a componentwise product and sum of signatures. Nothing imports Sig.v, so it can change
  freely. What is kept of the category of signatures and of `«A»` is decided in this step.
- The label set of an arrow stays `[A] && [B]` (decision 11). `projL`, `projR`,
  `destruct_lolli_event`, the lemmas `projL_ProjR_eq` and `projL_projR_eps`, and the
  `unfold_proj*` tactics are about `[A] && [B]` and are used as they are.
- The classification of the labels of an arrow is their polarity in A^⊥ ⊗ B (decision 12). It
  describes protocols written by hand; for a composite the label does not say who initiates
  (plan §4).
- Optional (open decision 12): the label set `[A && B]` of the version before commit 9f3c175,
  with its inclusion into `[A] && [B]`.

### Step 16: new file, classed systems and fairness (placeholder `Fairness.v`)

- Layer: fair protocols (decision 13). The step is about a single system.
- Classed systems, following decisions 10 and 14: a record with a visible system over
  `C * Sil L`, `en : S -> set K` and the condition that every class on a step is enabled,
  parametrized by `serves : C -> K -> Prop`. How the condition treats the bottom state is
  fixed here.
- The system at rest: from a classed system, the one that offers ✓ exactly where `en` is
  empty (open decision 15). The ✓ of the stored system is not used.
- The constructor from a system and a class map on its labels, for systems written by hand.
- Forgetting classes: `snd` mapped over the events, then the conversion of step 13, giving a
  silent system over L.
- Entries (E, c, v) and the sequences of a classed system: the `traces` of its system at rest,
  with `en` of the state each step leaves paired into the event. This is a relabelling that
  depends on the state.
- `fair`: the sequence ends with ✓ or ↺, or every class is infinitely often served or not
  enabled, `forall k, alw (ev (ok_at k)) w`.
- Fair traces: the observations of the fair sequences, with E and c dropped.
- Refinement ⊑ as inclusion of fair traces, for classed systems with the same labels and any
  class types; reflexivity and transitivity.
- Lemmas: fairness is closed under suffixes; with no classes every sequence is fair and the
  fair traces are the traces of the process obtained by forgetting the classes (decision 14).
- Compiles when: the file builds.

### Step 17: new file, the scheduler (placeholder `Sched.v`)

- Layer: fair protocols (decision 13). The step is about a single system.
- Deadline states and a pointed state space for them (open decision 2).
- `Sched K`: states `K -> nat`; a step labelled (E, c, E′) requires a smaller deadline for
  every class in E and E′ that c does not serve.
- `Fair`: the classed system run in step with `Sched`, started from every deadline function,
  with ✓ where `en` is empty (decision 14). It is a silent system over L: an event `(c, x)`
  keeps only `x`. The `trans_pc` obligation.
- Realization theorem, in two parts:
  - the sequences of `Fair α`, with deadlines forgotten, are the fair sequences of α.
    Soundness: an unfair sequence would make a deadline decrease forever. Completeness: take as
    deadline the distance to the next entry that serves or disables the class (open decision 1);
  - `traces (louden (Fair α))` are the fair traces of α, by the bridge lemma of step 13.
- Corollary: α ⊑ α′ iff `refines (Fair α) (Fair α′)`. The simulation of step 8 then proves ⊑.
- Test: the example P of plan §5, whose `Fair` has traces `aⁿ✓`.
- Optional: `inev` and the notion of realization (plan §9), with `Fair` as an instance.
- Compiles when: the file builds with the realization theorem proven, or admitted until open
  decision 1 is settled.

### Step 18: new file, fair protocols with their operations

- Layer: fair protocols (decision 13).
- The record: the state type, its order, the class type K_σ, and a classed system over the
  events `[X]` of a signature X (steps 15 and 16), so its events are `set K_σ * Sil [X]`. An
  arrow A ⊸ B is a fair protocol on A^⊥ ⊗ B, with the events `set K_σ * Sil ([A] && [B])`
  (decision 12). There is no well-formedness condition beyond decision 10 (see open
  decision 11). Nothing requires a protocol to accept a move (decision 7).
- The protocol under a fair protocol: its classes and `en` forgotten (step 16). A fair
  protocol with an empty class type has the traces of the protocol under it (decision 14).
- Composition, ⊗, ⅋, interleaving and negation: the steps are those of processes (step 11).
  The classes are K_σ + K_τ, a step in which both sides move carries the classes of both, and
  `en` is the sum, so the result is at rest when both sides are. A class of one side stays
  enabled when the other side refuses its move.
- The identity, η_A : 1 ⊸ A^⊥ ⊗ A, ε_A : A ⊗ A^⊥ ⊸ 1 and `n_A : A ⊸ A^⊥`, with no classes. As
  processes all four are the identity, relabelled onto another event type. In `n_A` the step
  is a fork for each A⁻ event and a join for each A⁺ event.
- Forgetting classes and forgetting polarities commute with every operation.
- Isomorphism of fair protocols: an isomorphism of processes (step 11) with a bijection of
  classes that preserves `en`. It implies equal fair traces.
- Lemmas: the composite, σ ⊗ τ and σ ⅋ τ are fair protocols, that is, the conditions of
  decision 10 are preserved; the laws of processes hold for fair protocols up to renaming of
  classes; `n_A ; n_{A^⊥}` is the identity.

### Step 19: new file, the composition lemma for fair protocols

- Layer: fair protocols (decision 13). The version for processes is step 14, and its merge of
  sequences is used here.
- The fair sequences of σ ; τ are the merges of a fair sequence of σ and a fair sequence of τ
  that agree on B, where a component that moves finitely often ends with its ✓. The lemma is
  stated for arbitrary protocols.
- Refinement is preserved by composition, so protocols form a category up to refinement.
- The same for ⊗ and ⅋, with nothing to agree on: the fair sequences of σ ⊗ τ and of σ ⅋ τ are
  the merges of a fair sequence of σ and a fair sequence of τ, in which two entries are joined
  only as the operation allows. Refinement is preserved by both.

### Step 20: new file, live protocols

- Layers (decision 13): `accepts` and the first condition of `live` are about protocols. The
  second condition is about fair protocols, and holds trivially with no classes.
- `accepts`: a state accepts a neighbour's move by a one-sided step or by a relay. Taking it
  only in a join does not count. Neutral events of A and of B are never required (plan §7).
- `live`, following open decision 9: every reachable state accepts every move of a neighbour,
  and from every reachable state the protocol can keep its run fair whatever its neighbours do.
- A protocol written by hand that never refuses is live (open decision 7).
- The identity is live, and live protocols are closed under composition. For ⊗ and ⅋ see open
  decision 14.
- `n_A`, η_A and ε_A are not live.
- A live protocol is free of magic: every finite run extends to a fair one.
- Optional: a protocol that refuses a move has the same fair traces in every context as one
  that accepts it and can never be at rest afterwards (plan §3).

### Step 21: new file, copycats and atomic specifications

- Layers (decision 13): the stalling copycat, the sequential type T with its class forgotten,
  and `T ; cc` built from them are protocols, compared by traces. The fair and shared-class
  copycats, T with its class, and progress are about fair protocols.
- The fair, shared-class and stalling copycats. They are live, and idempotent up to fair-trace
  equivalence.
- A sequential type T as a protocol that refuses calls while it is busy, with the behaviour
  chosen for calls it cannot serve yet (plan §11).
- `T ; cc` is live and has the atomic traces, with the copycat's progress guarantee.
- Linearizability as I ⊑ T ; cc, for a live I.
- With the stalling copycat: refinement into `T ; cc` is inclusion of traces, which should be
  linearizability as a safety property (plan §11; to check).
- The example σ₀ of plan §10: fixed by the copycat, and not live.

### Step 22: new files, examples and embeddings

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

SilEvents, Sig, LCoalg, SilLTS, VisLTS, Traces, Refinement, Simulation, label composition,
processes with their operations, the \*-autonomous structure, sequences and observations, the
composition lemma for processes, classed systems and fairness, the scheduler, fair protocols
with their operations, the composition lemma for fair protocols, live protocols, copycats and
atomic specifications, examples and embeddings. Sig keeps its place: no file before step 18
imports it.

Today the comobj entries are SilEvents, Exception, Sig, LCoalg, SilLTS, VisLTS, Traces,
Refinement and Simulation. Nothing imports Exception.v, so its entry can go whenever the file
does.

## Risks

- There are no examples in the repository at the moment (step 9), so nothing exercises `louden`
  and `traces` on a concrete system.
- The bridge lemma (step 13) relates a transfinite least fixpoint (`louden`) to sequences, and
  may be the hardest proof before step 17. It can stay admitted without blocking steps 14,
  16 and 17.
- The realization theorem (step 17) is the link between fair protocols and their realization.
  Until it is proven, refinement as inclusion of fair traces and `refines` on `Fair` are two
  different notions.
- Deadline states (open decision 2) must fit the typeclass discipline.
- The conversion between silent systems over E and visible systems over `Sil E` (step 13) sits
  under step 14 and under the fair layer. The carriers coincide but the records do not, so it
  has to be checked that the typeclass instances found for one are found for the other.
- Pairing `en` into the events (step 16) is a relabelling that depends on the state. Its
  pre-continuity has to be checked for state spaces that are not flat.
- The composition lemma (step 19) is the main proof about fair protocols. Everything about
  composition being a congruence depends on it.
- `Fair σ` is not live, and `Fair σ ; Fair τ` is not `Fair (σ ; τ)`. `Fair` must be applied
  last (plan §9); nothing in steps 18 to 21 should compose realized systems.
- The definition of `live` (open decision 9) is a game. It is harder to state and to use in
  Rocq than a condition on single states, and steps 20 and 21 depend on it. With infinitely many
  enabled classes it may also need countability (open decision 7).
- Vacuous refinements are excluded by a hypothesis, not by the model. A theorem that concludes
  something about an implementation from I ⊑ S must assume that I is live.
- With forks and joins a label does not say who initiates (decision 11). A lemma that reads
  ownership off a label holds for protocols written by hand, or for the sub-class without forks
  and joins, and not for composites in general.
- The \*-autonomous structure of step 12 is not taken from the literature. Its main laws were
  checked by hand and the coherence laws were not checked at all (plan §10), so a law may turn
  out to fail.
- The laws of step 12 are stated up to isomorphism of processes, over nested `&&`. If the
  relabelling lemma of step 11 does not carry most of them, each coherence law is a separate
  proof about products of one-state systems.
- With three types per signature (open decision 13), every use of A^⊥ ⊗ B goes through an
  isomorphism of event types. This is the reason for the recommendation there.
- Decision 13 relies on fair protocols reusing the operations of processes. Two things may
  keep the reuse from being free: the classes of a composite live in K_σ + K_τ, so its events
  are relabelled, and `en` is on the states, outside the events. If the definition for
  processes does not carry them, step 18 defines each operation a second time and proves
  that forgetting classes relates the two. With the order of decision 15 this is found out
  only at step 18, after the process steps are written.
- With decision 14 the ✓ of a classed system is derived from `en`. The sequences, `Fair` and
  the bridge lemma then go through a derived system, and the typeclass instances and the
  pre-continuity obligations have to be found for it too.
- Events contain a set of classes and are compared with `eq`, so equal sets have to be equal as
  terms. Set extensionality is already used in `structures/DCPOCDLs.v`.
