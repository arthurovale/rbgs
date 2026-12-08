# Fairness in coalgebra spans: design plan

Status: design, not yet implemented. Last updated 2026-11-30: per-class divergence is dropped.
Classes serve fairness only and are never observed; observations are fair traces with ✓ and ↺
(divergence of the whole system), as in IOA. The paper's per-agent ÷ is recovered at the
embedding, from calls left pending (§12). 2026-11-28: fobs is the grounding semantics; Fair_p is
a deferred track.

This document describes how fairness is meant to work in the coalgebra-spans model formalized in
`comobj/`. The drafts it builds on live in `async-ccal/drafts/coalgebra spans/` (v3 sources,
`Untitled.txt`, and the slides).

## Glossary

| Term | Meaning |
|---|---|
| own move | a move a protocol initiates itself: a source request (A⁻), a target response (B⁺), a pair of both, or a silent step |
| relay | a two-sided move where a neighbour initiates one half and the protocol completes the other in the same step |
| join | a two-sided move A⁺×B⁻ that connects the initiatives of two neighbours |
| class | a fairness class, as in an IOA partition; each protocol has its own class set K_σ, which is part of the protocol, not of its type. Classes are never observed |
| class map | p_σ, assigning to each own visible move of σ a set of classes from K_σ (possibly empty) |
| obligation map | g : L + T → set K, the classes a move discharges; empty for moves that carry no obligation |
| active class | a class with an own move available in the current state |
| budget | (deferred track, §4) a counter, picked by countable choice, bounding how long an active class may wait |
| quiescent | no class is active: nothing is owed |
| ✓ | marks a complete finite trace, produced at quiescent states |
| ↺ | marks divergence of the whole system: the run ends in an infinite silent tail, or takes a ↺ transition |
| dead end | a point where an owed move is impossible, so the run has no fair continuation and is excluded from the semantics |

## 0. Goal and scope

- comobj formalizes the coalgebra-spans model. The model of the live compositional
  linearizability paper is not formalized directly; it should be definable inside this one.
- Fairness is weak fairness per class, as in IOA: a class that stays enabled eventually moves.
  It is built into the semantics.
- The grounding semantics is fobs (§8): fair runs, observed by their visible labels, ✓ and ↺.
  Refinement is inclusion of fobs (§9), proved with a fair simulation that is sound for it.
- Divergence is observed only for the whole system (↺), as in the drafts. Per-class divergence
  markers were worked out and dropped (§13); the paper's per-agent ÷ is recovered at the
  embedding (§12).
- Deferred track: Fair_p (§4, §6), an operational route to the same traces through ordinary
  saturation. The goal there is to show that ordinary refinement and simulation applied to
  Fair_p σ agree with the main line.
- Deferred: the starvation token ⊛. It is only needed for properties stated under arbitrary
  scheduling, such as lock-freedom and wait-freedom.

## 1. Interfaces and labels

- A signature is A = (A⁻, A⁺). A⁻ events are initiated by A's client and A⁺ events by A's
  provider, so σ : A ⊸ B is the client of A and the provider of B. Signatures carry no class
  information (§2).
- σ is labelled by [A] & [B] = [A]×[B] + [A] + [B]: the product in Set_ε of the flattened label
  sets. Mixed pairs are included.
- Composition does not need signatures: it synchronizes on [B] and hides, using the label
  composition table from the drafts.
- Ownership splits σ's labels three ways:

| Part | Labels | Meaning |
|---|---|---|
| Own | A⁻, B⁺, A⁻×B⁺ | σ initiates every half |
| Relay | A⁻×B⁻, A⁺×B⁺ | a neighbour initiates one half, σ completes the other |
| Env | A⁺, B⁻, A⁺×B⁻ | neighbours initiate; A⁺×B⁻ joins two neighbours |

- Optional well-formedness classes: no joins; no mixed pairs (this recovers the drafts'
  [A & B]); receptivity.

### Paired moves

| | Relay (a⁻, b⁻), (a⁺, b⁺) | All-own pair (a⁻, b⁺) | Join (a⁺, b⁻) |
|---|---|---|---|
| Who initiates | a neighbour starts it; σ completes it | σ, on both sides | both neighbours |
| Classified by | the neighbour that initiates it | σ | each neighbour, for its own half |
| Obligation for σ | none | the classes p_σ gives it | none; each neighbour enforces its own half |
| Typical use | identity, synchronous relabelling, global events (crash, later ⊛) | IOA broadcast outputs, synchronous replication | rendezvous channel |

- An all-own pair needs both neighbours to accept in the same step; if either refuses forever,
  the run is unfair and excluded (with budgets, a dead end).
- A join couples the neighbours' schedules: runs in which one neighbour's owed half is refused
  forever are unfair and excluded (with budgets, runs whose budgets don't line up dead-end).
  This is how a rendezvous blocks.
- Labels of a composite are not classified by ownership: σ's all-own pair synchronized with
  τ's join can surface as a relay at the composite's boundary. This is harmless because a
  composite's fairness is judged per component (§5); ownership only matters for well-formedness
  of base protocols.
- With mixed pairs included, the drafts' polarity-coherence lemma, Approaches I/II, and the
  "why not dualize" remark in `Untitled.txt` are no longer needed.

## 2. Classes

- Classes belong to the protocol, as IOA's partition belongs to the automaton and not to its
  signature. A protocol σ : A ⊸ B packages its state space S_σ, its class set K_σ and its class
  map p_σ. The type A ⊸ B depends only on the signatures.
- Obligations sit only with the initiator. p_σ assigns a set of classes from K_σ only to moves σ
  initiates: one-sided A⁻ and B⁺ events, all-own pairs (a⁻, b⁺), and silent steps. A move given
  the empty set carries no obligation. Each class is checked against σ's own enabledness.
- A class may group moves on both interfaces and silent steps, as an IOA task can mix outputs
  and internal actions.
- Silent steps carry their class as a tag ε_k with k ∈ K_σ, or no class (ε_∅). Silent steps
  need classes: otherwise a protocol in the middle of internal work has no active class, gets a
  premature ✓, and may idle forever in a composite.
- σ's obligation map g_σ is p_σ on own moves, {k} on ε_k, and empty on relays, joins,
  environment moves and ε_∅. Finiteness plays no role.
- Receivers carry no classes for events they receive. A protocol that initiates nothing (the
  identity, neutral copycats, chan) automatically carries no obligations.
- Protocols carry no assumptions about their environment. Fairness of the environment is
  obtained by composing with an environment protocol that guarantees it, or with a client
  policy (§10).
- Why not enforce classes on the receiving side: a receiver's obligation would be pending
  whenever the receiver is willing to accept the move, while the initiator is bound only
  relative to its own enabledness. These do not match, so a fair initiator that stops offering a
  move would still make the receiver's runs unfair, and σ ; id = σ would fail.
- Classes are never observed: they decide which runs are fair, and fobs records only visible
  labels, ✓ and ↺ (§8). So protocols with unrelated class sets are compared directly, with no
  relabelling (§9).
- A composite σ ; τ : A ⊸ C has classes K_σ + K_τ. Since classes belong to the protocol, not
  its type, the composite is again a protocol A ⊸ C.

## 3. What an author writes

- σ : S → Pd(F_{L,T} S), with F_{L,T} S = ⇑_ε(L + T) ⊗ ⇑S, where L = [A] & [B] and T = K_σ is
  the set of silent tags. This is the drafts' shape over the label set L + T. The extra T labels
  are tagged silent steps ε_k; ε_∅ is the ordinary ε. The author also gives the class map p_σ on
  own visible moves.
- Divergence of the whole system is written as a step into the bottom state ↺_S, or as a silent
  loop. Authors never write ✓.
- In Coq, silent kinds are structured: labels are `Exc (option K_σ) L`, where `ex None` is the
  untagged ɛ and `ex (Some k)` is ɛ_k, and `Sil L` is the instance with K = Empty_set.
  [Tsil](SilLTS.v#L39) is indexed by the pair (K, L). A protocol is a record bundling the state
  type, its order, the class type K_σ, the class map, and the coalgebra.

## 4. Fair_p: budgets (deferred track)

On the main line, fairness is judged on runs by fobs (§8), and no budgets appear. Fair_p is the
operational presentation of the same fairness, kept for the deferred track.

Fair_p is applied once to each raw protocol. Its states are pairs (s, b), where b gives a
budget to each active class.

- Fair_p is generic in the label set: it only needs a label set L, silent tags T, classes K,
  and an obligation map g : L + T → set K. The protocol's class map supplies g (§2); ownership
  enters only through the well-formedness condition that g is non-empty only on own moves.
  Infinitely many simultaneously active classes are handled by countable choice, picking
  budgets so that only finitely many expire by any given step.
- Class k is active at s if some move ℓ available at s has k ∈ g(ℓ).
- A move ℓ is allowed only if every active class outside g(ℓ) has a positive budget.
  Afterwards each class in g(ℓ) gets a fresh budget by countable choice, if it is still active.
- Every step uses up one unit of the budget of each active class it does not discharge. While
  some budget is 0, only moves discharging that class may happen.
- A class that becomes active gets a fresh budget; one that becomes inactive loses it. This
  gives weak fairness.
- Fair_p adds a ✓ transition at every state with no active class.
- There is no ⊛ yet: if a budget runs out and the move it forces is impossible, the run
  dead-ends and is removed.

## 5. Composition

- Composition is defined on raw protocols: σ ; τ = step(σ•, τ•), with plain idling.
- A composite run is fair if its projection onto each component is fair for that component,
  judged with the component's own enabledness. So a component can idle forever only when it is
  quiescent, and a move σ offers that τ refuses forever keeps σ's class active, so the run is
  unfair and excluded. How fobs gets the components' enabledness is open (§16).
- In the deferred track, composing budgeted protocols gives the same runs: σ•'s idle steps use
  up budgets, and a refused owed move is a dead end.
- A composite step discharges the classes its initiating components assign to it: σ's classes
  for σ's own halves and silent steps, τ's classes for τ's. A hidden join in S ; chan ; R
  discharges both S's and R's. Whether the composite's labels must record this depends on how
  composite fairness is stated (§16).
- ✓ synchronizes: the composite offers ✓ only if both sides do.
- fobs(σ ; τ) is determined by fobs σ and fobs τ, as in IOA: the trace is their merge,
  synchronized on B with B hidden; it ends with ✓ if both do, and with ↺ if it has finitely many
  visible labels while some component runs forever.
- The composite's classes are K_σ + K_τ (§2).
- Unit and associativity laws hold up to canonical relabelling of classes, just as states
  already compose up to S × T: the identity has no classes, so σ ; id has K_σ + ∅ ≅ K_σ, and
  associativity uses the associativity isomorphism of +.

## 6. Computing traces operationally (deferred track)

On the main line, traces are given by fobs (§8). This section is the operational route to the
same traces, for a protocol, possibly a composite one:

1. Fair_p (§4), applied to each component.
2. Milner saturation removes every silent step, whatever its tag; an infinite silent tail
   becomes ↺.
3. Linear behaviour gives traces, including ✓ and ↺.

Theorem (deferred): traces(Sat(Fair_p σ)) = fobs(σ).

## 7. Shapes at a glance

| Stage | Coalgebra |
|---|---|
| raw | S → Pd(F_{L,T} S) |
| after Fair_p | S × B → Pd(F_{L,T}(S × B)) |
| composite | built from F^idle on each side → Pd(F_{L_A & L_C, T′}(…)), with T′ the silent tags of the composite (§16) |
| saturated | S → Pd(G_L S) |
| traces | S → Pd(Tr_L) |

- The row "after Fair_p" belongs to the deferred track; on the main line the composite is built
  from raw protocols.
- F_{L,T} S = (⇑(L + T + 1) ⊗ ⇑S) ⊕ Σ
- G_L S = (⇑L ⊗ ⇑S) ⊕ Σ
- Σ = {↺, ✓}
- F^idle adds a copy of ⇑S for idle steps.

## 8. Meaning: fobs, the grounding semantics

- fobs(σ) takes the fair runs of σ and observes each one:
  - keep its visible labels;
  - end with ✓ if the run stops quiescent;
  - end with ↺ if it ends in an infinite silent tail or takes a ↺ transition;
  - otherwise the trace is infinite.
- For composites, a run is fair if its projection onto each component is fair for that
  component (§5).
- Divergence is observed only for the whole system. A part of the system that stops making
  visible progress while others continue shows only as an infinite trace in which it never moves
  again, for instance a call that is never answered. Whether it spins or is stuck is not
  observed (§13).
- Validation: with no classes, fobs is the existing semantics, traces(Sat σ).
- Deferred track: traces(Sat(Fair_p σ)) = fobs(σ).
- How a run can end:

| Ending | Meaning |
|---|---|
| w✓ | complete: nothing owed |
| w↺ | divergence of the whole system |
| infinite | the run goes on forever with infinitely many visible labels |
| dead end | an owed move is impossible; the run is removed |

## 9. Refinement

- Refinement is inclusion of fobs: σ ⊑ σ′ iff fobs σ ⊆ fobs σ′, for σ, σ′ : A ⊸ B. Classes are
  never observed, so σ and σ′ may have unrelated class sets and need no relabelling.
  - It is reflexive and transitive.
  - It is preserved by composition, since fobs(σ ; τ) is determined by fobs σ and fobs τ (§5),
    and nothing is inferred from context: a run in which a partner refuses an owed move forever
    is unfair and excluded.
- Refinement is proved with a fair simulation, sound for inclusion of fobs. Like the existing
  simulation, it is a coinductive game with obligations that must be met within finitely many
  steps stated inductively inside it. On top of that, it matches ✓ and keeps the simulating run
  fair; divergence of the whole system is matched as the existing simulation already does. The
  existing simulation stays for systems without classes.
- Deferred track: ordinary refinement and the existing simulation, applied to Fair_p σ and
  Fair_p σ′, agree with refinement and the fair simulation.
- IOA-style fairness, judged in the composite, gives the same traces for a single protocol. In a
  composite it keeps more runs when a partner refuses own moves. The two agree when protocols
  are receptive.
- Refinement cannot be made vacuous by assumptions: no protocol carries receiver-side
  assumptions, so an implementation cannot assume more than its specification.

## 10. Where idempotents fit

- Fairness of the environment comes from outside the protocol: compose with an environment
  protocol that guarantees it, or with a client policy, i.e. an idempotent that filters traces.
  For example V_f = V ; C_fair, where the client C_fair initiates 1 and 2 with classes {1} and
  {2} and always offers both.
- Idempotents express conditions on traces: assumptions on the environment, and obligations
  made visible through call/return.
- They cannot create fairness that depends on what is enabled: id_f ; − ; id_f is monotone and
  preserves joins, while fairness is neither. Silent divergence also passes through them.
- Copycats: the forwarding moves are own moves. If the copycat classifies them, it is fair
  (this is the paper's ⟦I_E⟧); if it leaves them unclassified, it may stall forever.

## 11. Examples

- Identity: diagonal relays only, so no obligations.
- Rendezvous: chan : Snd ⊸ Rcv with moves (send(v), recv(v)) ∈ Snd⁺ × Rcv⁻, which are joins.
- Synchronous replication: the primary's step (replicate(v)⁻, ok⁺) ∈ Backup⁻ × Store⁺, an
  all-own mixed pair.
- Fair client: V only accepts 1 and 2, so it carries nothing. The client C_fair initiates them,
  puts them in classes {1} and {2}, and always offers both, so V ; C_fair gives V_f.

## 12. Embeddings

- IOA:
  - α″ : (∂α/β)^⊥ ⊸ α°/β and β″ : α°/β ⊸ ∂β/α, where A^⊥ = (A⁺, A⁻);
  - an output the partner consumes is an all-own mixed pair (a broadcast);
  - inputs are Env moves, and internal actions are ε_k;
  - IOA's partition becomes the protocol's class map, on outputs and internal actions; a task
    may mix outputs on both sides and internal actions.

  To prove: for input-enabled automata, fobs, with ✓ and ↺ forgotten, equals IOA's fair
  behaviours.
- The live linearizability paper:
  - each layer's classes are its agents, with each own move classified by the agent performing
    it; fairness per component plays the role of the paper's well-scheduling;
  - the paper's ÷_α is not tracked in comobj. In the paper
    (`async-ccal/POPL2027/Linearizability-Progress-alt/new-core.tex`), ÷ completes a call that
    never returns in a well-scheduled trace, its position does not matter for refinement, and
    composition is Funcdiv(Forgetdiv Σ ; Forgetdiv Τ): compose without ÷, then add ÷ to every
    call left pending. fobs already shows which calls are never answered, so the embedding maps
    fobs σ to the paper's traces with Funcdiv. It should commute with composition, since the
    paper's composition is itself composition without ÷ followed by Funcdiv;
  - the scheduler counter corresponds to fairness of runs in fobs, and to Fair_p in the deferred
    track;
  - ⟦I_E⟧ becomes the fair copycat, so the paper's category sits in the Karoubi envelope.

  This covers the fair-scheduling fragment.

## 13. Kept in reserve

- Per-class divergence markers (worked out 2026-11-25 to 2026-11-30, then dropped). The goal was
  to observe divergence of one class or agent while the rest of the system continues. Making it
  compositional needed agents named by the signatures and shared across interfaces (per-protocol
  classes become observable after hiding), hiding as binding of the agents local to the hidden
  interface, only injective renamings of agents, markers as a set at the end of each trace
  (pinning a marker where an agent's silent activity starts is not compositional), and visible
  composite steps carrying the agents of their hidden parts. It was dropped because the paper's
  ÷ only marks calls left pending, which fobs already shows (§12). What is lost: telling apart,
  for one agent while others continue, spinning forever from being stuck. Revisit if that
  distinction is ever needed.
- Nested fixpoints in the trace map (Urabe–Shimizu–Hasuo style): fair traces as a greatest
  fixpoint over a least one, on `S × index → set (Tr _)`, where the index holds the obligations
  still open in the current round. It needs no counters and no runs, hence no choice, but
  requires finitely many active classes per state, and silent steps must be handled inside the
  fixpoint (a silent step may never re-enter the outer fixpoint). Considered on 2026-11-27 as an
  alternative to fobs on runs.
- ⊛: add it later as a global two-sided event that releases only classes of the protocol that
  emits it.

## 14. Coq roadmap

The implementation plan is in [fairness-roadmap.md](fairness-roadmap.md), organized as a single
pass in which each existing file is visited once. In short:

1. Existing files in dependency order, adding silent kinds (`Exc (option K)`, with `Sil` as the
   no-kinds instance) and ✓ in the same visit: SilEvents, LCoalg (likely unchanged), SilLTS,
   VisLTS (saturation forgets kinds), Traces.
2. New files: runs and temporal operators; fobs (observations validated against
   `traces (louden α)`, classes, fairness and ✓).
3. Remaining existing files: Refinement (adds refinement as inclusion of fobs), Simulation,
   TraceExamples. The whole development builds again here.
4. New file: the fair simulation, sound for refinement.
5. Signatures and protocols: [Sig.v](Sig.v) events as Prod.omap [A] [B], ownership and label
   disciplines; then new files for label composition, protocols and composition, examples and
   embeddings.
6. Deferred track: Fair_p and the theorem traces(Sat(Fair_p σ)) = fobs(σ); agreement of
   ordinary refinement and simulation on Fair_p _ with the main line.

## 15. Proof obligations

- With no classes, fobs agrees with traces(Sat σ).
- The fair simulation is sound for refinement.
- The fobs of a composite is the composite of the fobs.
- Refinement is a preorder and is preserved by composition.
- The fair copycat is idempotent, and the identity is neutral.
- IOA agreement; the embedding of the paper, through Funcdiv, commutes with composition.
- From the drafts: ω1-continuity of saturation, and the Hasuo–Jacobs–Sokolova side conditions
  under ω1.
- Deferred track: Fair_p captures exactly the weakly fair runs; traces(Sat(Fair_p σ)) =
  fobs(σ); ordinary refinement and simulation on Fair_p _ agree with the main line.

## 16. Open decisions

- Write out the label composition table for pairs: restate the drafts' rules
  (((a,b),(b,c)) ↦ (a,c), ((a,b), b) ↦ a, (b, (b,c)) ↦ c, (b,b) ↦ ε, plus idling) for mixed
  pairs, and specify which classes each composite step discharges.
- Offer IOA-style refinement as an extra on the receptive class?
- How fobs judges a composite's runs with each component's own enabledness:
  - fobs of a composite is defined by projecting runs onto the components. Composite labels then
    carry no classes;
  - or fobs takes the activeness of states as a parameter, and composition adds the
    components'. A composite step must then record the classes it discharges, including a
    visible step whose hidden part discharges a class (S ; chan shows R's recv and hides S's
    send). `Exc` labels cannot attach a kind to a visible step, so this needs either labels that
    can, or composites that split such a step into the visible step followed by a silent step
    carrying the class.
- The exact definition of the fair simulation, in particular how it keeps the simulating run
  fair (candidate: delayed simulation).
