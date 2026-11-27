# Fairness and per-class divergence in coalgebra spans: design plan

Status: design, not yet implemented. Last updated 2026-11-26.

This document describes how fairness and per-class divergence are meant to work in the
coalgebra-spans model formalized in `comobj/`. The drafts it builds on live in
`async-ccal/drafts/coalgebra spans/` (v3 sources, `Untitled.txt`, and the slides).

## Glossary

| Term | Meaning |
|---|---|
| own move | a move a protocol initiates itself: a source request (A⁻), a target response (B⁺), a pair of both, or a silent step |
| relay | a two-sided move where a neighbour initiates one half and the protocol completes the other in the same step |
| join | a two-sided move A⁺×B⁻ that connects the initiatives of two neighbours |
| class | a fairness class, as in an IOA partition; each protocol has its own class set K_σ, which is part of the protocol, not of its type |
| class map | p_σ, assigning to each own move of σ a set of classes from K_σ (possibly empty) |
| obligation map | g : L + T → set K, the classes a move discharges; empty for moves that carry no obligation |
| guarantee | a class on a move the protocol initiates: the protocol must take such moves in time |
| active class | a class with an own move available in the current state |
| budget | a counter, picked by countable choice, bounding how long an active class may wait |
| quiescent | no class is active: nothing is owed |
| ✓ | marks a complete finite trace, produced at quiescent states |
| ÷_k | marks that class k diverges (it takes infinitely many silent steps and finitely many visible ones) |
| dead end | a state where an owed move is impossible; the run is removed from the semantics |

## 0. Goal and scope

- comobj formalizes the coalgebra-spans model. The model of the live compositional
  linearizability paper is not formalized directly; it should be definable inside this one.
- Fairness is weak fairness per class, as in IOA: a class that stays enabled eventually moves.
  It is built into the semantics.
- Divergence is tracked per class with markers ÷_k, playing the role of the paper's ÷_α.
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

- An all-own pair needs both neighbours to accept in the same step; if either refuses, the run
  dead-ends.
- A join couples the neighbours' schedules: runs where their budgets don't line up dead-end.
  This is how a rendezvous blocks.
- Labels of a composite are not classified by ownership: σ's all-own pair synchronized with
  τ's join can surface as a relay at the composite's boundary. This is harmless because Fair_p
  is never reapplied to composites; ownership only matters for well-formedness of base
  protocols.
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
  premature ✓, may idle forever in a composite, and D cannot attribute its divergence.
- σ's obligation map g_σ is p_σ on own moves, {k} on ε_k, and empty on relays, joins,
  environment moves and ε_∅. Finiteness plays no role.
- Receivers carry no classes for events they receive. A protocol that initiates nothing (the
  identity, neutral copycats, chan) automatically carries no obligations.
- Protocols carry no assumptions about their environment. Fairness of the environment is
  obtained by composing with an environment protocol that guarantees it, or with a client
  policy (§10).
- Why not enforce classes on the receiving side: a receiver's budget would tick whenever the
  receiver is willing to accept the move, while the initiator is bound only relative to its own
  enabledness. These do not match, so a fair initiator that stops offering a move would still
  make the receiver's runs dead-end, and σ ; id = σ would fail.
- A composite σ ; τ : A ⊸ C has classes K_σ + K_τ. Since classes belong to the protocol, not
  its type, the composite is again a protocol A ⊸ C.

## 3. What an author writes

- σ : S → Pd(F_{L,T} S), with F_{L,T} S = ⇑_ε(L + T) ⊗ ⇑S, where L = [A] & [B] and T = K_σ is
  the set of silent tags. This is the drafts' shape over the label set L + T. The extra T labels
  are tagged silent steps ε_k; ε_∅ is the ordinary ε. The author also gives the class map p_σ on
  own visible moves.
- Global divergence is written as a step into ÷_S. Divergence of class k is written as an ε_k
  loop (a combinator div_k can package it). Authors never write ÷_k or ✓.
- In Coq, silent kinds are structured: labels are `Exc (Silent K_σ) L`, a generic exception
  type with a wrapper for silent kinds (ɛ for no class, ɛ[k] for class k), and the current
  `Sil L` is the instance with no kinds. [Tsil](SilLTS.v#L38) is indexed by the kinds. A
  protocol is a record bundling the state type, its order, the class type K_σ, the class map,
  and the coalgebra.

## 4. Fair_p: budgets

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

- Composition is defined on budgeted protocols: σ ; τ = step(σ•, τ•).
- The idle steps added by σ• use up budgets, so a component can idle forever only when it is
  quiescent.
- Every composite step carries the classes its initiating components assign to it: σ's classes
  for σ's own halves and silent steps, τ's classes for τ's. Most hidden steps have one
  initiator; a hidden join in S ; chan ; R has two, so it carries both S's and R's classes. A
  composite's silent tags are therefore sets of classes from K_σ + K_τ. These tags are used by
  D (§6); budgets stay in the components' states.
- ✓ synchronizes: the composite offers ✓ only if both sides do.
- The composite's classes are K_σ + K_τ (§2).
- Unit and associativity laws hold up to canonical relabelling of classes, just as states
  already compose up to S × T: the identity has no classes, so σ ; id has K_σ + ∅ ≅ K_σ, and
  associativity uses the associativity isomorphism of +.

## 6. Computing traces

For a protocol, possibly a composite one:

1. D, the divergence marking. For each class k:
   - in normal mode, a counter makes k's silent runs between its visible steps finite;
   - right after a visible step of k, or at the start, the run may guess ÷_k and switch to
     divergent mode;
   - in divergent mode, k's visible steps are disabled and Fair_p's budget forces k to keep
     taking silent steps tagged with k.

   The markers ÷_k are new visible labels: D adds the label set K_÷ = {÷_k | k ∈ K}, a copy of
   the class set K of the protocol being observed (K_σ for a base protocol, K_σ + K_τ for a
   composite). A step tagged with several classes counts for each of them: as visible if its
   label is visible, as silent if it is hidden.
2. Milner saturation removes every silent step, splicing all tagged silent steps the same way.
3. Linear behaviour gives traces, including ✓.

D runs after composition because a class can diverge only in the composite, for example through
hidden chatter between a client and a server.

Example: ε_1 2 ε_1 2 … becomes ÷_1 2 2 2 …

## 7. Shapes at a glance

| Stage | Coalgebra |
|---|---|
| raw | S → Pd(F_{L,T} S) |
| after Fair_p | S × B → Pd(F_{L,T}(S × B)) |
| composite | built from F^idle on each side → Pd(F_{L_A & L_C, T′}(…)), with T′ the sets of classes from K_σ + K_τ |
| marked (D) | S′ → Pd(F_{L + K_÷, T} S′), where S′ adds the modes |
| saturated | S′ → Pd(G_{L + K_÷} S′) |
| traces | S′ → Pd(Tr_{L + K_÷}) |

- F_{L,T} S = (⇑(L + T + 1) ⊗ ⇑S) ⊕ Σ
- G_L S = (⇑L ⊗ ⇑S) ⊕ Σ
- K_÷ = {÷_k | k ∈ K}: the divergence markers added by D, one per class of the protocol being
  observed.
- Σ = {⊥, ✓}
- F^idle adds a copy of ⇑S for idle steps.

## 8. Meaning: fobs, the reference definition

- fobs(σ) takes the fair runs of σ and observes each one:
  - keep its visible labels;
  - insert ÷_k after k's last visible step, for every class k that diverges;
  - end with ✓ if the run stops quiescent;
  - end with ÷ if it ends in an infinite silent tail.
- Correctness lemma: traces(Sat(D(Fair_p σ))) = fobs(σ). For composites, a run is fair if its
  projection onto each component is fair for that component.
- How a run can end:

| Ending | Meaning |
|---|---|
| w✓ | complete: nothing owed |
| ÷, or ÷_k mid-trace | divergence, of the whole system or of class k |
| dead end | an owed move is impossible; the run is removed |
| ⊥ | error |

## 9. Refinement

- Refinement is inclusion of the computed traces up to relabelling of classes: σ ⊑ σ′ iff there
  is a map h : K_σ → K_σ′ such that renaming σ's markers along h turns every trace of σ into a
  trace of σ′. This is needed because σ and σ′ have unrelated class sets.
  - It is reflexive (h = id) and transitive (compose the maps).
  - It is preserved by composition: σ ⊑ σ′ via h gives σ ; τ ⊑ σ′ ; τ via h + id, since
    composition is monotone and nothing is inferred from context (a partner that refuses a move
    produces a dead end).
  - h only renames markers in traces; each protocol's fairness is still computed with its own
    classes. Weak fairness is not monotone in how fine the partition is, but h never changes
    which runs are fair.
  - A specification with a single class can absorb all of an implementation's markers, reading
    "some activity diverged here": the IOA pattern of a coarse specification with a finer
    implementation.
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

  To prove: for input-enabled automata, fobs equals IOA's fair behaviours.
- The live linearizability paper:
  - each layer's class set is Agents, with each move classified by the agent performing it; a
    composite has Agents + Agents, and its tags are relabelled along the codiagonal
    ∇ : Agents + Agents → Agents before D, so agent α's steps in different layers count as one
    class and hidden chatter gives a single ÷_α;
  - the scheduler counter becomes Fair_p;
  - ÷_α becomes the markers;
  - ⟦I_E⟧ becomes the fair copycat, so the paper's category sits in the Karoubi envelope.

  This covers the fair-scheduling fragment.

## 13. Kept in reserve

- Agent-structured variant: with independent classes and a product state, saturation can run
  per class with ordered labels (÷_k below class-k labels), and ÷_k no longer depends on
  budgets.
- Urabe–Shimizu–Hasuo: fairness as a generalized Büchi condition and the marking as a parity
  condition, on set-based traces. This needs ν, which the drafts' powerdomain does not
  currently provide.
- ⊛: add it later as a global two-sided event that releases only classes of the protocol that
  emits it.

## 14. Coq roadmap

The implementation plan is in [fairness-roadmap.md](fairness-roadmap.md), organized as a single
pass in which each existing file is visited once. In short:

1. Existing files in dependency order, adding silent kinds (`Exc` with `Silent`/`Diverge`
   wrappers, `Sil` as the no-kinds instance) and ✓ in the same visit: SilEvents, LCoalg (likely
   unchanged), SilLTS, VisLTS (saturation forgets kinds), Traces.
2. New files: runs and temporal operators; fobs (observations validated against
   `traces (louden α)`, fairness and ✓, markers, relabelling).
3. Remaining existing files: Refinement (adds refinement up to relabelling), Simulation,
   TraceExamples. The whole development builds again here.
4. New files: Fair_p; D and the central theorem traces(Sat(D(Fair_p σ))) = fobs(σ); optionally
   simulation with classes.
5. Signatures and protocols: [Sig.v](Sig.v) events as Prod.omap [A] [B], ownership and label
   disciplines; then new files for label composition, protocols and composition, examples and
   embeddings.

## 15. Proof obligations

- Fair_p captures exactly the weakly fair runs.
- traces(Sat(D(Fair_p σ))) = fobs(σ).
- The traces of a composite are the composite of the traces.
- Refinement up to relabelling is a preorder and is preserved by composition.
- The fair copycat is idempotent, and the identity is neutral.
- IOA agreement, and the embedding of the paper.
- From the drafts: ω1-continuity of saturation, and the Hasuo–Jacobs–Sokolova side conditions
  under ω1.

## 16. Open decisions

- Write out the label composition table for pairs: restate the drafts' rules
  (((a,b),(b,c)) ↦ (a,c), ((a,b), b) ↦ a, (b, (b,c)) ↦ c, (b,b) ↦ ε, plus idling) for mixed
  pairs, and specify how class tags combine.
- Should the relabelling maps in refinement be arbitrary functions, or restricted (for example
  surjective)?
- Place markers canonically (right after k's last visible step), or let them float?
- Offer IOA-style refinement as an extra on the receptive class?
