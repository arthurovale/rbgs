# Fairness in coalgebra spans: design plan

Status: design, not yet implemented. Nothing below is proved in Rocq; §14 lists what has to be.
§16 records the alternatives that were considered and why they were set aside.

History:
- 2026-12-10: rewritten around two layers, protocols with classes and a scheduler that turns a
  finished protocol into a plain coalgebra whose traces are its fair traces. This replaced the
  2026-11-30 version, in which fairness was judged on runs (fobs) and refinement was proved with
  a fair simulation.
- 2026-12-11: mixed pairs are removed, so the labels are the drafts' [A & B] (§1).
- 2026-12-11: no protocol is required to accept anything. A refusal discards the runs that
  insist on the refused move (§3), and the property that implementations must have is stated
  separately: being live (§7). Dead states, the reserved class and ⟨T⟩ are gone.
- 2026-12-14: a protocol records the class on each step and the enabled classes on each state
  (§3); the class map on labels is no longer part of the definition. The transition systems
  underneath no longer have silent kinds: a protocol is a system whose events carry the class
  and say whether the step is silent (§13).
- 2026-12-15: the labels are the full product again: relays, forks and joins (§1). A step
  carries a set of classes (§3), a label no longer says who initiates (§4), and negation is a
  morphism (§10).
- 2026-12-17: signatures get a third part, the neutral events, so that σ : A ⊸ B is a protocol
  on one interface, A^⊥ ⊗ B (§1). Protocols get two operations that put them side by side, ⊗
  and ⅋, and the \*-autonomous structure is added to what has to be shown (§10, §14).
  Composition is unchanged. A compact closed version, which changed composition, was written
  the same day and set aside (§16).
- 2026-12-17: the model is factored into three layers: processes, protocols and fair protocols
  (§0). The operations and their laws belong to processes. Polarities and classes are added on
  top and add no operation. What was called "the two layers" is now the fair protocols and
  their realization by the scheduler.
- 2026-12-17: processes and protocols are stated without fairness. They may stop after any
  finite run, and have no ✓ to place, no `en` and no notion of being at rest. Those belong to
  fair protocols (§0, §3).

This document describes how fairness is meant to work in the coalgebra-spans model formalized in
`comobj/`. The drafts it builds on live in `async-ccal/drafts/coalgebra spans/` (v3 sources,
`Untitled.txt`, and the slides).

## Glossary

| Term | Meaning |
|---|---|
| process | a transition system over a set of events, with no polarities and no classes. Composition, the identity and the side-by-side operations are defined on processes (§0) |
| protocol | a process over a signature with polarities. From §2 on, "protocol" also covers fair protocols (§0) |
| fair protocol | a protocol whose steps carry classes and whose states carry `en`; compared by fair traces (§3, §6) |
| own move | a move a protocol initiates itself: a source request (A⁻), a target response (B⁺), a fork, or a silent step |
| relay | a two-sided move where a neighbour initiates one half and the protocol completes the other in the same step |
| fork | a two-sided move A⁻×B⁺, which the protocol initiates on both sides |
| join | a two-sided move A⁺×B⁻, which needs both neighbours to move at once. Taking a move only in a join is a refusal (§3) |
| class | a fairness class, as in an IOA partition; each protocol has its own class set K_σ, which is part of the protocol, not of its type. Classes are never observed |
| serves | the set of classes recorded on a step. In a protocol written by hand only its own moves carry any |
| enabled | `en s`, the classes owed at s; part of the protocol. In a protocol written by hand, the classes on the steps leaving s; in a composite, the sum of the components' |
| at rest | `en s = ∅`: nothing is owed. These are exactly the states that offer ✓ |
| refusal | a state refuses a neighbour's move when it has no step for it, or takes it only in a join. An owed move that is refused forever makes the run unfair, so the run is discarded (§3) |
| magic | a protocol in which some finite run that is reached has no fair completion; in the extreme it has no traces and refines everything |
| live | the property that rules out magic and is preserved by composition: the protocol accepts every move of its neighbours and can always keep its own promises (§7) |
| copycat | a buffering protocol cc : B ⊸ B; idempotent, and the identity of the Karoubi envelope (§10) |
| polarity | the part of its signature an event is in: −, + or neutral (§1) |
| neutral event | an event with a part initiated on each side of its interface, so neither side starts it alone. The relays of σ : A ⊸ B are the neutral events of A^⊥ ⊗ B (§1) |
| tensor | A ⊗ B has the events of A, those of B, and all pairs of one of each. On protocols there are two operations, σ ⊗ τ and σ ⅋ τ, which put σ and τ side by side (§1, §10) |
| negation | A^⊥ = (A⁺, A⁻, A^·). `n_A : A ⊸ A^⊥`, made of forks and joins, makes A and A^⊥ isomorphic; it is not live (§10) |
| scheduler | `Sched K`, a coalgebra holding one deadline per class; one implementation of fairness (§9) |
| `Fair σ` | σ run in step with the scheduler: a plain coalgebra whose traces are the fair traces of σ. This is σ's fair interior |
| realization | any coalgebra over σ whose runs are exactly σ's fair runs; `Fair σ` is one |
| ✓ | marks a complete finite trace. A process or a protocol may stop after any finite run; a fair protocol may stop only at the states at rest |
| ↺ | marks divergence of the whole system: the run ends in an infinite silent tail, or takes a ↺ transition |

## 0. Goal and scope

- The goal is a two-sided version of I/O automata to which the techniques of the live
  compositional linearizability paper apply. It is not a mechanization of that paper; the
  paper's model should be definable inside this one (§12).
- A protocol is a coalgebra (a labelled transition system). The objects of the model are not
  sets of traces and not pairs of specifications.
- Labels are one-sided events and all pairs of an event of each interface. Relays give the
  identity, and forks and joins give negation as a morphism (§1, §10). They are the events of
  one interface, A^⊥ ⊗ B, and the protocols are meant to form a \*-autonomous category (§10).
- Refinement is trace refinement: the existing `refines`, applied to fair interiors (§6).
- Fairness is weak fairness per class, as in IOA: a class that stays enabled is eventually
  served. Each component is judged by its own enabledness. A protocol may have any number of
  classes, so IOA automata with several tasks over shared state are expressible.
- The model has three layers, each built on the one before: processes, protocols and fair
  protocols. They are described at the end of this section.
- Fair protocols are where fairness is judged. Fairness is one predicate on label sequences,
  and fair protocols form a category up to refinement with no side condition (§1 to §7).
- The scheduler realizes a finished fair protocol. `Fair σ` is a plain coalgebra, with no
  classes, whose `traces` are the fair traces of σ. It is applied once, at the end (§9).
- Accepting every input is a property, not a requirement. It is part of being live (§7), which
  is asked of implementations and is what makes a refinement say something about every situation
  the implementation reaches.
- Fairness does not depend on the natural numbers. It is defined by the predicate of §5; the
  scheduler with ℕ deadlines is one implementation, justified by a theorem, and can be replaced.
- Divergence is observed only for the whole system (↺), as in the drafts. The paper's per-agent
  ÷ is recovered at the embedding (§12).
- Deferred: the starvation token ⊛, needed only for properties stated under arbitrary
  scheduling, such as lock-freedom and wait-freedom; and a simulation rule for refinement that
  does not require choosing deadlines by hand (§6).

### The three layers

| Layer | A signature is | What it adds | Compared by |
|---|---|---|---|
| Processes | a set of events | nothing: a process is a transition system over the events | traces |
| Protocols | a set of events with a polarity for each | who initiates each event | traces |
| Fair protocols | the same | classes on the steps and `en` on the states | fair traces |

- **Processes.** A process over a set of events E has steps labelled by an event of E or
  silent, and it can diverge (↺). It may stop after any finite run: nothing says where it has
  to go on. So its traces are its finite visible sequences, each followed by ✓, its infinite
  ones, and its divergences, and ✓ only marks that a trace is finite. The events of E, those
  of F and their pairs form the set written E ⊗ F in §1, and an arrow from E to F is a process
  over it. Composition (§4), the identity, the side-by-side operations and all their laws (§10)
  are defined and proved here. None of them uses polarities or classes.
- **Protocols.** A protocol is a process over a signature with polarities (§1). Polarity adds
  no arrows and no operations. It adds what is stated with it: the dual of a signature, the
  kinds of pairs (§1), accepting every move of a neighbour (§7), the protocols without forks
  and joins (§1), the stalling copycat (§10) and sequential objects (§11).
- **Fair protocols.** A fair protocol is a protocol whose steps carry classes and whose states
  carry `en` (§2, §3). A state is at rest when `en` is empty there, and a fair protocol may
  stop only at rest. This is where ✓ becomes a restriction. Its operations are those of
  processes with the classes carried along: a step in which both sides move carries the
  classes of both, and `en` is the sum (§4). This layer has fairness (§5), fair refinement
  (§6), the rest of being live (§7), the scheduler (§9), the fair copycat (§10) and progress
  for atomic specifications (§11).
- **The first two layers are free of fairness.** Nothing in them mentions classes, `en`,
  being at rest or fair runs, and each layer is defined from the one below it only. Trace
  refinement of processes is preserved by composition by a lemma about merging traces: a side
  that stops moving contributes a finite trace, which it always has (§5, §14).
- Lemma to prove: a fair protocol with no classes has the traces of the protocol under it.
  Nothing is owed, so it is at rest everywhere and every sequence is fair (§5).
- From §2 on, "protocol" means fair protocol unless it is said otherwise. §2 to §9 are about
  the fair layer.
- Forgetting the classes and `en` of a fair protocol gives a protocol, and forgetting the
  polarities gives a process. Both commute with composition, the identity and the side-by-side
  operations.
- The two refinements are not related by forgetting classes. Fair refinement between two fair
  protocols and trace refinement between the protocols under them imply each other in neither
  direction: a trace of the first may be unfair in the second, and an unfair run of the first
  may have a trace that the second lacks.
- Polarities and classes are independent of each other. Fairness, the composition lemma and
  `Fair` use no polarity, and nothing about polarity uses classes. The order "protocols, then
  fair protocols" is the order of safety, then liveness: linearizability as a safety property
  should be statable for protocols, with the stalling copycat (§11).
- ASProc is organized in the same way (§10): processes whose types do not tell input from
  output, with that distinction and the stronger properties added on top.

## 1. Interfaces and labels

- A signature is A = (A⁻, A⁺, A^·). A⁻ events are initiated by A's client and A⁺ events by A's
  provider. A neutral event, in A^·, has a part initiated by each of them, so neither starts it
  alone. [A] is the set of all events of A, and the polarity of an event is the part it is in:
  −, + or neutral. Signatures carry no class information (§2).
- For the layer of processes (§0) a signature is the set [A] alone. What this section says
  about events without saying who initiates them is about processes: the tensor as a set of
  events, the unit, and the labels of an arrow.
- A signature written by hand has no neutral events. They come from ⊗.
- The dual A^⊥ = (A⁺, A⁻, A^·) has the same events, with client and provider exchanged.
- The tensor A ⊗ B has the events of A, the events of B, and every pair of an event of A with
  an event of B. An event of A or of B keeps its polarity. The polarity of a pair (a, b):

| | b in B⁻ | b in B⁺ | b in B^· |
|---|---|---|---|
| **a in A⁻** | − | neutral | neutral |
| **a in A⁺** | neutral | + | neutral |
| **a in A^·** | neutral | neutral | neutral |

- The unit 1 has no events. Duality commutes with the tensor: (A ⊗ B)^⊥ = A^⊥ ⊗ B^⊥.
- A protocol on a signature X is the provider of X: it initiates X⁺ and receives X⁻. An arrow
  σ : A ⊸ B is a protocol on A^⊥ ⊗ B, so σ is the client of A and the provider of B.
- So σ is labelled by the one-sided events of [A] and [B], and by every pair of an event of [A]
  with an event of [B]. This is the full product of the two event sets, and there is no
  condition on a protocol's labels.
- For signatures written by hand, the pairs come in three kinds:

| Pair | Name | Who initiates | Polarity in A^⊥ ⊗ B |
|---|---|---|---|
| (a⁻, b⁻), (a⁺, b⁺) | relay | a neighbour initiates one half, and σ completes the other | neutral |
| (a⁻, b⁺) | fork | σ initiates both halves | + |
| (a⁺, b⁻) | join | both neighbours initiate, and σ takes each half only with the other | − |

- Composition synchronizes on [B] and hides. A label of σ and a label of τ with the same B move
  give the label made of the A part and the C part (§4).
- In a protocol written by hand, the label says who initiates:

| Part | Labels | Meaning |
|---|---|---|
| Own | A⁻, B⁺, forks | σ initiates |
| Relay | relays | a neighbour initiates one half, σ completes the other |
| Env | A⁺, B⁻ | a neighbour initiates |
| Join | joins | both neighbours initiate |

- A relay needs the neighbour on the other side to accept σ's half in the same step. If that
  neighbour refuses, the relay does not happen, so a relay passes refusals on unchanged. Typical
  uses: the identity, synchronous relabelling, global events (crash, later ⊛).
- A fork needs both neighbours to accept in the same step. Typical uses: a broadcast,
  synchronous replication, an IOA output that the partner consumes and that stays visible (§12).
- A join is a refusal in disguise: a protocol that takes a move only in a join refuses that move
  on its own. Since a refusal discards (§3), this has a defined meaning, and such a protocol is
  a building block that is not live (§7), like the sequential object of §11. A rendezvous is a
  join.
- A step can have several initiators: two in a join, and more after composition.
- The reading of the second table is not stable under composition (§4): in a composite, a label
  does not say who initiates.
- Dualizing does not change the events, so no ⊥ shows in the labels. The events of A^⊥ ⊗ B
  are the product `[A] && [B]` of [Sig.v](Sig.v), as in the drafts, where the source is not
  dualized (roadmap).
- On one interface, a neutral event is neutral for both sides. Each side initiates a part and
  waits for the other, so the event happens only when both have a step for it, like a handshake
  in CSP. This shows when an interface is itself a tensor. Let B = B₁ ⊗ B₂, let σ answer a
  `ping` of B₁⁻ with a `pong` of B₂⁺ in one step, and let τ send `ping` in a step of its own.
  The two labels differ on B, so the steps do not synchronize: σ has refused `ping`.

### What forks and joins are for

- **Relays give the identity.** The identity of §4 is made of relays.
- **Forks and joins give negation as a morphism.** The protocol `n_A : A ⊸ A^⊥` has a fork for
  each A⁻ event and a join for each A⁺ event (§10).
- **Composition is defined once.** On the full product the composition of labels needs no
  argument about signs.
- **Broadcast and rendezvous are single steps.**

What they cost:

- A step carries a set of classes, not at most one (§2).
- A label no longer says who initiates (§4).
- A and A^⊥ become isomorphic, so the difference between initiating and receiving is kept by
  liveness and not by the labels (§10).

### Protocols without forks and joins

- The labels without forks and joins are the drafts' [A & B]. Composing two such labels never
  produces a fork or a join (the drafts' polarity coherence).
- Take the protocols that use only [A & B] and put at most one class on a step, and only on
  their own moves and silent steps. They are closed under composition. For them a step has one
  initiator, every pair is a relay, and the second table holds for composites too.
- They are not closed under the ⊗ and ⅋ of §10, in which a joined step can carry two classes.
- This was the whole model from 2026-12-11 to 2026-12-15 (§16).

## 2. Classes

- Classes belong to the protocol, as IOA's partition belongs to the automaton and not to its
  signature. A protocol σ : A ⊸ B packages its state space S_σ and its class set K_σ, and each
  of its steps records the set of classes it serves, which is usually empty or a single class
  (§3). The type A ⊸ B depends only on the signatures.
- Obligations sit only with the initiators. In a protocol written by hand, only moves σ
  initiates carry a class: A⁻ and B⁺ events, forks, and silent steps. A move with no class is
  optional; a move with a class is owed.
- IOA partitions actions. Here a class is a set of steps, which is more general in two ways. The
  same label can occur on two steps with different classes, and one step can serve several
  classes. Composition needs both (§4). A partition of the labels gives classes of this kind,
  and that is how a protocol is usually written by hand.
- A step that serves several classes discharges all of them at once. In a composite this is a
  step with several initiators. A protocol written by hand may use it for tasks that overlap.
- A class may group moves on both interfaces and silent steps, as an IOA task can mix outputs
  and internal actions.
- A silent step of class k is written ɛ[k], and one with no class ɛ[∅]. Silent steps need
  classes: otherwise a protocol in the middle of internal work would be at rest, offer ✓, and be
  allowed to idle forever in a composite. A hidden move also keeps the class it served (§4).
- In a protocol written by hand, receivers carry no classes for events they receive. A protocol
  that initiates nothing (the identity) carries no obligations.
- Protocols carry no fairness assumptions about their environment. The one way a protocol
  assumes something about its environment is by refusing a move (§3). Fairness of the
  environment is obtained by composing with an environment protocol that guarantees it (§10).
- Why not enforce classes on the receiving side: a receiver's obligation would be pending
  whenever the receiver is willing to accept the move, while the initiator is bound only
  relative to its own enabledness. These do not match, so a fair initiator that stops offering a
  move would still make the receiver's runs unfair, and σ ; id = σ would fail.
- Classes are never observed: they decide which runs are fair, and traces record only visible
  labels, ✓ and ↺. So protocols with unrelated class sets are compared directly, with no
  relabelling (§6).
- A composite σ ; τ : A ⊸ C has classes K_σ + K_τ. Since classes belong to the protocol, not
  its type, the composite is again a protocol A ⊸ C.

## 3. Protocols

```
σ : A ⊸ B
  states    S, with a start state
  classes   K_σ
  steps     s —(c, x)→ s′     x a one-sided event, a pair, or silent;  c a set of classes
  en s      the classes owed at s
  ✓ at s    when en s = ∅

  rule      every class on a step leaving s is in en s
```

- σ : A ⊸ B is a protocol on the signature A^⊥ ⊗ B (§1). A protocol on any signature X is
  defined in the same way, with x an event of X or silent.
- This is the definition of a fair protocol (§0). The states and the steps with their labels
  are a protocol, which may stop anywhere, and the classes and `en` are what the fair layer
  adds. Being at rest and ✓ are defined here, from `en`. With the classes and `en` forgotten
  it is the protocol underneath, and with the polarities forgotten too it is a process.
- A step with c empty serves no class. The silent step that serves only k is the ɛ[k] of §2,
  and the silent step that serves nothing is ɛ[∅].
- A protocol written by hand gives a class map on the moves it initiates, as IOA gives tasks,
  and owes exactly what it can do: c is the class of x, or empty, and `en s` is the set of
  classes on the steps leaving s. None of this survives composition (§4), which is why the
  definition records the classes on the step and `en` on the state.
- Beyond the rule there is no well-formedness condition. In particular a state may refuse a move
  its neighbour initiates, and a step that the protocol does not initiate may carry a class.
  Such a protocol owes something it cannot do by itself, so it is not live (§7).
- A protocol with no classes is at rest everywhere, so it may stop anywhere.
- Divergence of the whole system is written as a step into the bottom state ↺_S, or as a silent
  loop. Authors never write ✓: it is offered exactly at the states at rest.
- c is part of the runs and not of the traces. It decides which runs are fair (§5), and
  refinement compares traces in which it is erased (§6).
- In Rocq, a protocol is a system in which every step is an event, over the events
  `set K_σ * Sil L`, together with `en`. `Sil L` is a visible label or ɛ. The transition
  systems underneath know nothing about classes (roadmap, decision 9).

### Refusals

A state refuses a neighbour's move when it has no step labelled by it and no relay for it. A
state that takes the move only in a join also refuses it. Composition makes runs disappear in
two different ways.

- **An alternative nobody takes.** A service accepts an operation its client never calls.
  Nobody owes anything, and every finite run that does happen can still be completed fairly.
  This is harmless.
- **An owed move that is refused forever.** The move stays enabled for its initiator and is
  never served, so the run is unfair (§5) and has no trace. The run is discarded.

So a refusal is an assumption about the environment: "my neighbour will not insist on this move
now". Runs that violate the assumption forever are discarded.

**Example.** σ owes b. τ outputs x, stops, and never takes b. Operationally x happens and σ
waits. σ's class is enabled forever and never served, so σ ; τ has no traces at all, and refines
every specification, including "x never happens". Such a composite is magic. §7 gives the
property that rules it out.

- Blocking that should be kept is written as "not enabled", not as a refusal. With calls and
  returns, a call is always accepted, and its return is owed only once it can be given. A
  blocked party is then one whose own step is not enabled, and its runs are kept.
- A refusal is the right tool when discarding is intended, as in §11, where a sequential object
  refuses a call while it is busy.
- Relation to the previous version, which required every protocol to accept everything and
  wrote "dead states": a protocol that refuses i in state s should have the same fair traces, in
  every context, as one that accepts i in s and moves to a state that accepts everything and can
  never be at rest.

## 4. Composition

For σ : A ⊸ B and τ : B ⊸ C, the composite σ ; τ has states (s, t) and classes K_σ + K_τ.
The states and the steps are those of the composition of processes (§0). The classes, `en` and
✓ are carried along as follows.

- **σ alone:** a step of σ that does not touch B. τ stays put, and the step keeps its classes.
- **τ alone:** the same on the other side.
- **Synchronized:** a step (c, x) of σ and a step (c′, y) of τ whose labels carry the same B
  move, which is hidden. The composite label is made of the A part of x and the C part of y, as
  in the drafts' table: ((a,b),(b,c)) ↦ (a,c), ((a,b), b) ↦ a, (b, (b,c)) ↦ c, (b,b) ↦ ε.
- Classes are not synchronized. c and c′ belong to different sets, K_σ and K_τ, and the
  interface B has only plain labels, so neither side sees the other's classes. The composite
  step carries both: the classes of c and those of c′, as classes of K_σ + K_τ.
- `en (s, t) = en s + en t`. Each side's enabledness is its own, even when the other side
  refuses the move. So a class can be enabled in the composite at a state where no step serves
  it.
- ✓ is offered when both sides offer it.
- There are no idle steps: a component that does not move is simply not part of the step.

For a move b⁺, the composite label by the kind of the two steps (b⁻ is symmetric):

| σ's step | τ takes b⁺ alone | τ's relay (b⁺, c⁺) | τ's join (b⁺, c⁻) |
|---|---|---|---|
| b⁺ alone | silent | c⁺ | c⁻ |
| relay (a⁺, b⁺) | a⁺ | (a⁺, c⁺) | (a⁺, c⁻) |
| fork (a⁻, b⁺) | a⁻ | (a⁻, c⁺) | (a⁻, c⁻) |

The composite is again a protocol: the rule of §3 is preserved. It also shows why the classes
are recorded on the step and `en` on the state. Nothing else determines them.

- **The class is not a function of the label.** The same visible label can arise in two ways
  with different classes. Let σ pass the client's `get` down by the relay (get_A⁻, get_B⁻), and
  also call get_A⁻ on its own to refresh, with class r. Let τ owe the call get_B⁻, with class q.
  In σ ; τ, the step get_A⁻ serves r when it is σ's refresh and q when it is τ's call. If the
  label decided the class, τ's calls would discharge σ's refresh, or the reverse.
- **`en` is not a function of the steps.** If σ owes b with class k and τ refuses b, no step
  with class k leaves (s, t), and k must still count as enabled there (§3).
- **The label does not say who initiates.** Two entries of the table show it. σ's own b⁺ with
  class k, against τ's join, gives a step labelled c⁻ that carries k: the label of a move the
  composite receives, on a step it owes. σ's fork with class k, against τ's join, gives
  (a⁻, c⁻): the label of a relay, on a step that σ owes and that needs the C side. So the second
  table of §1 describes protocols written by hand only.
- **A step can carry several classes.** Let ρ owe a⁺ with class k, let σ take a⁺ only in the
  join (a⁺, b⁻), and let τ owe b⁻ with class q. In ρ ; σ ; τ the three steps are one hidden
  step, which serves both k and q.

- The identity on A has one state, a step (x, x) for each event x of A, and no classes. For a
  signature written by hand these steps are the relays. It is neutral: σ ; id = σ.
- Unit and associativity laws hold up to canonical renaming of classes, just as states already
  compose up to S × T: σ ; id has K_σ + ∅ ≅ K_σ, and associativity uses the associativity
  isomorphism of +.
- How an explicit ↺ transition of one component composes is open (§15).

## 5. Fairness

A run is recorded as a sequence of entries (E, c, v):
- E is the set of classes enabled in the state the step leaves;
- c is the set of classes the step serves;
- v is the visible label, if any.

c and v are the step's label, so these sequences are the plain `traces` of the protocol, in
which every step is already an event, with `en` of the state added to each entry.

```
fair w   :=  w ends with ✓ or ↺,
         or  w is infinite and every class k has infinitely many entries with k in c or k ∉ E
```

- **Fair traces:** take the fair sequences, keep the visible labels, drop the silent entries,
  and turn an infinite silent tail into ↺.
- With no classes every sequence is fair, and the fair traces are the plain traces of the
  protocol: `traces` after `louden`, once the class component is dropped from its labels. Such a
  protocol is at rest at every state. This is the lemma of §0.

**Example.** P loops on an unclassed `a` and has a silent exit ɛ[k] to a state at rest. On
`a a a …` every entry has k in E and does not serve k, so the sequence is not fair. P's fair
traces are `aⁿ✓`.

**Composition lemma (to prove).** The fair runs of σ ; τ are the pairs of a fair run of σ and a
fair run of τ that agree on B. A component that moves only finitely often in the composite must
end at rest, which is its ✓. So the fair traces of σ ; τ are determined by those of σ and τ:
their merge, synchronized on B with B hidden, ending with ✓ if both do, and with ↺ if it has
finitely many visible labels while some component runs forever.

- The lemma holds because each component is judged by its own enabledness. It does not need any
  protocol to accept anything.
- A pair of fair runs that agree on B never contains an owed move refused forever. This is how
  the lemma accounts for discarded runs.
- The same should hold for the ⊗ and ⅋ of §10, with nothing to agree on: the fair runs of
  σ ⊗ τ and of σ ⅋ τ are the pairs of a fair run of σ and a fair run of τ.
- For processes the same merge needs no fairness. The traces of σ ; τ are the merges of a
  trace of σ and a trace of τ that agree on B. A side that moves only finitely often
  contributes a finite trace, which every process has. This is proved for processes, before
  classes (§0).

## 6. Refinement

- σ ⊑ σ′ iff the fair traces of σ are included in those of σ′, for σ, σ′ : A ⊸ B. Classes are
  never observed, so σ and σ′ may have unrelated class sets.
- For protocols, which have no classes, ⊑ is inclusion of traces. It is not related to ⊑
  between fair protocols by forgetting classes (§0).
- By the realization theorem (§9) this is `refines (Fair σ) (Fair σ′)`, the existing trace
  refinement, for any choice of realization.
- It is reflexive and transitive.
- It is preserved by composition: σ ⊑ σ′ implies σ ; τ ⊑ σ′ ; τ, by the composition lemma.
- So protocols form a category up to refinement, with the identity of §4, and with no side
  condition.
- What I ⊑ S says depends on I:
  - if I is live (§7), every finite run of I extends to a fair trace, which is then a trace of
    S. The refinement speaks about every situation I reaches;
  - if I is not live, I ⊑ S may hold only because I's bad runs were discarded.

  S need not be live.
- Proof technique. The existing simulation is sound for `refines`, so it applies to `Fair σ` and
  `Fair σ′`, but the simulating side must then choose deadlines. A rule stated directly on the
  classed protocols is still to be designed (§15).

## 7. Live protocols

Discarding is harmless in a specification and dishonest in an implementation. The property that
separates them:

σ is **live** when
- **(a)** every reachable state accepts every move a neighbour can initiate: for each a⁺ a step
  labelled a⁺ or a relay (a⁺, b⁺), and for each b⁻ a step labelled b⁻ or a relay (a⁻, b⁻). Taking a
  move only in a join does not count;
- **(b)** from every reachable state, σ can choose its own moves so that the run is fair,
  whatever its neighbours do.

Condition (a) says σ assumes nothing about its neighbours. Condition (b) says σ can keep its own
promises. In (b), σ follows a rule that picks one of its own steps at each of its turns, or
waits when it is at rest, and every run that follows the rule and gives σ infinitely many turns
is fair. The exact form is open (§15).

Condition (a) belongs to the layer of protocols: it needs polarities and no classes. Condition
(b) belongs to fair protocols, and it holds trivially when there are no classes. So at the
layer of protocols being live is (a) alone (§0).

Neutral events of A and of B are never required in (a): on one interface a neutral event needs
both sides to agree (§1). So being live is a property of σ as an arrow, with a neighbour on each
side, and not of σ as a protocol on A^⊥ ⊗ B. The identity is live. The same transition system
read as 1 ⊸ A^⊥ ⊗ A faces a single neighbour with neutral events only, and is not live (§10).

To prove (§14):
- A protocol written by hand that never refuses is live. Its rule is to serve the class that
  has waited longest. This uses that every class it owes is on one of its own steps.
- The identity and the copycats are live.
- If σ and τ are live, so is σ ; τ. Each side's own moves towards the other are accepted by (a),
  so both rules can be followed together, and by the composition lemma the run is fair.
- A live protocol is free of magic: every finite run extends to a fair one.

Why (b) is a game. The simpler "every finite run extends to a fair one" is not preserved by
composition: the extension may rely on inputs that the neighbour never sends. Conditions (a) and
(b) together are close to what Dill and Abadi–Lamport call receptiveness.

What does not need liveness:
- the category, the preservation of refinement by composition, and the definition of
  refinement;
- specifications;
- building blocks. A sequential object T is not live, and T ; cc is (§11). So being live is
  sufficient for a composite to be free of magic, not necessary;
- a live protocol composed with one that is not live can still be magic.

## 8. Why fairness is a predicate and not a property of plain traces

Two facts force this shape.

- **Plain labels cannot tell fair from unfair.** Let P′ loop on `a` with no exit. P and P′ have
  the same visible events, and `a a a …` is unfair in P and fair in P′. So enabledness per class
  has to be recorded somewhere. Here it is `en`.
- **A fair object with plain traces must refuse inputs.** The fair copycat accepts a call from
  above in every state. The run in which it accepts calls forever and forwards nothing is a
  plain run, and it is unfair. Any coalgebra whose plain traces are exactly the fair ones must
  therefore refuse a call at some point, so it is not live. The objects that are composed carry
  classes and a predicate, and the plain fair objects are derived and used last.

A third fact explains why the scheduler needs memory: P's fair traces `aⁿ✓` do not contain
their limit `a a a …`, and a coalgebra whose plain traces form such a set needs unbounded state.

## 9. The scheduler and `Fair`

The scheduler depends only on the class set. It is the fair identity, in the form it can take:
it acts on the entries of §5, not on A and B.

```
Sched K
  states   d : K → ℕ                    a deadline per class
  steps    d —(E, c, E′)→ d′            when every k in E and E′ and not in c has d′ k < d k

Fair σ     σ run in step with Sched K_σ
  states   (s, d), starting from (s₀, d) for every d
  steps    (s, d) —x→ (s′, d′)          when s —(c, x)→ s′ and d —(en s, c, en s′)→ d′
  ✓        at (s, d) when σ offers ✓ at s
  classes  none: the class is dropped from every step
```

A class that keeps waiting across a step must see its deadline drop. Any other deadline may be
reset to anything.

**Example.** In `Fair P`, an `a` step from (p, n) needs a smaller deadline, so at most n of them
happen before the exit. The traces of `Fair P` are `aⁿ✓` for every n, and `a a a …` is not among
them.

**Realization theorem (to prove).** `traces (louden (Fair σ))` equals the fair traces of σ.
- An unfair run would make one deadline drop forever, which ℕ forbids.
- For a fair run, set each deadline to the number of steps until that class is next served or
  disabled.
- Deadline choice is infinite silent branching. `louden` takes its least fixpoint by transfinite
  iteration, so it handles this.
- The theorem holds for any protocol, live or not. A class whose move is refused keeps waiting,
  its deadline runs out, and the run stops without ✓, so it has no trace.

**ℕ is not part of any definition.**
- A realization of σ is any coalgebra σ̂ with a map π to σ's states, whose steps project to
  steps of σ, and whose runs are exactly σ's fair runs. All realizations have the same traces.
- `Fair σ` is one realization. Ordinal deadlines, or a round-robin pointer when K is finite,
  would be others.
- Soundness of a realization can be stated without sequences or numbers: for every class k and
  state ŝ, `inev k ŝ` holds, the least predicate such that k is not enabled at π ŝ, or every
  step from ŝ serves k or leads to a state satisfying `inev k`.

**`Fair σ` is not live** (§8): `Fair cc` with a zero deadline on forwarding refuses the next
call. This is harmless because nothing is composed after `Fair`.

**Realize last.** `Fair σ ; Fair τ` with plain composition is wrong: σ's deadlines only tick on
σ's steps, so τ can run forever while σ's owed move waits. Compose the classed protocols first,
then apply `Fair` once.

**Fair composition and the fair identity.**
- Fair composition is `σ ;_f τ := Fair (σ ; τ)`. The scheduler ranges over K_σ + K_τ, so it is
  shared by both sides. A base protocol with several tasks is handled by the same `Fair`.
- `id ;_f σ ;_f id = Fair σ`, because the identity has no classes and is neutral. This holds
  almost by definition; the content is in the realization theorem.
- The fair interior of σ is `Fair σ`.
- A second-level operator that composes two realized protocols fairly, using ✓ as "at rest",
  may be possible. It has not been worked out and the design does not need it.

## 10. Identity, copycats and the envelope

Three different things have been called "identity".

| | What it is | Role |
|---|---|---|
| identity | one state, relays only, no classes | neutral: σ ; id = σ |
| copycat | a buffer per agent | idempotent, not neutral; the identity of the Karoubi envelope |
| scheduler (§9) | deadlines over σ's classes | restricts σ to its fair runs; acts on entries, not on A and B |

For a signature B whose events are calls i:op(a) and returns i:v tagged with an agent i:

```
cc : B ⊸ B     state: for each agent i, a queue down_i of calls and a queue up_i of returns

  from above   i:op(a)   always accepted, appended to down_i        neighbour's move
  to below     i:op(a)   when it is the head of down_i; removed     own move
  from below   i:v       always accepted, appended to up_i          neighbour's move
  to above     i:v       when it is the head of up_i; removed       own move
```

- It has no relays. Receiving and forwarding are separate steps, which is what makes it a
  buffer and not the identity.
- Order is kept per agent and direction, not across agents.
- It never refuses anything.

The copycats differ only in the classes on the forwarding moves, that is, in what they owe.

| Copycat | Classes on forwarding | Guarantee in a fair run |
|---|---|---|
| fair | one per agent and direction | every queued message is eventually forwarded |
| shared-class | a single class | forwarding continues while something is queued, but one agent's message may wait forever |
| stalling | none | nothing: any message may stay queued forever |

`cc` without qualification is the fair copycat. It plays the role of the paper's ⟦I_E⟧. The
shared-class copycat was called "weakly fair" in earlier versions of this plan.

The stalling copycat has no classes, so it is a protocol in the sense of §0. The other two are
fair protocols.

### The envelope

- Each copycat should be idempotent up to fair-trace equivalence. A protocol with
  cc ; σ ; cc = σ is asynchronous, and these are the morphisms of the Karoubi envelope. The
  envelope exists with no side condition, since the category does (§6).
- Being in the envelope means "insensitive to buffering", not "accepts everything". Let σ₀ have
  one state, no moves, and be at rest. In cc ; σ₀ ; cc, the outer copycat accepts a call, its
  forwarding is then owed and refused forever, and every run with a call is discarded. So
  cc ; σ₀ ; cc has the single trace ✓, like σ₀. σ₀ is a morphism of the envelope, and it is not
  live.
- What the envelope does give: in cc ; σ ; cc the copycats supply condition (a) of §7. What
  remains to check about the core σ is (b): its refusals must be temporary, ended by σ's own
  owed moves. A sequential object passes (§11), and σ₀ fails.
- The category of interest is the live morphisms of the envelope, with cc as identity.
- There is one envelope for each copycat. That of the stalling copycat is at the layer of
  protocols, and that of the fair copycat at the layer of fair protocols (§0).
- In cc ; σ ; cc every visible step is one-sided (see Negation below), so a morphism of the
  envelope has no pairs in its traces: it is a protocol over the events of A and of B alone.
  Expected, and not checked (§15): for these morphisms the side-by-side operation is
  interleaving, and cc read on one signature is the unit, in place of the relays of η_A. Such
  a unit takes each event in a step of its own, so unlike η_A it accepts the moves of a single
  neighbour.
- With the stalling copycat nothing is discarded, since its forwarding is never owed. But
  nothing is guaranteed to be delivered either.
- cc ; σ ; cc is not a restriction of σ: it adds delays and reorderings between agents, and the
  fairness of forwarding only. Restriction to fair traces is `Fair`, and cannot be an envelope
  on A and B (§8).

### Environments

Fairness of the environment comes from outside the protocol: compose with an environment
protocol that guarantees it. For example V ; C_fair, where V only accepts 1 and 2, and the
client C_fair initiates them with one class each and always offers both.

### Negation

- The dual of a signature exchanges A⁻ and A⁺ and keeps the events: A^⊥ = (A⁺, A⁻, A^·) (§1).
- **As a functor.** σ : A ⊸ B initiates A⁻ and B⁺, and so does a protocol B^⊥ ⊸ A^⊥. So the
  same transition system can be read either way, and reading it the other way keeps it live.
  This needs no forks or joins.
- **As a morphism.** `n_A : A ⊸ A^⊥` has one state, a step (x, x) for each event x of A, and no
  classes. The step is a fork for an A⁻ event and a join for an A⁺ event. A fork against a join
  is a relay, so `n_A ; n_{A^⊥}` is the identity, and A and A^⊥ are isomorphic.
- So among all protocols the types do not enforce direction: any σ : A ⊸ B can be turned around
  into a protocol B ⊸ A.
- `n_A` is not live, because it takes each a⁺ only in a join. Turning a live protocol around
  with it does not keep it live. So the difference between initiating and receiving is kept by
  liveness.
- Composing with `n_A` turns "one side initiates" into "both must agree", which is a rendezvous.
  It is a building block like the T of §11: its composites are shown live case by case.
- In cc ; σ ; cc every visible step is one-sided, whatever σ is. So forks and joins matter for
  building blocks, not for the morphisms of the envelope.
- Related work. Models in which every interface is its own dual: Span(Graph) (Katis, Sabadini,
  Walters), interaction categories (Abramsky, Gay, Nagarajan), and Selinger's autonomous
  categories with A ≅ A*. The parts A⁻ and A⁺ and the convention for ⊸ are those of the Int
  construction (Joyal, Street, Verity). The unit and counit below are not live, so the live
  protocols do not inherit the structure as it stands. Whether the live morphisms of the
  envelope form an Int construction over input-enabled processes has not been checked (§15).
- The closest of these is ASProc, the asynchronous interaction category of Abramsky, Gay and
  Nagarajan. Its types have the same events for A ⊗ B, a trivial dual, and relays as
  identities, and they do not tell input from output. It differs in two ways. Its composition
  and its tensor also put two unrelated moves in one step (§16), and its processes are compared
  by observation equivalence. On top of it the same authors add valid maximal traces, and then
  types for deadlock-freedom defined by orthogonality, in which input and output reappear and
  ⊗ and ⅋ differ. This is the model for the three layers of §0, and a candidate for the open
  form of being live (§15).

### Side by side: ⊗, ⅋ and the \*-autonomous structure

Since σ : A ⊸ B is a protocol on A^⊥ ⊗ B, the protocols are meant to form a \*-autonomous
category. None of this is proved (§14). The structure was worked out by hand for this plan and
is not taken from the literature.

- **Two operations on protocols.** For σ : A ⊸ B and τ : A′ ⊸ B′, both σ ⊗ τ and σ ⅋ τ are
  protocols A ⊗ A′ ⊸ B ⊗ B′, with states (s, t), classes K_σ + K_τ,
  `en (s, t) = en s + en t`, and ✓ when both sides offer it. Both have the steps of σ and the
  steps of τ. They differ in when a step of σ and a step of τ are joined, that is, taken as one
  step with the two labels paired and the classes of both:

| Operation | A step of σ and a step of τ are joined when |
|---|---|
| σ ⊗ τ | both steps touch their targets, B and B′ |
| σ ⅋ τ | both steps touch their sources, A and A′ |

- A step touches its target when its label has a B part, and its source when its label has an
  A part. A relay touches both, and a silent step touches neither.
- **Example.** Let σ have the steps `a`, `b` and `(a, b)`, and τ the steps `a′`, `b′` and
  `(a′, b′)`. The pairs of steps that are joined:

| σ's step | with `a′` | with `b′` | with `(a′, b′)` |
|---|---|---|---|
| `a` | ⅋ only | neither | ⅋ only |
| `b` | neither | ⊗ only | ⊗ only |
| `(a, b)` | ⅋ only | ⊗ only | both |

- **One operation on signatures.** A ⊗ B and A ⅋ B are the same signature (§1), and the unit 1
  is the unit of both. So the types do not tell ⊗ from ⅋. The difference is in how two
  protocols are combined.
- **Why these rules.** σ ⊗ τ can hand a pair to what is composed after it. If ρ produces c and
  a protocol on C ⊗ A takes the pair (c, a) in one step, then ρ ⊗ id_A must offer (c, a), so
  ρ's step is joined with the relay of a. In the same way σ ⅋ τ can take a pair from what is
  composed before it. Two steps on opposite sides hand nothing over. Joining them would be two
  unrelated moves in one step, which composition never produces (§4).
- **Negation exchanges them.** Reading a protocol the other way turns its source into its
  target, so (σ ⊗ τ)^⊥ = σ^⊥ ⅋ τ^⊥.
- **Interleaving.** A third operation has the steps of σ and the steps of τ and joins
  nothing. It goes with the signature that has the events of A and of B and no pairs,
  (A⁻ + B⁻, A⁺ + B⁺). It preserves composition, and the interleaving of id_A and id_B is the
  identity on that signature, so it should give a second symmetric monoidal structure. That
  one is not closed, because a relay is not an event of a signature without pairs. On A ⊗ B,
  which has pairs, interleaving preserves composition and not identities.
- **Structural isomorphisms.** A bijection f between the events of two signatures gives a
  protocol with one state, a step (x, f x) for each event x, and no classes. Composing with it
  relabels along f. The associativity, symmetry and unit laws of ⊗ on signatures are such
  bijections.
- **Unit and counit.** η_A : 1 ⊸ A^⊥ ⊗ A and ε_A : A ⊗ A^⊥ ⊸ 1 have one state, a step (x, x)
  for each event x of A, and no classes.
- **One transition system.** The identity, η_A, ε_A and `n_A` have the same state and the same
  steps, read on different signatures:

| Read as | It is | Polarity of its steps, for A written by hand |
|---|---|---|
| A ⊸ A | the identity | neutral (relays) |
| 1 ⊸ A^⊥ ⊗ A | the unit η_A | neutral |
| A ⊗ A^⊥ ⊸ 1 | the counit ε_A | neutral |
| A ⊸ A^⊥ | the negation `n_A` | + (forks) and − (joins) |

- The first three are protocols on the same signature, A^⊥ ⊗ A. `n_A` is a protocol on
  A^⊥ ⊗ A^⊥, which has the same events with other polarities.
- **To show.** Up to isomorphism of states and renaming of classes, as for the laws of §4, and
  up to the structural isomorphisms:
  - ⊗ preserves identities and composition: id_A ⊗ id_B = id_{A ⊗ B}, and
    (σ ; σ′) ⊗ (τ ; τ′) = (σ ⊗ τ) ; (σ′ ⊗ τ′). The same follows for ⅋ by negation;
  - with the structural isomorphisms, ⊗ is a symmetric monoidal structure;
  - negation is a functor: it reverses composition and is its own inverse;
  - a protocol C ⊗ A ⊸ B and a protocol C ⊸ A^⊥ ⊗ B are the same thing, a protocol on one
    signature up to associativity. Write `curry σ` for σ : C ⊗ A ⊸ B read the second way. This
    reading is compatible with composition: for ρ : C′ ⊸ C, τ : B ⊸ B′ and α : A′ ⊸ A,
    - `curry ((ρ ⊗ id_A) ; σ) = ρ ; curry σ`,
    - `curry (σ ; τ) = curry σ ; (id_{A^⊥} ⅋ τ)`,
    - `curry ((id_C ⊗ α) ; σ) = curry σ ; (α^⊥ ⅋ id_B)`;
  - refinement is preserved by ⊗ and ⅋, from their fair runs (§5).
- **What follows.**
  - With 1 as the dualizing object, these laws make the protocols a \*-autonomous category.
  - The snake identities hold with ⊗ on one side and ⅋ on the other:
    (id_A ⊗ η_A) ; (ε_A ⅋ id_A) = id_A and (η_A ⊗ id_{A^⊥}) ; (id_{A^⊥} ⅋ ε_A) = id_{A^⊥}. With
    ⊗ on both sides, or ⅋ on both, the composite has no steps. So the structure is not compact
    closed.
- **Checked by hand:** that ⊗ preserves identities and composition, the three statements about
  `curry`, the two snake identities, and that interleaving preserves composition and, without
  pairs, identities. Not checked: the coherence laws.
- **Polarities and classes play no role in these laws.** The laws hold for the event sets
  alone, which is why A and A^⊥ are isomorphic. So this subsection is about processes (§0).
  Fair protocols have the same operations with the classes carried along, and the same laws up
  to renaming of classes. Polarities matter for the classes of protocols written by hand and
  for liveness.
- **Liveness.** η_A and ε_A are not live: each faces a single neighbour and has neutral events
  only (§7). For ⊗ and ⅋ it is open (§15): σ ⊗ τ accepts a pair from above when each side
  accepts its half, and a pair from below only when both sides relay it, and for σ ⅋ τ it is
  the reverse. Whether the live morphisms of the envelope have such a structure, with the
  copycat read on one signature as unit, is open too. The copycat takes each event in a step of
  its own, so a single neighbour is enough for it.

## 11. Atomic specifications

A sequential type T gives, for each state and operation, the possible results and next states.
It is used directly as a protocol:

```
T : 1 ⊸ B
  idle(q) —i:op(a)→ busy(q′, i, v)     for each result T allows; neighbour's move
  busy(q′, i, v) —i:v→ idle(q′)        own move, classed
  busy refuses every call
  idle offers ✓
```

`Atomic(T) = T ; cc`.

- **Atomicity.** A call cannot be forwarded while T is busy, so calls reach T one at a time. The
  copycat accepts overlapping calls from above; they wait in its queues.
- **Progress.** Forwarding agent i's call counts as enabled while T is busy, so it is owed. T's
  return is owed too, so idle moments keep coming. A fair run forwards the call at one of them,
  and a run that never does is discarded. Weak fairness is enough, because the copycat is judged
  by its own enabledness.
- **Liveness.** T is not live, since it refuses calls. T ; cc is live: the copycat accepts
  everything, and the rule is "return, then forward the call that has waited longest".
- The choice of copycat sets the progress guarantee.
- At the layer of protocols (§0), take T with its class forgotten and the stalling copycat.
  T ; cc may then stop anywhere, also with a call pending. For an implementation with its
  classes forgotten, refinement into it is inclusion of traces and promises no progress. This
  should be linearizability as a safety property (to check).
- An implementation I is linearizable when I ⊑ T ; cc, for a live I.
- Layered proofs put an atomic specification on the left, as in M ; (T ; cc) ⊑ T′ ; cc. The left
  side is live when M is.

**Calls T cannot serve yet**, such as `deq` on an empty queue. Three behaviours are possible:
- **Refuse.** The runs in which the call waits forever are discarded, so the specification
  forbids blocking, and T ; cc is no longer live.
- **Park.** Accept the call and never answer, even if the operation becomes possible later.
- **Hold.** Accept the call and keep it, with its return enabled only once the operation is
  possible, as an owed move.

Hold is the proposal (§15).

## 12. Embeddings

- IOA:
  - α″ : (∂α/β)^⊥ ⊸ α°/β and β″ : α°/β ⊸ ∂β/α, where A^⊥ exchanges A⁻ and A⁺;
  - an output the partner consumes is a one-sided own move on the shared interface, which
    composition hides. This embeds IOA composition followed by hiding of the shared actions;
  - IOA composition itself keeps a shared output visible. That is a fork of the sender: one
    step seen by the partner and by the outside. The details are still to be worked out (§15);
  - inputs are Env moves, and internal actions are ɛ[k];
  - IOA's partition gives the class of each step, for outputs and internal actions; a task
    may mix outputs on both sides and internal actions;
  - input-enabled automata never refuse, so their embeddings are live.

  To prove: the fair traces, with ✓ and ↺ forgotten, equal IOA's fair behaviours.
- The live linearizability paper:
  - each layer's classes are its agents, with each own move classified by the agent performing
    it; fairness per component plays the role of the paper's well-scheduling;
  - the paper's ÷_α is not tracked in comobj. In the paper
    (`async-ccal/POPL2027/Linearizability-Progress-alt/new-core.tex`), ÷ completes a call that
    never returns in a well-scheduled trace, its position does not matter for refinement, and
    composition is Funcdiv(Forgetdiv Σ ; Forgetdiv Τ): compose without ÷, then add ÷ to every
    call left pending. Fair traces already show which calls are never answered, so the embedding
    maps them to the paper's traces with Funcdiv. It should commute with composition, since the
    paper's composition is itself composition without ÷ followed by Funcdiv;
  - the paper's scheduler counters correspond to the deadlines of `Fair`;
  - ⟦I_E⟧ becomes the fair copycat, so the paper's category sits in the Karoubi envelope.

  This covers the fair-scheduling fragment.

## 13. Shapes at a glance

| Stage | Coalgebra |
|---|---|
| fair protocol | S → Pd(G_{P(K)×(L+1)} S), with `en` on states |
| composite | the same shape over S × T, with classes K_σ + K_τ |
| σ ⊗ τ and σ ⅋ τ | the same shape over S × T, with classes K_σ + K_τ and the labels of both |
| process or protocol: classes forgotten | S → Pd(F_L S) |
| `Fair` | S × D → Pd(F_L(S × D)), with D the deadlines and no classes |
| saturated (`louden`) | S × D → Pd(G_L(S × D)) |
| traces | a set of Tr_L |

- G_E S = (⇑E ⊗ ⇑S) ⊕ Σ: a system in which every step is an event of E.
- F_L = G_{L+1}: a system with visible labels L and one silent step.
- Σ = {↺, ✓}
- The events of a protocol are P(K) × (L + 1): a set of classes, and a visible label or
  silence. Classes appear there and nowhere else: F and G do not mention them.

## 14. Proof obligations

1. Composition lemma: the fair runs of σ ; τ are the pairs of fair runs that agree on B (§5),
   for arbitrary protocols. Refinement preserved by composition follows.
2. Realization theorem: `traces (louden (Fair σ))` equals the fair traces of σ (§9).
3. Laws: composition preserves the rule of §3; the identity is neutral and composition is
   associative, up to renaming classes; `n_A ; n_{A^⊥}` is the identity (§10); the protocols
   without forks and joins are closed under composition (§1).
4. \*-autonomous structure (§10): σ ⊗ τ and σ ⅋ τ are protocols; their fair runs are the pairs
   of fair runs, so refinement is preserved by both; ⊗ preserves identities and composition;
   the structural isomorphisms make ⊗ symmetric monoidal; negation is a functor that exchanges
   ⊗ and ⅋; reading a protocol C ⊗ A ⊸ B as C ⊸ A^⊥ ⊗ B is compatible with composition.
5. Live protocols (§7): a protocol written by hand that never refuses is live; the identity
   and the copycats are live; live protocols are closed under composition; η_A and ε_A are not
   live.
6. A live protocol is free of magic: every finite run extends to a fair one.
7. Each copycat is idempotent.
8. Atomic specifications: T ; cc is live and has the atomic traces, with the progress the
   copycat gives.
9. IOA agreement; the embedding of the paper, through Funcdiv, commutes with composition.
10. From the drafts: ω1-continuity of saturation, and the Hasuo–Jacobs–Sokolova side conditions
    under ω1.

By layer (§0): 3 and 4 are about processes. The accepting half of 5, and 7 and 8 for the
stalling copycat, are about protocols. 1, 2, 6 and the rest of 5, 7 and 8 are about fair
protocols. To add for processes: trace refinement is preserved by composition, proved by
merging traces and without fairness; and a fair protocol with no classes has the traces of
the protocol under it.

Optional: a protocol that refuses a move has the same fair traces in every context as one that
accepts it and can never be at rest afterwards (§3).

## 15. Open decisions

- The exact form of condition (b) of §7. Candidates: a strategy for σ's own moves; or a
  restriction of σ's own moves together with a progress measure that inputs cannot increase.
  Either is harder to state in Rocq than "accepts everything".
  A third candidate, after ASProc (§10), is not a game. Being live is defined against sets of
  environments, by orthogonality:
  - Orthogonal: a provider ρ : 1 ⊸ A and a client κ : A ⊸ 1 are orthogonal when ρ ; κ is free
    of magic, that is, every finite run of the closed system extends to a run that is fair for
    both.
  - Sets: an interface A comes with a set P_A of providers. C_A is the set of the clients
    orthogonal to all of P_A, and P_A must be the set of the providers orthogonal to all of
    C_A.
  - Live: σ : A ⊸ B is live from P_A to P_B when ρ ; σ is in P_B for every ρ in P_A. This is
    the same as: σ ; κ is in C_A for every κ in C_B.
  - Composition: the identity is live because ρ ; id is ρ, and σ ; τ is live when σ and τ are.
    Both need only the laws of composition, up to isomorphism of systems (checked by hand).
  - Cost: being live is no longer a property of σ alone. It is relative to the sets on A and
    on B, so an object becomes a signature with such a set.
  - Cost: one fixed choice for every signature does not work. Take the environments that
    satisfy (a) and are free of magic. A client that calls and then owes receiving the
    response is one, and so is a provider that accepts the call, never responds and owes
    nothing. Their composite is stuck with a class owed, so the identity would not be live.
  - Cost: below fair protocols it says nothing. A protocol may stop after any finite run, so
    every provider is orthogonal to every client. Condition (a) stays a condition of its own.
    At the fair layer (a) follows only against environments that owe their moves.
  - Not worked out: which sets to take, and whether the result agrees with (b) as stated in
    §7. In Rocq the sets range over protocols with any state space, which may raise universe
    problems.
- Whether protocols written by hand are restricted: a class only on moves the protocol
  initiates, and at most one class on a step, as in IOA. Composites satisfy neither, so these
  would be conditions on base protocols only.
- Whether the live morphisms of the envelope have a structure of this kind, with the copycat
  read on one signature as unit, and whether they form an Int construction over input-enabled
  processes (§10). The unit and counit made of relays are not live.
  Expected: interleaving as the side-by-side operation, over signatures without pairs (§10).
- Whether live protocols are closed under ⊗ or ⅋ (§10). σ ⊗ τ accepts a pair from above when
  each side accepts its half, and a pair from below only when both sides relay it; for σ ⅋ τ
  it is the reverse. One way out, not worked out: let ⊗ and ⅋ differ on signatures too, by the
  pairs they allow.
- Whether a signature written by hand may have neutral events. One would be a handshake that
  neither side starts. Nothing needs it so far (§1).
- How an explicit ↺ transition of one component composes.
- Infinitely many classes enabled at once. "Serve the class that has waited longest" (§7) needs
  the classes to be countable.
- The behaviour of T on a call it cannot serve yet (§11). Hold is the proposal.
- A simulation rule for ⊑ on classed protocols, in which deadlines are not chosen by hand
  (candidate: a simulation with a map between classes).
- The IOA embedding of a shared output that stays visible after composition, as a fork (§12).

## 16. Alternatives considered

Set aside, with the reason:

- **Requiring every protocol to accept everything, with dead states in atomic cores.** The
  version of 2026-12-10. It has the same power as the present one, since refusing a move and
  accepting it into a dead state give the same fair traces. It needed a well-formedness
  condition on every protocol, dead states, a reserved class and a construction ⟨T⟩, and the
  property that matters still had to be stated for ⟨T⟩ ; cc. Vacuous refinements were excluded
  by the model; now they are excluded by the hypothesis that the implementation is live.
- **Getting acceptance from the Karoubi envelope alone.** Being fixed by the copycat does not
  make a protocol live (§10): the copycat's owed forwarding into a core that refuses forever is
  discarded.
- **A copycat that forwards only when the receiver accepts.** It would turn a refusal into
  "accepted and left pending". It needs enabledness judged jointly, which is not this category's
  composition, and it needs strong fairness, or a receiver that is ready only now and then
  starves a sender.
- **Keeping a blocked run instead of discarding it** (fairness judged in the composite, joint
  enabledness). With plain traces, refinement is then no longer preserved by composition.
  Example: σ owes b, then owes x; τ₁ accepts b and τ₂ refuses it, so τ₂ ⊑ τ₁; but σ ; τ₂ has the
  trace ✓, which is not a trace of σ ; τ₁. Keeping such runs needs traces that record what is
  accepted.
- **Deriving `en` from the steps, as IOA does** ("enabled" as "has a step"). In a composite this
  is joint enabledness, the previous item. It is correct exactly when no owed move is ever
  refused, which is IOA's input-enabledness. A model built on it cannot discard anything, since
  every finite run of an IOA extends to a fair one, and T ; cc has to discard the runs in which
  the copycat forwards to a busy T (§11).
- **A dead state in place of `en`** (considered 2026-12-14). A refused owed move becomes a step
  of the composite into a state with no steps and no ✓, so that "enabled" is again "has a step".
  It gives the same fair traces, and makes "refusing is accepting and dying" true by definition.
  Set aside because its costs fall on composition: two more rules (a refused output goes to the
  dead state, and a component that dies kills the composite), and a dead state to thread through
  every product of state spaces. With `en`, a dead state is definable, as a state that owes a
  class and has no steps, and it kills every composite through fairness alone.
- **A class map on labels in place of the class on each step** (IOA's partition of actions).
  With relays it is not preserved by composition: one visible label of a composite can come
  from either component, with different classes (§4). A map into sets of classes does not help:
  it says which classes a label can serve, and fairness needs the one this step did serve. It
  would work for protocols with one-sided labels only, at the price of the identity of §4, which
  is made of relays. The class map remains the way protocols are written by hand (§3).
- **Silent kinds in the transition systems underneath** (2026-11-27 to 2026-12-13). The class of
  a silent step was a tag in the label type of every system, so `louden`, refinement and the
  simulation all carried a kind type, while the class of a visible step had to go in its event.
  Replaced by classes in the protocol's events only (§13).
- **Fairness judged on runs (fobs) with a fair simulation.** The main line until 2026-11-30.
  Paths as data put a choice principle on the main line, and magic composites were not
  addressed.
- **A non-blocking condition on composites.** It keeps composites from getting stuck but
  over-claims liveness: a lock that refuses `acq` while the holder never releases has that run
  excluded.
- **Nested fixpoints in the trace map** (Urabe–Shimizu–Hasuo style). Fair traces as a greatest
  fixpoint over a least one, indexed by the obligations still open. It needs no counters, but
  requires finitely many enabled classes per state, or a countable K with a round-robin
  schedule.
- **Budgets as the foundation** (Fair_p as the definition of fairness). It fixes ℕ as the shape
  of fairness. Budgets are now the deadlines of one realization (§9).
- **Fair unfoldings as the definition** (fair traces as the union of plain traces over all
  coalgebras over σ satisfying `inev`). Coalgebraic and free of numbers; kept as the statement
  of soundness for realizations (§9).
- **Marked labels with a fairness identity as the foundation.** Enabledness becomes part of the
  events, the identity is composed in step, not on A and B, and marks must be kept until all
  composition is done. The scheduler of §9 is that identity, applied once at the end.
- **A plain model with fair composition operators as the foundation.** Fair objects with plain
  traces must refuse inputs (§8); the shape of the operator's memory would be the definition;
  the laws hold only for protocols whose own work cannot be postponed forever.
- **A plain model with explicit idle steps, fairness left to the user.** It works only with
  step-by-step composition, and the refinement that is preserved by composition counts steps.
- **Skip events or a scheduling port.** Not wanted.
- **Pairs of specifications ⟨ν, ω⟩, or sets of traces as the model.** The model is coalgebras.
- **`Atomic(T)` as a primitive construction.** It must be T composed with the copycat (§11).
- **One task per base protocol.** IOA automata have several tasks over shared state.
- **A global class set, or classes in the signatures.** Classes belong to the protocol (§2).
- **Labels without forks and joins** (the drafts' [A & B]; the model from 2026-12-11 to
  2026-12-15). Every pair is a relay, a step has one initiator and at most one class, and the
  label says who initiates. Set aside because forks and joins give negation as a morphism, a
  join has a defined meaning as a refusal, and composition on the full product needs no argument
  about signs. It remains as a sub-class closed under composition (§1).
- **Signatures with two parts and no tensor** (until 2026-12-17). The protocols form a
  category, but no signature has the labels of A ⊸ B as its events, so an arrow is not a
  protocol on one interface.
- **A tensor without pairs**, (A⁻ + B⁻, A⁺ + B⁺). It needs no neutral events, and putting two
  protocols side by side would be interleaving. A relay is not an event of A^⊥ ⊗ B, so an
  arrow is still not a protocol on one interface. It may suit the envelope, where every
  visible step is one-sided; this has not been checked.
- **Putting two protocols side by side by interleaving alone.** With pairs in A ⊗ B, the
  identity on A ⊗ B relays pairs, and id_A next to id_B would not.
- **The compact closed version** (in this plan for part of 2026-12-17). A single operation
  σ ⊗ τ that joins any step of σ with any step of τ. It preserves composition only if
  composition too lets both sides move in one step without synchronizing. These are the
  tensor and the composition of ASProc (§10), and two unrelated moves can then always fall in
  one step. Set aside because composition is then no longer IOA's. A composite of open
  protocols has such pairs in its traces. `cc ; cc` has a step in which one copycat moves
  below and the other above, so
  the copycat of §10 is not idempotent, and `cc ; σ ; cc` is not one-sided. The protocols
  without forks and joins are not closed under composition. Its advantage is that it is a
  known structure, with one tensor and the snake identities.
- **✓ placed by the author in processes and protocols**, with traces as they are. A state
  without ✓ would say that the process has to go on. Trace refinement is then not preserved by
  composition. Let σ₁ do b and then be stuck without ✓, so that it has no traces and refines
  σ₂, which only offers ✓. Against a τ that takes b and then loops on c, σ₁ ; τ has the trace
  c c c …, which σ₂ ; τ lacks. Making the promise hold is fairness, with one class for each
  component, so it belongs to the fair layer.
- **✓ placed by the author, with unfinished runs observed too**, as in CSP. A process is
  described by its complete traces and by every finite sequence it can perform. Refinement is
  then preserved by composition without fairness, and a specification can say in which states
  the whole system may stop. Set aside because nothing so far needs correct stopping without
  fairness, a fair protocol with no classes would no longer have the traces of the protocol
  under it, and the composition lemma would be proved twice. It does not exclude getting
  stuck, and it does not give progress.
- **Per-class divergence markers** (worked out 2026-11-25 to 2026-11-30). The goal was to
  observe divergence of one class or agent while the rest of the system continues. Making it
  compositional needed agents named by the signatures and shared across interfaces, hiding as
  binding, only injective renamings, markers as a set at the end of each trace, and visible
  composite steps carrying the agents of their hidden parts. Dropped because the paper's ÷ only
  marks calls left pending, which fair traces already show. What is lost: telling apart, for one
  agent while others continue, spinning forever from being stuck.

Kept for later:

- **⊛**, for lock-freedom and wait-freedom. Two versions were discussed: giving up whenever a
  class waits (preserved by composition, but refinement becomes stricter), and giving up only
  when blocked for good (needs ⊛ to be a synchronized event recording the refusal; not worked
  out). It is not needed for fairness.

## 17. Rocq roadmap

The implementation plan is in [fairness-roadmap.md](fairness-roadmap.md). In short:

1. Existing files, in dependency order: SilLTS, VisLTS, Traces, Refinement and Simulation are
   done, with ✓ and without silent kinds. There is no examples file at the moment.
2. Processes: label composition, composition, the identity, the side-by-side operations and
   their laws, the \*-autonomous structure; then sequences and observations, and the
   composition lemma for processes.
3. Protocols: [Sig.v](Sig.v) with polarities.
4. Fair protocols, first for a single system: classed systems, the fairness predicate and
   refinement; the scheduler, `Fair` and the realization theorem.
5. Fair protocols, with composition: the record with classes and its operations, the
   composition lemma, live protocols, the copycats, atomic specifications with progress,
   examples and embeddings. Accepting, the stalling copycat and sequential objects are about
   protocols, and are done in the same steps as their fair versions.

The steps of the roadmap follow the layers, processes first, and the roadmap says for each step
which layer it belongs to.
