# Processes: Rocq roadmap

Status (2026-12-18): [Processes.v](Processes.v) compiles and is not yet in `_CoqProject`.
Steps 1 and 2 are done. Of step 3, forward simulation with its soundness and homomorphisms
are done; isomorphism and backward simulation are not started. The definitions of steps 4, 7
and 8 are in the file. Three statements are `Admitted`: the three laws of composition. No law
about negation, ⊗ or ⅋ is stated yet.

This file is the order of work for the layer of processes only. The larger roadmap is
[fairness-roadmap.md](fairness-roadmap.md), and the design is in
[fairness-plan.md](fairness-plan.md).

## Scope

- In: processes over an event type, with no polarity and no classes. Finite traces and
  refinement, simulations, composition and its laws, negation, ⊗ and ⅋, and the laws of the
  \*-autonomous structure.
- Out: polarity ([Sig.v](Sig.v)), fairness, infinite traces and divergence. There is no
  additive structure to implement (decision 8).

## How the code differs from the larger roadmap

The larger roadmap and the plan describe processes as they were planned on 2026-12-17. The
code went another way on four points, and those two files are not updated.

1. A process is a plain record: a type of states, a set of steps for each state, and a set of
   initial states. It is not a silent system of `silent/`. It has no ✓, no ↺ and no order on
   its states.
2. Refinement compares finite traces only. So step 13 of the larger roadmap (sequences and
   observations) is not needed for processes, and its open decision 15 (what ✓ means for a
   process) does not arise.
3. There is no separate file for label composition (step 10 there). A label of an arrow is a
   pair `⟨a | b⟩`, defined in [SilEvents.v](silent/SilEvents.v), and each operation is given
   by rules on such pairs.
4. `silent/` keeps the machinery for infinite traces. It is where fair behaviour will be
   compared, not processes.

| Larger roadmap | Here |
|---|---|
| step 10, label composition | the pair `⟨a | b⟩` and the rules of steps 4, 7 and 8 |
| step 11, processes with their operations | steps 1, 4, 6, 7 and 8 |
| step 12, the \*-autonomous structure | steps 8 to 11 |
| step 13, sequences and observations | not needed here |
| step 14, the composition lemma for processes | step 5 |

## Conventions

- A step is `-a-> s`, a transition is `α ⊢ s -a-> s'`, and a finite run with its visible
  trace is `α ⊢ s =t=> s'`. These match the notations of `silent/`, in `proc_scope`.
- `α ⊒ β` is `refines α β`, inclusion of the traces of α in those of β. `α ≡ β` is equality
  of the two trace sets.
- `⟨a | b⟩` builds a label of `A ⊸ B` from a `⇑A` and a `⇑B`, and `⟨ɛ | ɛ⟩` is ɛ. It is a
  function and not a constructor. Use `spair_p1`, `spair_p2`, `spair_eta` and `spair_inj`; it
  cannot be matched on, and `inversion` does not see through it.
- `¬A` is `A`, `A ⨂ B` and `A ⅋ B` are both `A && B`, `A ⊸ B` is `A && B`, and `1` and `⊥`
  are the empty event type. These notations are in SilEvents.v.
- Events are named `a`, `b`, `c`, `d`, whether plain or lifted. States are named after their
  process, `sσ`, `sτ`, with a prime for the successor.
- An operation on processes is an inductive `…_step` with one constructor for each rule, and
  then the record that uses it.
- Build under a time limit, for instance
  `perl -e 'alarm 590; exec @ARGV' make comobj/Processes.vo`.
- Names that are not in Processes.v yet are placeholders.

## Decisions

### Made

1. A process is the plain record of point 1 above.
2. The labels of an arrow are pairs `⟨a | b⟩` of lifted events. A step touches its target
   when the second part is visible, and its source when the first part is.
3. Refinement is inclusion of finite traces. This makes the layer exactly the safety layer.
   A diverging process is equal to a stopped one.
4. `fw_sim_` says that some relation closed under one round of the forward simulation relates
   the two states, and `fw_sim` asks for it from the initial states. No coinduction library
   is used.
5. Composition has three rules: both sides move and agree on a visible event of B, the left
   side moves without touching B, or the right side does. It never pairs two unrelated moves.
6. σ ⊗ τ and σ ⅋ τ have the steps of each side alone. σ ⊗ τ also joins a step of each when
   both touch their targets, and σ ⅋ τ when both touch their sources.
7. ⊗ and ⅋ have the same unit, the empty event type, which is also the dualizing object.
8. There are no products or coproducts, because a process can move on its source alone. What
   exists is choice between two processes of the same type (step 12).
9. The laws are proved as isomorphisms of processes, and `≡` is derived from them
   (2026-12-18; formerly open decision 2). An isomorphism is a pair of homomorphisms that are
   inverse to each other, and a homomorphism is a map of states that preserves the steps and
   the initial states. Where a law is written with `≡` in the steps below, the isomorphism is
   what is proved. The fair layer can then reuse the laws.

### Open

1. Whether `init` must be inhabited. A process with no initial state has no traces, so it
   refines everything and absorbs composition. Either leave it, or assume an initial state
   in the lemmas that need one.
2. Settled on 2026-12-18: isomorphism of processes (decision 9). The numbers of the other
   open decisions are kept.
3. Whether the laws stay lemmas, or the processes instantiate the interfaces of
   `interfaces/`. Those ask for equalities between morphisms, so a morphism would have to be
   a trace set and not a `Process`.
4. Whether negation and `curry` are defined by relabelling (step 6). `proc_neg` has rules of
   its own today.
5. Whether Processes.v is split into several files, and where.
6. Notations for negation, ⊗ and ⅋ on processes.
7. Whether both `a ⋅ s` and `-a-> s` are kept for the same step.

## Steps

### Step 1: definitions (done)

- `step`, `mk_step`, the coercion from a step to its singleton, `Process`, and the notations.

### Step 2: runs and traces (done)

- `run`, `traces_at`, `traces`, `refines`, `≡`, and that `refines` is a preorder.
- `run_app`: a run followed by a run is a run, with the traces concatenated.
- `step_run`: a step is a run with trace `obs a`.
- `run_app_inv`: a run whose trace is `t ++ t'` splits into a run for `t` and one for `t'`.
- `traces_pref_cl`: traces are closed under prefixes, with `prefix` and its preorder.

### Step 3: simulations and homomorphisms

- Forward simulation: `fw_simF`, `fw_sim_` and `fw_sim`, with `fw_sim_unfold`, `fw_simF_mon`
  and `fw_sim_fold` (done).
- `fw_soundness_` by induction on the run, and `fw_soundness` (done).
- Homomorphisms: `homomor α β`, and `homomor_refines`, which gives α ⊒ β from one (done).
- Isomorphism of processes (decision 9): two homomorphisms that are inverse to each other.
  It gives `≡`, by `homomor_refines` in both directions and `equiv_refines`. It is reflexive,
  symmetric and transitive.
- Backward simulation, and its soundness. A forward simulation alone is not complete for
  `⊒`: a process that does `a` and then offers `b` or `c` has the traces of one that chooses
  first.
- Completeness: if α ⊒ β, there is a forward simulation from α to α with its trace recorded
  in the state, and a backward simulation from that process to β.
- Done when: isomorphism is defined and gives `≡`. The backward part can come later; nothing
  below needs it.

### Step 4: composition and its laws

- `proc_id`, `comp_step`, `proc_comp`, `;;` and `id[A]` (done).
- An inversion lemma for `comp_step`: a step of σ ;; τ with a given label comes from one of
  the three rules. State it with the two parts of the label, so that no proof needs
  `spair_inj` by hand.
- The three laws as isomorphisms (decision 9). The maps of states are `(sσ, tt)` with `sσ`,
  `(tt, sσ)` with `sσ`, and `((s, t), u)` with `(s, (t, u))`.
- `proc_comp_id_left`, `proc_comp_id_right` and `proc_comp_assoc`, which are stated for `≡`
  and admitted today, then follow.
- Done when: the three laws are no longer admitted.

### Step 5: composition preserves refinement

- `;;` preserves homomorphisms: one from σ to σ′ and one from τ to τ′ give one from σ ;; τ
  to σ′ ;; τ′, rule by rule. So `;;` respects isomorphism.
- A relation `zip tσ tτ t` between a trace over `A && B`, one over `B && C` and one over
  `A && C`, with the three rules of `comp_step` read on events.
- The traces of σ ;; τ are the `t` with `zip tσ tτ t` for some trace `tσ` of σ and `tτ` of τ.
  Both directions are inductions.
- So `;;` is monotone for `⊒` in both arguments, and respects `≡`.
- Done when: the monotonicity is proved. Without it, processes up to `≡` are not a category.

### Step 6: relabelling and the structural isomorphisms

- `proc_relabel f σ` for a map `f : A -> ⇑B`: the steps of σ with each label sent through
  `ext f`. It preserves identities and composition of maps, and is monotone for `⊒`.
- The process of a bijection `f`: one state and a step `⟨'a | '(f a)⟩` for each `a`.
  `proc_id` is the case of the identity.
- Composing with the process of a bijection is relabelling along it.
- Associativity, the two unit maps and the symmetry of `&&`, taken from `SilEvents.Prod`,
  as such processes.
- Done when: the lemma about composing with a bijection is proved for the four maps.

### Step 7: negation

- `neg_step`, `proc_neg` (done).
- Negation is relabelling along the swap of `&&`.
- It preserves identities, reverses `;;`, is monotone, and negating twice gives back the
  same steps.

### Step 8: ⊗ and ⅋

- `tensor_step`, `proc_tensor`, `parr_step`, `proc_parr` (done).
- Inversion lemmas, as for `comp_step`.
- The negation of σ ⊗ τ has the steps of ¬σ ⅋ ¬τ. So every law of ⅋ follows from one of ⊗.
- Both preserve homomorphisms, rule by rule, so they respect isomorphism.
- Both preserve `⊒`. This needs a description of the traces of σ ⊗ τ from those of σ and τ,
  like `zip` in step 5.
- ⊗ preserves identities and composition:
  `id[A] ⊗ id[C] ≡ id[A ⨂ C]` and `(σ ;; σ') ⊗ (τ ;; τ') ≡ (σ ⊗ τ) ;; (σ' ⊗ τ')`.
- Test: the example of plan §10, σ with the steps `a`, `b`, `(a, b)` and τ with `a′`, `b′`,
  `(a′, b′)`. Each of σ ⊗ τ and σ ⅋ τ has ten steps, and they share seven.

### Step 9: symmetric monoidal laws

- The four maps of step 6 are natural for ⊗.
- The pentagon, triangle and hexagon laws, and the symmetry is its own inverse.
- By the lemma of step 6 these reduce to equations between maps of events, which SilEvents
  already has for `&&`.

### Step 10: closure

- `curry`: a process on `(C ⨂ A) ⊸ B` read as one on `C ⊸ (A ⅋ B)`, by relabelling along
  associativity. It has an inverse.
- It is compatible with composition in each of the three positions (plan §10):
  - `curry ((ρ ⊗ id[A]) ;; σ) ≡ ρ ;; curry σ`
  - `curry (σ ;; τ) ≡ curry σ ;; (id[A] ⅋ τ)`
  - `curry ((id[C] ⊗ α) ;; σ) ≡ curry σ ;; (¬α ⅋ id[B])`
- Done when: these hold. With steps 7 to 9 and `1` as dualizing object, the processes are a
  \*-autonomous category.

### Step 11 (optional): unit, counit and the snake identities

- The unit on `1 ⊸ (¬A ⅋ A)` and the counit on `(A ⨂ ¬A) ⊸ 1`: the identity, relabelled.
- The snake identities with ⊗ on one side and ⅋ on the other. With the same operation on
  both sides the composite has no steps, which is why the structure is not compact closed.

### Step 12 (optional): choice and interleaving

- Choice between two processes of the same type: the disjoint union of the states and of the
  initial states. Its traces are the union of the two trace sets.
- `;;`, ⊗ and ⅋ distribute over it. Not checked.
- Interleaving, which joins nothing, with the event type `A + B`.

## Order

Isomorphism, in step 3, is next: every law is proved through it. Then 4 and 5 give the
category. Steps 6 and 7 are independent of 5. Step 8 needs 5 for its congruence and 7 for ⅋.
Steps 9 and 10 need 6 and 8.

## Proved outside the repository

These were proved on 2026-12-18 in scratch files, against the definitions of Processes.v at
the time. They are not in the repository and have to be ported.

- Step 3: the soundness of backward simulation, and the completeness statement.
- Step 7: negation is relabelling along the swap, and negating twice gives back the same
  steps.
- Step 8: for the test, the joined steps exist, a join on sources alone is not a step of the
  tensor, and a join on targets alone is not a step of the par.

## Risks

- `⟨a | b⟩` is a function. Taking apart a step with a given label needs the lemmas about it,
  so each operation needs its own inversion lemma, and proofs that skip it get long.
- `≡` is an equality of sets. `equiv_refines` goes through the antisymmetry of `⊆`, which
  uses functional and propositional extensionality.
- The laws of steps 8 to 10 were checked by hand for the plan, up to isomorphism. The
  coherence laws of step 9 were not checked at all. A law may fail.
- The description of the traces of σ ⊗ τ in step 8 is not proved. If it fails, ⊗ does not
  preserve `⊒`, although it still respects isomorphism.
- Isomorphism is finer than `≡`. A law that holds for `≡` and not up to isomorphism would
  fall outside decision 9. None is known.
