Require Import Stdlib.Lists.List. Import ListNotations.

Require Import Stdlib.Logic.FunctionalExtensionality.

Require Import SilEvents.
Import SilEvents.

Require Import structures.SemiLattices.

(** * Processes *)

(** ** Definition *)

Declare Scope proc_scope.
Delimit Scope proc_scope with proc.

Local Open Scope set_scope.

Definition step (A S : Type) : Type := ⇑A * S.

Definition mk_step {A S} (a : ⇑A) (s : S) : step A S := (a, s).

Definition step_emb {A S} (t : step A S) : set (step A S) := set_emb t.
Coercion step_emb : step >-> set.

Notation "a ⋅ t" := (mk_step a t)
  (at level 60, right associativity) : proc_scope.

Notation "'∑' i .. j , M" :=
  (lsup (L := set _) (fun i => .. (lsup (L := set _) (fun j => (M : set _))) .. ))
  (at level 65, i binder, j binder, right associativity) : proc_scope.

Local Open Scope proc_scope.

Notation "- a -> t" := (mk_step a t)
  (at level 35, a at level 35, t at level 35) : proc_scope.

Record Process A :=
  {
    state : Type;
    trans :> state -> set (step A state);
    init : set state;
  }.

Arguments state {A} _.
Arguments trans {A} _.
Arguments init {A}.

Notation "α ⊢ s - e -> t" := (trans α s (-e-> t))
  (at level 70, s at level 35, e at level 35, t at level 35) : proc_scope.

(** ** Runs, Traces, Refinement *)

Reserved Notation "α ⊢ s = t => s'"
  (at level 70, s at level 35, t at level 35, s' at level 35).
Inductive run {A} (α : Process A) : state α -> list A -> state α -> Prop :=
| run_nil s : α ⊢ s =[]=> s
| run_sil s s_mid t s' : α ⊢ s -ɛ-> s_mid -> α ⊢ s_mid =t=> s' -> α ⊢ s =t=> s'
| run_vis s a s_mid t s' : α ⊢ s -'a-> s_mid -> α ⊢ s_mid =t=> s' -> α ⊢ s =(a::t)=> s'
where "α ⊢ s = t => s'" := (run α s t s') : proc_scope.

Lemma run_app {A} {α : Process A} : 
  forall s t s_mid t' s', 
    α ⊢ s =t=> s_mid -> α ⊢ s_mid =t'=> s' -> α ⊢ s =(t ++ t')=> s'.
Proof.
  intros s t s_mid t' s' Ht Ht'. induction Ht; cbn.
  - assumption.
  - eapply run_sil. exact H. apply IHHt. apply Ht'.
  - eapply run_vis. apply H. apply IHHt. assumption.
Qed.

Lemma run_app_inv {A} {α : Process A} : 
  forall s t t' s', α ⊢ s =(t ++ t')=> s' -> 
    exists s_mid, α ⊢ s =t=> s_mid /\ α ⊢ s_mid =t'=> s'.
Proof.
  intros s t t' s' H. remember (t ++ t') as t'' eqn:Heq. revert t t' Heq.
  induction H as [s | s s_mid t'' s' Hstep Hrun IH | s a s_mid t'' s' Hstep Hrun IH]; 
  intros t t' Heq.
  - symmetry in Heq. apply app_eq_nil in Heq. destruct Heq as [-> ->].
    exists s. split; [constructor | constructor].
  - destruct (IH t t' Heq) as [s_mid' [H H']].
    exists s_mid'. split.
    + eapply run_sil. exact Hstep. assumption.
    + assumption.
  - destruct t as [| a' t]; cbn in Heq.
    + exists s. split; [constructor | ]. rewrite <- Heq.
      eapply run_vis. exact Hstep. exact Hrun.
    + injection Heq as <- Heq. destruct (IH _ _ Heq) as [s_mid' [H H']].
      exists s_mid'. split. 
      eapply run_vis. eassumption. assumption. assumption.
Qed.

Arguments run_app {_ _ _ _ _ _ _}.

Definition obs {A} (x : ⇑A) : list A := 
  match x with 
  |  'a => [a] 
  | ɛ => []
  end.

Lemma step_run {A} {α : Process A} : 
  forall a s s', α ⊢ s -a-> s' -> α ⊢ s =obs a=> s'.
Proof.
  intros. destruct a as [a | ]; simpl.
  - eapply run_vis. exact H. constructor.
  - eapply run_sil. exact H. constructor.
Qed.

Definition traces_at {A} (α : Process A) (s : state α) : set (list A) :=
  fun t => exists s', α ⊢ s =t=> s'.

Definition traces {A} (α : Process A) : set (list A) :=
  fun t => exists s, s ∈ init α /\ t ∈ traces_at α s.

Definition prefix {A} (p t : list A) : Prop := exists t', t = p ++ t'.

Global Instance prefix_preorder {A} : PreOrder (prefix (A := A)).
Proof.
  split.
  - intros s. exists []. symmetry. apply app_nil_r.
  - intros s t u [x ->] [y ->]. exists (x ++ y). symmetry. apply app_assoc.
Qed.

Lemma traces_pref_cl {A} {α : Process A} : 
  forall p t, prefix p t -> t ∈ traces α -> p ∈ traces α.
Proof.
  intros p t [t' ->] Ht. destruct Ht as [s [Hinit [s' Ht]]].
  apply run_app_inv in Ht. destruct Ht as [s_mid [Hp _]].
  exists s; split; [assumption | ]. exists s_mid; assumption.
Qed.

Definition refines {A} (α β : Process A) : Prop :=
  traces α ⊆ traces β.

Notation "α ⊒ β" := (refines α β) (at level 70, no associativity) : proc_scope.
Notation "α ≡ β" := (traces α = traces β) (at level 70, no associativity) : proc_scope.

Lemma refines_refl {A} (α : Process A) : α ⊒ α.
Proof.
  intros t Ht. exact Ht.
Qed.

Lemma refines_trans {A}
  (α : Process A) (β : Process A) (γ : Process A) : 
  α ⊒ β -> β ⊒ γ -> α ⊒ γ.
Proof.
  intros Hab Hbc. unfold refines.
  transitivity (traces β); assumption.
Qed.

Lemma equiv_refines  {A} (α : Process A) (β : Process A) : 
  α ≡ β <-> α ⊒ β /\ β ⊒ α.
Proof.
  split.
  - intros H. unfold refines. rewrite H. split; reflexivity.
  - intros [Hl Hr]. apply antisymmetry; assumption.
Qed.

Global Instance refines_preorder {A} : PreOrder (refines (A := A)).
Proof.
  split.
  - exact refines_refl.
  - exact refines_trans.
Qed.

(** ** Simulations *)

(** *** Forward Simulations *)

Definition fw_simF {A} (α β : Process A) (R : state α -> state β -> Prop)
  (sα : state α) (sβ : state β) : Prop :=
  forall a sα', α ⊢ sα -a-> sα' -> exists sβ', β ⊢ sβ =(obs a)=> sβ' /\ R sα' sβ'.

Definition fw_sim_ {A} (α β : Process A) (sα : state α) (sβ : state β) : Prop :=
  exists R : state α -> state β -> Prop,
    R sα sβ /\ (forall s t, R s t -> fw_simF α β R s t).

Lemma fw_sim_unfold {A} {α β : Process A} {sα : state α} {sβ : state β} :
  fw_sim_ α β sα sβ -> fw_simF α β (fw_sim_ α β) sα sβ.
Proof.
  intros [R [HR Hsim]]. intros a sα' Hstep.
  destruct (Hsim sα sβ HR a sα' Hstep) as [sβ' [Hrun HR']].
  exists sβ'. split; [assumption |]. exists R. split; [assumption |].
  exact Hsim.
Qed.

Lemma fw_simF_mon {A} {α β : Process A} (R R' : state α -> state β -> Prop) :
  (forall s t, R s t -> R' s t) -> forall s t, fw_simF α β R s t -> fw_simF α β R' s t.
Proof.
  intros Hle sα sβ HsimF a sα' Hstep.
  destruct (HsimF a sα') as [sβ' [Hrun HR']]; [assumption | ].
  exists sβ'; split; [assumption | ]. apply Hle. assumption.
Qed.

Lemma fw_sim_fold {A} {α β : Process A} {sα : state α} {sβ : state β} :
  fw_simF α β (fw_sim_ α β) sα sβ -> fw_sim_ α β sα sβ.
Proof.
  intros HsimF. exists (fw_simF α β (fw_sim_ α β)). split; [assumption | ].
  intros sα' sβ' HsimF'. eapply fw_simF_mon. intros s t. apply fw_sim_unfold.
  assumption.
Qed.

Definition fw_sim {A} (α β : Process A) : Prop :=
  forall sα, sα ∈ init α -> exists sβ, sβ ∈ init β /\ fw_sim_ α β sα sβ.

Section FW_SOUNDNESS.
  Context {A : Type} {α β : Process A}.

  Lemma fw_soundness_ (sα : state α) (sβ : state β) : 
    fw_sim_ α β sα sβ -> traces_at α sα ⊆ traces_at β sβ.
  Proof.
    intros [R [HR Hsim]] t [sα' Hα]. revert sβ HR.
    induction Hα as [? | sα s_midα t s' Hstepα Hrunα IH | sα a s_midα t s' Hstepα Hrunα IH];
      intros sβ HR.
    - exists sβ. constructor.
    - specialize (Hsim sα sβ HR ɛ s_midα Hstepα).
      destruct Hsim as [s_midβ [Hrunβ HR']].
      destruct (IH _ HR') as [sβ' Hrunβ'].
      pose proof (run_app Hrunβ Hrunβ') as Hrun. 
      exists sβ'. exact Hrun.
    - specialize (Hsim sα sβ HR 'a s_midα Hstepα).
      destruct Hsim as [s_midβ [Hrunβ HR']].
      destruct (IH _ HR') as [sβ' Hrunβ'].
      pose proof (run_app Hrunβ Hrunβ') as Hrun.
      exists sβ'. exact Hrun.
  Qed.

  Lemma fw_soundness : fw_sim α β -> α ⊒ β.
  Proof.
    intros Hsim. unfold refines. intros t Ht. destruct Ht as [sα [Hinitα Ht]].
    destruct (Hsim sα Hinitα) as [sβ [Hinitβ Hsim_]].
    exists sβ. split; [exact Hinitβ | ].
    apply (fw_soundness_ sα sβ); assumption.
  Qed.
End FW_SOUNDNESS.

(** *** Backward Simulations *)

(* TODO *)

(** *** State Homomorphisms and Isomorphisms *)

Record homomor {A} (α : Process A) (β : Process A) :=
  {
    carrier :> state α -> state β;
    
    homo_eq : forall sα a sα', α ⊢ sα -a-> sα' -> 
      β ⊢ carrier sα -a-> carrier sα';
    homo_init : forall sα, sα ∈ init α -> carrier sα ∈ init β;
  }.
Arguments carrier {_ _ _}.
Arguments homo_eq {_ _ _}.
Arguments homo_init {_ _ _}.

Lemma homomor_refines {A} {α : Process A} {β : Process A} 
  (h : homomor α β) : α ⊒ β.
Proof.
   eapply fw_soundness. intros sα Hinitα.
   exists (h sα). split. 
   - apply homo_init. assumption.
   - exists (fun sα => fun sβ => sβ = h sα). split.
     + reflexivity.
     + intros sα' sβ' HR a sα'' Hstepα.
       exists (h sα''). split; [ | reflexivity].
       apply step_run. rewrite HR. apply homo_eq. assumption.
Qed.

Record isomor {A} (α : Process A) (β : Process A) := 
  {
    fw : homomor α β;
    bw : homomor β α;

    fw_bw : fcomp bw fw = fun s => s;
    bw_fw : fcomp fw bw = fun s => s;
  }.
Arguments fw {_ _ _}.
Arguments bw {_ _ _}.
Arguments fw_bw {_ _ _}.
Arguments bw_fw {_ _ _}.

Lemma isomor_equiv  {A} {α : Process A} {β : Process A} 
  (h : isomor α β) : α ≡ β.
Proof.
  apply antisymmetry.
  - apply homomor_refines. exact (fw h).
  - apply homomor_refines. exact (bw h).
Qed.

(** ** Category *)

Definition proc_id {A} : Process (A ⊸ A) :=
  {|
    state := unit;
    trans := fun i => ∑ a, ⟨'a | 'a⟩ ⋅ i;
    init s := True;
  |}.

Inductive comp_step {A B C} (σ : Process (A ⊸ B)) (τ : Process (B ⊸ C)) :
  state σ * state τ -> step (A ⊸ C) (state σ * state τ) -> Prop :=
| comp_sync sσ sτ a b c sσ' sτ' :
    σ ⊢ sσ -⟨a | 'b⟩-> sσ' -> τ ⊢ sτ -⟨'b | c⟩-> sτ' ->
    comp_step σ τ (sσ, sτ) (-⟨a | c⟩-> (sσ', sτ'))
| comp_left sσ sτ a sσ' :
    σ ⊢ sσ -⟨a | ɛ⟩-> sσ' ->
    comp_step σ τ (sσ, sτ) (-⟨a | ɛ⟩-> (sσ', sτ))
| comp_right sσ sτ c sτ' :
    τ ⊢ sτ -⟨ɛ | c⟩-> sτ' ->
    comp_step σ τ (sσ, sτ) (-⟨ɛ | c⟩-> (sσ, sτ')).

Definition proc_comp {A B C} (σ : Process (A ⊸ B)) (τ : Process (B ⊸ C)) : Process (A ⊸ C) :=
  {|
    state := state σ * state τ;
    trans := comp_step σ τ;
    init s := init σ (fst s) /\ init τ (snd s);
  |}.

Notation "σ ;; τ" := (proc_comp σ τ) (at level 60, right associativity) : proc_scope.
Notation "'id[' A ]" := (@proc_id A) (format "'id[' A ]") : proc_scope.

Section COMP_ID_L.
  Program Definition proc_comp_id_left_fw {A B} (σ : Process (A ⊸ B)) :
    homomor (σ ;; id[B]) σ :=
    {|
      carrier := fun s => fst s;
    |}.
  Next Obligation.
    destruct u. destruct u0. simpl.
    inversion H; subst.
    - inversion H6. inversion H0. apply spair_inj in H2.
      destruct H2; subst. inversion H1; subst. assumption.
    - assumption.
    - inversion H1. inversion H0. apply spair_inj in H3.
      destruct H3. inversion H2.
  Qed.

  Program Definition proc_comp_id_left_bw {A B} (σ : Process (A ⊸ B)) :
    homomor σ (σ ;; id[B]) :=
    {|
      carrier := fun s => (s, tt);
    |}.
  Next Obligation.
    revert H. rewrite <- (spair_eta a).
    generalize (SilEvents.ext Prod.p1 a) (SilEvents.ext Prod.p2 a). clear a. 
    intros a [b | ] H.
    - eapply comp_sync. exact H. econstructor. reflexivity.
    - eapply comp_left. exact H.
  Qed.

  Program Definition proc_comp_id_left_iso {A B} (σ : Process (A ⊸ B)) :
    isomor (σ ;; id[B]) σ :=
    {|
      fw := proc_comp_id_left_fw σ;
      bw := proc_comp_id_left_bw σ;
    |}.
  Next Obligation.
    unfold fcomp. extensionality s. destruct s as [s []]. reflexivity.
  Qed.

  Lemma proc_comp_id_left {A B} (σ : Process (A ⊸ B)) : 
    σ ;; id[B] ≡ σ.
  Proof.
    apply isomor_equiv. exact (proc_comp_id_left_iso σ).
  Qed.
End COMP_ID_L.

Section COMP_ID_R.
  Program Definition proc_comp_id_right_fw {A B} (σ : Process (A ⊸ B)) :
    homomor (id[A] ;; σ) σ :=
    {|
      carrier := fun s => snd s;
    |}.
  Next Obligation.
    destruct u. destruct u0. simpl.
    inversion H; subst.
    - inversion H3. inversion H0. apply spair_inj in H2.
      destruct H2; subst. inversion H2; subst. assumption.
    - inversion H1. inversion H0. apply spair_inj in H3.
      destruct H3. inversion H3.
    - assumption.
  Qed.

  Program Definition proc_comp_id_right_bw {A B} (σ : Process (A ⊸ B)) :
    homomor σ (id[A] ;; σ) :=
    {|
      carrier := fun s => (tt, s);
    |}.
  Next Obligation.
    revert H. rewrite <- (spair_eta a).
    generalize (SilEvents.ext Prod.p1 a) (SilEvents.ext Prod.p2 a). clear a. 
    intros [a | ] b H.
    - eapply comp_sync. econstructor. reflexivity. exact H.
    - eapply comp_right. exact H.
  Qed.

  Program Definition proc_comp_id_right_iso {A B} (σ : Process (A ⊸ B)) :
    isomor (id[A] ;; σ) σ :=
    {|
      fw := proc_comp_id_right_fw σ;
      bw := proc_comp_id_right_bw σ;
    |}.
  Next Obligation.
    unfold fcomp. extensionality s. destruct s as [[] s]. reflexivity.
  Qed.

  Lemma proc_comp_id_right {A B} (σ : Process (A ⊸ B)) : 
    id[A] ;; σ ≡ σ.
  Proof.
    apply isomor_equiv. exact (proc_comp_id_right_iso σ).
  Qed.
End COMP_ID_R.

Section COMP_ASSOC.
  Program Definition proc_comp_assoc_fw {A B C D}
    (σ : Process (A ⊸ B)) (τ : Process (B ⊸ C)) (ρ : Process (C ⊸ D)) :
    homomor ((σ ;; τ) ;; ρ) (σ ;; (τ ;; ρ)) :=
  {|
    carrier := fun s => (fst (fst s), (snd (fst s), snd s));
  |}.
  Next Obligation.
    simpl.

  Lemma proc_comp_assoc {A B C D} 
    (σ : Process (A ⊸ B)) (τ : Process (B ⊸ C)) (ρ : Process (C ⊸ D)) :
    (σ ;; τ) ;; ρ ≡ σ ;; (τ ;; ρ).
  Admitted.

(** ** *-autonomous structure *)

Inductive neg_step {A B} (σ : Process (A ⊸ B)) : state σ -> step (¬B ⊸ ¬A) (state σ) -> Prop :=
| neg_swap s a b s' :
    σ ⊢ s -⟨a | b⟩-> s' ->
    neg_step σ s (-⟨b | a⟩-> s').

Definition proc_neg {A B} (σ : Process (A ⊸ B)) : Process (¬B ⊸ ¬A) :=
{|
  state := state σ;
  trans := neg_step σ;
  init := init σ;
|}.

Inductive tensor_step {A B C D} (σ : Process (A ⊸ B)) (τ : Process (C ⊸ D)) :
  state σ * state τ -> step ((A ⨂ C) ⊸ (B ⨂ D)) (state σ * state τ) -> Prop :=
| tensor_left sσ sτ a b sσ' :
    σ ⊢ sσ -⟨a | b⟩-> sσ' ->
    tensor_step σ τ (sσ, sτ) (-⟨⟨a | ɛ⟩ | ⟨b | ɛ⟩⟩-> (sσ', sτ))
| tensor_right sσ sτ c d sτ' :
    τ ⊢ sτ -⟨c | d⟩-> sτ' ->
    tensor_step σ τ (sσ, sτ) (-⟨⟨ɛ | c⟩ | ⟨ɛ | d⟩⟩-> (sσ, sτ'))
| tensor_join sσ sτ a b c d sσ' sτ' :
    σ ⊢ sσ -⟨a | 'b⟩-> sσ' -> τ ⊢ sτ -⟨c | 'd⟩-> sτ' ->
    tensor_step σ τ (sσ, sτ) (-⟨⟨a | c⟩ | ⟨'b | 'd⟩⟩-> (sσ', sτ')).

Definition proc_tensor {A B C D} (σ : Process (A ⊸ B)) (τ : Process (C ⊸ D)) : 
  Process ((A ⨂ C) ⊸ (B ⨂ D)) :=
  {|
    state := state σ * state τ;
    trans := tensor_step σ τ; 
    init s := fst s ∈ init σ /\ snd s ∈ init τ;
  |}.

Inductive parr_step {A B C D} (σ : Process (A ⊸ B)) (τ : Process (C ⊸ D)) :
  state σ * state τ -> step ((A ⅋ C) ⊸ (B ⅋ D)) (state σ * state τ) -> Prop :=
| parr_left sσ sτ a b sσ' :
    σ ⊢ sσ -⟨a | b⟩-> sσ' ->
    parr_step σ τ (sσ, sτ) (-⟨⟨a | ɛ⟩ | ⟨b | ɛ⟩⟩-> (sσ', sτ))
| parr_right sσ sτ c d sτ' :
    τ ⊢ sτ -⟨c | d⟩-> sτ' ->
    parr_step σ τ (sσ, sτ) (-⟨⟨ɛ | c⟩ | ⟨ɛ | d⟩⟩-> (sσ, sτ'))
| parr_join sσ sτ a b c d sσ' sτ' :
    σ ⊢ sσ -⟨'a | b⟩-> sσ' -> τ ⊢ sτ -⟨'c | d⟩-> sτ' ->
    parr_step σ τ (sσ, sτ) (-⟨⟨'a | 'c⟩ | ⟨b | d⟩⟩-> (sσ', sτ')).

Definition proc_parr {A B C D} (σ : Process (A ⊸ B)) (τ : Process (C ⊸ D)) :
  Process ((A ⅋ C) ⊸ (B ⅋ D)) :=
  {|
    state := state σ * state τ;
    trans := parr_step σ τ;
    init s := fst s ∈ init σ /\ snd s ∈ init τ;
  |}.

