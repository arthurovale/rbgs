From Coinduction Require Import all.
Import CoindNotations.

Require Import coqrel.LogicalRelations.

Require Import comobj.SilLTS.
Import SilLTS.

Require Import comobj.VisLTS.
Require Import comobj.Traces.
Require Import comobj.Refinement.

Local Open Scope em_scope.

Section SIMF.
  Context {E : Type} {Kα Sα Kβ Sβ : Type} {Sα_po : PPoset Sα} {Sβ_po : PPoset Sβ}
    (α : Sα -> convex_set (Tsil (Kα,E) Sα)) (β : Sβ -> convex_set (Tsil (Kβ,E) Sβ)).

  Section NoElim.
    #[local] Unset Elimination Schemes.
    Inductive divpresInd (Rdiv : rel Sα Sβ) : rel Sα Sβ :=
    | dpi sα sβ : (forall sα', α ⊢ sα -ɛ-> sα' ->
        (exists sβ', β ⊢ sβ -ɛ-> sβ' /\ Rdiv sα' sβ') \/ divpresInd Rdiv sα' sβ)
        -> (α ⊢ sα -↺-> -> (exists sβ', β ⊢ sβ -ɛ-> sβ' /\ Rdiv sα sβ') \/ β ⊢ sβ -↺->) ->
        divpresInd Rdiv sα sβ.
  End NoElim.

  Lemma divpresInd_ind Rdiv (P : rel Sα Sβ) :
    (forall sα sβ,
      (forall sα', α ⊢ sα -ɛ-> sα' ->
        (exists sβ', β ⊢ sβ -ɛ-> sβ' /\ Rdiv sα' sβ') \/ (divpresInd Rdiv sα' sβ /\ P sα' sβ)) ->
      (α ⊢ sα -↺-> -> (exists sβ', β ⊢ sβ -ɛ-> sβ' /\ Rdiv sα sβ') \/ β ⊢ sβ -↺->) ->
      P sα sβ) ->
    forall sα sβ, divpresInd Rdiv sα sβ -> P sα sβ.
  Proof.
    intros H. fix F 3. intros ? ? [sα sβ Hs Hd]. apply H; [| exact Hd]. intros sα' Hstep.
    destruct (Hs sα' Hstep) as [Hm | Hm]; [left; exact Hm | right; split; [exact Hm | exact (F _ _ Hm)]].
  Qed.
  Register Scheme divpresInd_ind as ind_nodep for divpresInd.

  Program Definition divpresF : mon (rel Sα Sβ) :=
  {| body Rdiv sα sβ := divpresInd Rdiv sα sβ |}.
  Next Obligation.
    intros Rdiv Rdiv' HR sα sβ H. induction H. constructor. 
    - intros sα' Htrans. destruct (H sα' Htrans) as [[sβ' [Hb Hr]] | [_ IH]].
      + left. exists sβ'. split; [assumption | apply HR; assumption].
      + right; assumption.
    - intros Htrans. destruct (H0 Htrans) as [[sβ' [Htβ HRdiv]] | H1].
      + left. exists sβ'. split. assumption. apply HR. assumption.
      + right; assumption.
  Qed.

  Local Notation "R ←" := (R true) (at level 1).
  Local Notation "R →" := (R false) (at level 1).

  Variant simF_ (R : bool -> rel Sα Sβ) : bool -> rel Sα Sβ :=
  | simF_game sα sβ :
    ((forall e sα', α ⊢ sα =e=> sα' -> 
      (* Chappe uses R←^+ in the visible branch instead *)
       exists sβ', β ⊢ sβ =e=> sβ' /\ R← sα' sβ')
        /\ 
        (forall sα', α ⊢ sα -ɛ-> sα' -> 
          ((exists sβ', β ⊢ sβ -ɛ+-> sβ' /\ R← sα' sβ') 
          \/ 
          (R← sα' sβ /\ R→ sα' sβ)))
        /\
        (α ⊢ sα -↺-> -> (R← sα sβ /\ R→ sα sβ))
        /\
        (α ⊢ sα -✓-> -> exists sβ', β ⊢ sβ -ɛ*-> sβ' /\ β ⊢ sβ' -✓->))
          -> simF_ R true sα sβ
  | simF_divpres sα sβ : divpresF R→ sα sβ -> simF_ R false sα sβ
  .

  Program Definition simF : mon (bool -> rel Sα Sβ) :=
    {| body := simF_ |}.
  Next Obligation.
    intros R R' HR b sα sβ Hsim.
    destruct Hsim as [sα sβ [Hvis [Hsil [Hdiv Hdone]]] | sα sβ Hdp]; constructor.
    - split; [| split; [| split]].
      + intros e sα' Hstep. destruct (Hvis e sα' Hstep) as [sβ' [H1 H2]].
        exists sβ'. split.
        * assumption.
        * apply HR←. assumption.
      + intros sα' Hstep. destruct (Hsil sα' Hstep) as [[sβ' [H1 H2]] | [H1 H2]].
        * left. exists sβ'. split; [exact H1 | apply HR←; exact H2].
        * right. split; [apply HR←; exact H1 | apply HR→; exact H2].
      + intros Hd. destruct (Hdiv Hd) as [H1 H2].
        split; [apply HR←; exact H1 | apply HR→; exact H2].
      + exact Hdone.
    - exact (Hbody divpresF R→ R'→ HR→ sα sβ Hdp).
  Qed.
End SIMF.

Section SIM.
  Context {E : Type} {Kα Sα Kβ Sβ : Type} {Sα_po : PPoset Sα} {Sβ_po : PPoset Sβ}.

  Definition sim_ 
    (α : Sα -> convex_set (Tsil (Kα,E) Sα)) 
    (β : Sβ -> convex_set (Tsil (Kβ,E) Sβ)) : bool -> rel Sα Sβ := gfp (simF α β).

  Definition sim (α : SilLTS (Kα,E) Sα) (β : SilLTS (Kβ,E) Sβ) : Prop :=
    forall sα, sα ∈ init α -> exists sβ, sβ ∈ init β /\ sim_ α β true sα sβ.

  Lemma sim_unfold {α : SilLTS (Kα,E) Sα} {β : SilLTS (Kβ,E) Sβ} {sα sβ}: 
    sim_ α β true sα sβ <-> simF α β (sim_ α β) true sα sβ.
  Proof.
    split.
    - intros Hsim. unfold sim_ in Hsim. apply (gfp_fp (simF α β)) in Hsim.
      assumption.
    - intros HsimF. unfold sim_. apply (gfp_fp (simF α β)). assumption.
  Qed.

  Lemma sim_div_unfold {α : SilLTS (Kα,E) Sα} {β : SilLTS (Kβ,E) Sβ} {sα sβ}: 
    sim_ α β false sα sβ <-> divpresInd α β (sim_ α β false) sα sβ.
  Proof.
    split.
    - intros Hsim. apply (gfp_fp (simF α β)) in Hsim. inversion Hsim; subst.
      assumption.
    - intros HsimF. apply (gfp_fp (simF α β)). constructor. exact HsimF.
  Qed.
End SIM.

Local Close Scope em_scope.
Local Open Scope set_scope.

Section SOUNDNESS.
  Context {E : Type}
    {Kα Sα : Type} `{Sα_dcpo: DCPO Sα} `{!Finitary (R := lce (P := Sα))}
    {Kβ Sβ : Type} `{Sβ_dcpo: DCPO Sβ} `{!Finitary (R := lce (P := Sβ))}. 

  Lemma sim_sil_star {α : SilLTS (Kα,E) Sα} {β : SilLTS (Kβ,E) Sβ} {sα sα' sβ} :
    α ⊢ sα -ɛ*-> sα' -> sim_ α β true sα sβ ->
    exists sβ', β ⊢ sβ -ɛ*-> sβ' /\ sim_ α β true sα' sβ'.
  Proof.
    intros Hstar. revert sβ.
    induction Hstar as [sα | sα sα1 sα' kα Hstep ? IH]; intros sβ Hsim.
    - exists sβ. split; [constructor | exact Hsim].
    - apply (proj1 sim_unfold) in Hsim. inversion Hsim as [? ? [_ [Hsil _]] |]; subst.
      assert (Hstep': α ⊢ sα -ɛ-> sα1) by (exists kα; assumption).
      destruct (Hsil sα1 Hstep') as [[sβ1 [[kβ [sβm [Hβ Hβstar]]] HR]] | [HR _]].
      + destruct (IH sβ1 HR) as [sβ' [Hstar' Hsim']].
        exists sβ'. split; [| exact Hsim'].
        eapply sil_star_cons. apply Hβ. etransitivity.
        eapply Hβstar. assumption.
      + apply IH. assumption.
  Qed.

  Lemma sim_div_divpres {α : SilLTS (Kα,E) Sα} {β : SilLTS (Kβ,E) Sβ} :
    forall sα sβ, sim_ α β false sα sβ -> diverges α sα -> diverges β sβ.
  Proof. 
    change (forall sα sβ, sim_ α β false sα sβ -> diverges α sα -> gfp (divergesF β) sβ).
    coinduction R CH.
    intros sα sβ Hsim Hd. apply sim_div_unfold in Hsim.
    revert Hd. induction Hsim as [sα sβ Hstep Hdiv]. intros Hd.
    pose proof Hd as Hd0. apply diverges_unfold in Hd. destruct Hd as [Hd | [kα [sα' [Hα Hd]]]].
    - destruct (Hdiv Hd) as [[sβ' [Hβ HR]] | Hβ].
      + right. destruct Hβ as [kβ Hβ]. exists kβ. exists sβ'. split. 
        exact Hβ. eapply CH. apply HR. apply Hd0.
      + left. exact Hβ.
    - assert (Hα': α ⊢ sα -ɛ-> sα') by (exists kα; assumption).
      destruct (Hstep sα' Hα') as [[sβ' [Hβ HR]] | [_ IH]].
      + right. destruct Hβ as [kβ Hβ]. exists kβ. exists sβ'. 
        split. exact Hβ. 
        eapply CH. apply HR. assumption.
      + apply IH. assumption.
  Qed.

  Lemma diverges_sil_star {β : SilLTS (Kβ,E) Sβ} (R : Chain (divergesF β)) s s' :
    β ⊢ s -ɛ*-> s' -> `R s' -> `R s.
  Proof.
    induction 1 as [| s s_mid s' kβ Hstep _ IH]; intros Hs'.
    - exact Hs'.
    - apply (b_chain R). right. exists kβ. exists s_mid. split; [exact Hstep | exact (IH Hs')].
  Qed.

  Lemma sim_divpres {α : SilLTS (Kα,E) Sα} {β : SilLTS (Kβ,E) Sβ} :
    forall sα sβ, sim_ α β true sα sβ -> diverges α sα -> diverges β sβ.
  Proof.
    change (forall sα sβ, sim_ α β true sα sβ -> diverges α sα -> gfp (divergesF β) sβ).
    coinduction R CH.
    intros sα sβ Hsim Hd. apply (proj1 sim_unfold) in Hsim.
    inversion Hsim as [? ? [_ [Hsil [Hdiv Hdone]]] |]; subst.
    pose proof Hd as Hd0. apply diverges_unfold in Hd. destruct Hd as [Hd | [kα [sα' [Hα Hd]]]].
    - destruct (Hdiv Hd) as [_ Hfalse].
      apply (gfp_bchain R). eapply sim_div_divpres. apply Hfalse. assumption.
    - destruct (Hsil sα' (ex_intro _ kα Hα)) as [[sβ' [[kβ [s_mid [Hβ Hstar]]] HR]] | [_ Hfalse]].
      + right. exists kβ. exists s_mid. split; [exact Hβ |].
        apply (diverges_sil_star R s_mid sβ' Hstar). exact (CH sα' sβ' HR Hd).
      + apply (gfp_bchain R). eapply sim_div_divpres. exact Hfalse. assumption.
  Qed.

  Lemma soundness_at {α : SilLTS (Kα,E) Sα} {β : SilLTS (Kβ,E) Sβ} {sα : Sα} {sβ : Sβ} : 
    sim_ α β true sα sβ -> traces_at (louden α) sα ⊆ traces_at (louden β) sβ.
  Proof.
    intros Hsim p Hp.
    apply (traces_at_coind (louden β)
      (fun sβ p => exists sα, sim_ α β true sα sβ /\ p ∈ traces_at (louden α) sα));
      [| exists sα; split; assumption].
    clear sα sβ Hsim p Hp. intros sβ p (sα & Hsim & Hp).
    apply traces_at_mem in Hp.
    destruct Hp as [t [Hlouden Hp]]. apply (proj1 sim_unfold) in Hsim.
    inversion Hsim as [? ? [Hvis [Hsil [Hdiv Hdone]]] |]; subst.
    destruct t as [ | [[] | [e sα']]].
    - exists ↺. split; [| exact Hp].
      apply louden_div. eapply sim_divpres. apply sim_unfold. exact Hsim.
      apply louden_div. exact Hlouden.
    - exists ✓. split; [| exact Hp].
      apply louden_done in Hlouden as [sα' [Hα_sil_path Hα_done]].
      apply sim_unfold in Hsim.
      destruct (sim_sil_star Hα_sil_path Hsim) as [sβ' [Hβ_sil_path Hsim']].
      apply louden_done. rewrite sim_unfold in Hsim'.
      inversion Hsim' as [? ? [_ [_ [_ Hdone']]] |]; subst.
      destruct (Hdone' Hα_done) as [sβ'' [Hβ_sil_path' Hβ_done]].
      exists sβ''. split. etransitivity. exact Hβ_sil_path. all: assumption.
    - apply louden_mem_vis in Hlouden.
      destruct (Hvis e sα' Hlouden) as [sβ' [Hβ HR]].
      exists (-e-> sβ'). split.
      + apply louden_mem_vis. assumption.
      + destruct Hp as [q [Hq ->]]. exists q. split; [| reflexivity].
        exists sα'. split; assumption.
  Qed.

  Theorem soundness {α : SilLTS (Kα,E) Sα} {β : SilLTS (Kβ,E) Sβ} : 
    sim α β -> α ⊒ β.
  Proof.
    intros Hsim. unfold refines, traces. intros p Hp.
    apply em_ext_set_mem in Hp as (sα & Hsα & Hp). rewrite louden_init in Hsα.
    destruct (Hsim sα Hsα) as (sβ & Hsβ & Hsim').
    apply em_ext_set_mem. exists sβ. split.
    - rewrite louden_init. exact Hsβ.
    - apply (soundness_at Hsim'). exact Hp.
  Qed.
End SOUNDNESS.