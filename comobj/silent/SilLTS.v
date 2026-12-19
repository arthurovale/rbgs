From Coinduction Require Import all.
Import CoindNotations.

Require Import interfaces.Functor.

Require Import structures.Posets.
Require Import structures.DCPOs.
Require Import structures.DCPOExtra.
Require Export structures.DCPOSLs.

Require Import Stdlib.Lists.List.
Export ListNotations.

Require Export comobj.silent.SilEvents.
Import SilEvents.

Require Import comobj.silent.LCoalg.

Local Open Scope em_scope.

(** * Communicating Objects *)

(** ** Transition Shape *)

(** A communicating object has several types of transitions:
- [↺] a divergent transition
- [-ɛ-> s] a silent transition to a new state [s]
- [-'e-> s] a visible transition with label [e] to a new state [s]
Note that since [S] has its own bottom element, there are also the following
special transitions:
- [-ɛ-> ↺_S] a silent transition to the later diverging state [↺_S]
- [-'e-> ↺_S] a visible transition to the later diverging state [↺_S]
these are special in that the only possible transition out of [↺_S] will
be the divergent transition [↺]
*)
Definition Tsil (E : Type) (S : Type) {Spp : PPoset S} : Type :=
  lift (unit + (⇑E * S)) (eq + (eq * pref))%rel.

#[global] Typeclasses Opaque Tsil.

Declare Scope tsil_scope.
Delimit Scope tsil_scope with tsil.

Notation "↺_S" := (bot (R := pref)) : tsil_scope.
Notation "↺" := lift_bot : tsil_scope.
Notation "- a -> t" := (lift_el (inr (a, t)))
  (at level 35, a at level 35, t at level 35) : tsil_scope.
Notation "✓" := (lift_el (inl tt)) : tsil_scope.

Open Scope tsil_scope.

Section TSIL.
  Context {E : Type} {S : Type} {Spp : PPoset S}.
  Local Instance Tsil_ppo : PPoset (Tsil E S) := lift_ppo.

  Lemma Tsil_ppo_bot_eq : (bot : Tsil E S) = ↺.
  Proof. apply lift_ppo_bot_eq. Qed.

  Section TSIL_DCPO.
    Context {Sdc : DirectedComplete (R := pref (P := S))}.
    Local Instance Tsil_dcpo : DCPO (Tsil E S) := lift_dcpo.

    Lemma Tsil_bot_eq : (bot : Tsil E S) = ↺.
    Proof. apply lift_bot_eq. Qed.

    Global Instance Tsil_finitary `{!Finitary (R := pref (P := S))} :
      Finitary (R := lce (P := Tsil E S)) := lift_finitary.
  End TSIL_DCPO.
End TSIL.

Global Hint Extern 1 (PPoset (Tsil _ _)) => simple eapply @Tsil_ppo : typeclass_instances.
Global Hint Extern 1 (DCPO (Tsil _ _)) => simple eapply @Tsil_dcpo : typeclass_instances.

Section TSIL_MAP.
  Context {E F : Type} {S S' : Type} {Spp : PPoset S} {Spp' : PPoset S'}.

  Definition Tsil_map (l : SilEvents.m E F) (h : S -> S') (t : Tsil E S) : Tsil F S' :=
    match t with
    | ↺ => ↺
    | -a-> s => -(SilEvents.ext l a)-> h s
    | ✓ => ✓
    end.

  Lemma Tsil_map_mon l (h : S -> S') `{!PreContinuous (RA := pref) (RB := pref) h} :
    Monotonic (Tsil_map l h) (pref ++> pref).
  Proof.
    intros t u Htu. destruct Htu as [u | x y Hxy]; cbn; [constructor |].
    destruct Hxy as [[] [] _ | [a s] [a' s'] [Ha Hs]]; cbn in *.
    - constructor. constructor. reflexivity.
    - subst a'. constructor. constructor.
      split; [reflexivity | exact (pc_mon (f := h) s s' Hs)].
  Qed.

  Lemma Tsil_map_strict l h : Strict (RA := pref) (RB := pref) (Tsil_map l h).
  Proof. unfold Strict. rewrite !Tsil_ppo_bot_eq. reflexivity. Qed.

  Definition Tsil_map_pc l (h : S -> S') `{!PreContinuous (RA := pref) (RB := pref) h} :
    PreContinuous (RA := pref) (RB := pref) (Tsil_map l h) :=
    {| pc_mon := Tsil_map_mon l h; pc_strict := Tsil_map_strict l h |}.
End TSIL_MAP.

Module TsilF <: Bifunctor SilEvents PPoset PPoset.
  Definition omap (X : SilEvents.t) (S : PPoset.t) : PPoset.t :=
    PPoset.mkt (Tsil X (PPoset.carrier S)).

  Definition fmap {E1 S1 E2 S2} (l : SilEvents.m E1 E2) (h : PPoset.m S1 S2) :
    PPoset.m (omap E1 S1) (omap E2 S2) :=
    @PPoset.mkm (omap E1 S1) (omap E2 S2)
      (Tsil_map l (PPoset.apply _ _ h)) (Tsil_map_pc l (PPoset.apply _ _ h)).

  Proposition fmap_id E S :
    fmap (SilEvents.id E) (PPoset.id S) = PPoset.id (omap E S).
  Proof. 
    apply PPoset.meq. intros [ | [[] | [[e |] s]]]; simpl; reflexivity. 
  Qed.

  Proposition fmap_compose {E1 S1 E2 S2 E3 S3}
      (l' : SilEvents.m E2 E3) (h' : PPoset.m S2 S3)
      (l : SilEvents.m E1 E2) (h : PPoset.m S1 S2) :
    fmap (SilEvents.compose l' l) (PPoset.compose h' h) =
      PPoset.compose (fmap l' h') (fmap l h).
  Proof.
    apply PPoset.meq. intros  [ | [[] | [[e |] s]]]; cbn; reflexivity.
  Qed.

  Include BifunctorTheory SilEvents PPoset PPoset.
End TsilF.

(** ** LTSs with Silent Events *)
Module SilLTS := LCoalg SilEvents TsilF.
Import SilLTS.
Export (hints, coercions) SilLTS.

Local Instance T_dcpo {E S} `{DCPO S} : DCPO (T E S) := Tsil_dcpo.
Global Hint Extern 1 (DCPO (SilLTS.T _ _)) => simple eapply @T_dcpo : typeclass_instances.

Global Instance T_dcomplete {E S} `{DCPO S} : DirectedComplete (R := pref (P := T E S)) :=
  lift_dcomplete.

Global Instance T_finitary {E S} `{DCPO S} `{!Finitary (R := lce (P := S))} :
  Finitary (R := lce (P := T E S)) := Tsil_finitary.

Abbreviation SilLTS := lcoalg.

Notation "α ⊢ s - e -> t" := (-e-> t ∈ α s)
  (at level 70, s at level 35, e at level 35, t at level 35) : tsil_scope.

#[warnings="-postfix-notation-not-level-1"]
Notation "α ⊢ s -↺->" := (↺ ∈ α s)
  (at level 70, s at level 35) : tsil_scope.
#[warnings="-postfix-notation-not-level-1"]
Notation "α ⊢ s -✓->" := (✓ ∈ α s)
  (at level 70, s at level 35) : tsil_scope.

Reserved Notation "α ⊢ s -ɛ*-> t" (at level 70, s at level 35, t at level 35).

Inductive sil_star {E} {Sα : Type} {Sα_po : PPoset Sα}
  (α : Sα -> convex_set (Tsil E Sα)) : Sα -> Sα -> Prop :=
| sil_star_nil s : α ⊢ s -ɛ*-> s
| sil_star_cons s s_mid s' :
  α ⊢ s -ɛ-> s_mid -> α ⊢ s_mid -ɛ*-> s' -> α ⊢ s -ɛ*-> s'
  where "α ⊢ s -ɛ*-> t" := (sil_star α s t) : tsil_scope.

Lemma sil_star_trans {E S} {Spo : PPoset S} {α : S -> convex_set (Tsil E S)} {s1 s2 s3} :
  α ⊢ s1 -ɛ*-> s2 -> α ⊢ s2 -ɛ*-> s3 -> α ⊢ s1 -ɛ*-> s3.
Proof.
  induction 1 as [| s1 sm s2 Hstep _ IH]; intros H23; [exact H23 |].
  eapply sil_star_cons. apply Hstep. apply IH. apply H23.
Qed.

Local Instance sil_star_preorder {E S} {Spp : PPoset S} (α : S -> convex_set (Tsil E S)) :
  PreOrder (sil_star α).
Proof.
  split.
  - intros s. constructor.
  - intros s1 s2 s3. apply sil_star_trans.
Qed.
Global Hint Extern 1 (PreOrder (sil_star _)) => simple eapply @sil_star_preorder : typeclass_instances.

Lemma sil_star_step {E S} {Spp : PPoset S} {α : S -> convex_set (Tsil E S)} {s t} :
  α ⊢ s -ɛ-> t -> α ⊢ s -ɛ*-> t.
Proof.
  intros H. exact (sil_star_cons α s t t H (sil_star_nil α t)).
Qed.

Definition sil_plus {E} {Sα : Type} {Sα_po : PPoset Sα}
  (α : Sα -> convex_set (Tsil E Sα)) : Sα -> Sα -> Prop := 
  fun s s' => exists s_mid, α ⊢ s -ɛ-> s_mid /\ α ⊢ s_mid -ɛ*-> s'.

Local Instance sil_plus_trans {E S} {Spp : PPoset S} (α : S -> convex_set (Tsil E S)) :
  Transitive (sil_plus α).
Proof.
  intros s1 s2 s3 [m [H Hm]] [m' [H' Hm']].
  exists m. split; [exact H |].
  transitivity s2; [exact Hm | exact (sil_star_cons α s2 m' s3 H' Hm')].
Qed.
Global Hint Extern 1 (Transitive (sil_plus _)) => simple eapply @sil_plus_trans : typeclass_instances.

Notation "α ⊢ s -ɛ+-> t" := (sil_plus α s t)
  (at level 70, s at level 35, t at level 35) : tsil_scope.

Section DIVERGES.
  Context {E : Type} {S : Type} {Spp : PPoset S}.

  #[local] Obligation Tactic := idtac.

  Program Definition divergesF (α : S -> convex_set(Tsil E S)) : mon (S -> Prop) :=
    {| body R s :=  (α ⊢ s -↺-> ) \/ exists s', α ⊢ s -ɛ-> s' /\ R s' |}.
  Next Obligation. firstorder. Qed.

  Definition diverges (α : S -> convex_set(Tsil E S)) : S -> Prop := gfp (divergesF α).

  Definition diverges_unfold {α : S -> convex_set(Tsil E S)} {s} :
    diverges α s <-> ((α ⊢ s -↺-> ) \/ exists s', α ⊢ s -ɛ-> s' /\ diverges α s').
  Proof.
    split.
    - intro Hdiv. unfold diverges in Hdiv. apply (gfp_fp (divergesF α)) in Hdiv.
      exact Hdiv.
    - intro Hdiv. unfold diverges. apply (gfp_fp (divergesF α)).
      exact Hdiv.
  Qed.
End DIVERGES.

(** ** Simple Communicating Objects *)

(** The communicating object [sil_loop] consists of a single non-diverging
state [tt] and a silent-loop on it. *)
Definition sil_loop E : SilLTS E (lift unit eq) :=
  flat_lcoalg (fun s => {{-ɛ-> ↑s}}) (fun _ => True).