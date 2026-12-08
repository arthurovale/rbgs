Require Import interfaces.Category.
Require Import interfaces.Functor.

Require Import Stdlib.Logic.FunctionalExtensionality.

Require Import structures.Posets.

(** * The Exception Monad *)

(** ** Definition *)
Inductive Exc K L := ev (l : L) | ex (e : K).

Arguments ev {K L} l.
Arguments ex {K L} e.

(** ** Functorial Action *)

(** *** On Exceptions *)

Definition ex_fmap {K K' L} (f : K -> K') : Exc K L -> Exc K' L :=
  fun exc => 
    match exc with
    | ev l => ev l
    | ex e => ex (f e)
    end.

Lemma ex_fmap_id {K L} : ex_fmap id = @id (Exc K L).
Proof.
  apply functional_extensionality.
  intros exc. destruct exc; reflexivity.
Qed.

Lemma ex_fmap_compose {K K' K'' L} (g : K' -> K'') (f : K -> K')  : 
  ex_fmap (L := L) (f ;; g)  = ex_fmap f ;; ex_fmap g.
Proof.
  apply functional_extensionality. intros exc. destruct exc; reflexivity.
Qed.

(** *** On Events*)

Definition ev_fmap {K L L'} (f : L -> L') : Exc K L -> Exc K L' :=
  fun exc =>
    match exc with
    | ev l => ev (f l)
    | ex e => ex e
    end.

Lemma ev_fmap_id {K L} : ev_fmap id = @id (Exc K L).
Proof.
  apply functional_extensionality.
  intros exc. destruct exc; reflexivity.
Qed.

Lemma ev_fmap_compose {K L L' L''} (g : L' -> L'') (f : L -> L')  : 
  ev_fmap (K := K) (f ;; g)  = ev_fmap f ;; ev_fmap g.
Proof.
  apply functional_extensionality. intros exc. destruct exc; reflexivity.
Qed.

(** ** Monad Structure for fixed K *)

Definition exc_ext {K A B} (f : A -> Exc K B) (exc : Exc K A) : Exc K B :=
  match exc with
  | ev a => f a
  | ex k => ex k
  end.

Definition exc_kl_compose {K A B C} (g : B -> Exc K C) (f : A -> Exc K B) : A -> Exc K C :=
  f ;; exc_ext g.

Definition exc_kl_emb {K A B} (f : A -> B) : A -> Exc K B :=
  f ;; ev.

Lemma exc_monad_runital {K A B} (f : A -> Exc K B) :
  f = ev ;; exc_ext f.
Proof.
  reflexivity.
Qed.

Lemma exc_monad_lunital {K A} :
  exc_ext ev = @id (Exc K A).
Proof.
  apply functional_extensionality. intros exc. destruct exc; reflexivity.
Qed.

Lemma exc_monad_assoc {K A B C} (g : B -> Exc K C) (f : A -> Exc K B) :
  exc_ext (f ;; exc_ext g) = exc_ext f ;; exc_ext g.
Proof.
  apply functional_extensionality. intros exc. destruct exc; reflexivity.
Qed.

Lemma exc_kl_compose_id_left {K A B} (f : A -> Exc K B) :
  exc_kl_compose ev f = f.
Proof.
  unfold exc_kl_compose. rewrite exc_monad_lunital. reflexivity.
Qed.

Lemma exc_kl_compose_id_right {K A B} (g : A -> Exc K B) :
  exc_kl_compose g ev = g.
Proof.
  unfold exc_kl_compose. rewrite <- (exc_monad_runital g). reflexivity.
Qed.

Lemma exc_kl_compose_assoc {K A B C D}
    (h : C -> Exc K D) (g : B -> Exc K C) (f : A -> Exc K B) :
  exc_kl_compose h (exc_kl_compose g f) = exc_kl_compose (exc_kl_compose h g) f.
Proof.
  unfold exc_kl_compose. rewrite exc_monad_assoc. reflexivity.
Qed.

Lemma ex_fmap_ev {K K' L} (k : K -> K') :
  ev ;; ex_fmap k = @ev K' L.
Proof.
  reflexivity.
Qed.

Lemma ex_fmap_ext {K K' A B} (k : K -> K') (f : A -> Exc K B) :
  exc_ext f ;; ex_fmap k = ex_fmap k ;; exc_ext (f ;; ex_fmap k).
Proof.
  apply functional_extensionality. intros exc. destruct exc; reflexivity.
Qed.

Definition graded_exc_ext {A B} (mor : (fst A -> fst B) * (snd A -> Exc (option (fst B)) (snd B))) : 
  Exc (option (fst A)) (snd A) -> Exc (option (fst B)) (snd B) :=
  ex_fmap (option_map (fst mor)) ;; exc_ext (snd mor).

Module ExcBase <: Category.

  Definition t : Type := Type * Type.

  Definition m : t -> t -> Type := 
    fun A => fun B =>  
    ((fst A -> fst B) * (snd A -> Exc (option (fst B)) (snd B)))%type.

  Definition id (A : t) : m A A := (id, ev).

  Definition compose {A B C} (g : m B C) (f : m A B) : m A C :=
    (fst f ;; fst g, snd f ;; graded_exc_ext g).

  Lemma graded_exc_ext_id A : graded_exc_ext (id A) = fun x => x.
  Proof.
    apply functional_extensionality. intros [l | [k |]]; reflexivity.
  Qed.

  Lemma graded_exc_ext_compose {A B C} (g : m B C) (f : m A B) :
    graded_exc_ext (compose g f) = graded_exc_ext f ;; graded_exc_ext g.
  Proof.
    apply functional_extensionality. intros [l | [k |]]; reflexivity.
  Qed.

  Proposition compose_id_left {A B} (f : m A B) :
    compose (id B) f = f.
  Proof.
    destruct f. unfold compose. rewrite graded_exc_ext_id. reflexivity.
  Qed.

  Proposition compose_id_right {A B} (f : m A B) :
    compose f (id A) = f.
  Proof.
    destruct f. reflexivity.
  Qed.

  Proposition compose_assoc {A B C D} (f : m A B) (g : m B C) (h : m C D) :
    compose (compose h g) f = compose h (compose g f).
  Proof.
    unfold compose at 1 3. rewrite graded_exc_ext_compose. reflexivity.
  Qed.

  Include CategoryTheory.
End ExcBase.

Module ExcExt <: FaithfulFunctor ExcBase SET.

  Definition omap (A : ExcBase.t) : SET.t := Exc (option (fst A)) (snd A).

  Definition fmap {A B} (f : ExcBase.m A B) : SET.m (omap A) (omap B) :=
    graded_exc_ext f.

  Proposition fmap_id A :
    fmap (ExcBase.id A) = SET.id (omap A).
  Proof.
    apply ExcBase.graded_exc_ext_id.
  Qed.

  Proposition fmap_compose {A B C} (g : ExcBase.m B C) (f : ExcBase.m A B) :
    fmap (ExcBase.compose g f) = SET.compose (fmap g) (fmap f).
  Proof.
    apply ExcBase.graded_exc_ext_compose.
  Qed.

  Include FunctorTheory ExcBase SET.

  Proposition faithful {A B} (f g : ExcBase.m A B) :
    fmap f = fmap g -> f = g.
  Proof.
    destruct f as [f1 f2], g as [g1 g2]. intros H. f_equal.
    - apply functional_extensionality. intros k.
      apply (f_equal (fun h => h (ex (Some k)))) in H.
      injection H as H. exact H.
    - apply functional_extensionality. intros l.
      apply (f_equal (fun h => h (ev l))) in H.
      exact H.
  Qed.

  Proposition fmap_ev_eq {A B} (f : ExcBase.m A B) (l : snd A) :
    fmap f (ev l) = snd f l.
  Proof.
    reflexivity.
  Qed.
End ExcExt.

Module PSET := Prod SET SET.

Module ExcEmb <: Functor PSET ExcBase.

  Definition omap (A : PSET.t) : ExcBase.t := (PSET.tfst A, PSET.tsnd A).

  Definition fmap {A B} (f : PSET.m A B) : ExcBase.m (omap A) (omap B) :=
    (PSET.mfst f, PSET.msnd f ;; ev).

  Proposition fmap_id A :
    fmap (PSET.id A) = ExcBase.id (omap A).
  Proof.
    reflexivity.
  Qed.

  Proposition fmap_compose {A B C} (g : PSET.m B C) (f : PSET.m A B) :
    fmap (PSET.compose g f) = ExcBase.compose (fmap g) (fmap f).
  Proof.
    reflexivity.
  Qed.

  Include FunctorTheory PSET ExcBase.
End ExcEmb.
