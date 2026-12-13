Require Import structures.DCPOSLs.

Require Import comobj.SilLTS.
Require Import comobj.VisLTS.
Require Import comobj.Traces.

Local Open Scope set_scope.

Definition refines {E}
  {Kα Sα : Type} `{DCPO Sα} `{!Finitary (R := lce (P := Sα))} 
  {Kβ Sβ : Type} `{DCPO Sβ} `{!Finitary (R := lce (P := Sβ))}      
  (α : SilLTS (Kα,E) Sα) (β : SilLTS (Kβ,E) Sβ) :=
  traces (louden α) ⊆ traces (louden β).

Notation "x ⊒ y" := (refines x y) (at level 70, no associativity).

Lemma refines_refl {E} {Kα Sα : Type} `{DCPO Sα} `{!Finitary (R := lce (P := Sα))}  
  (α : SilLTS (Kα,E) Sα) : refines α α.
Proof.
  intros t Ht. exact Ht.
Qed.

Lemma refines_trans {E}
  {Kα Sα : Type} `{DCPO Sα} `{!Finitary (R := lce (P := Sα))} 
  {Kβ Sβ : Type} `{DCPO Sβ} `{!Finitary (R := lce (P := Sβ))}
  {Kγ Sγ : Type} `{DCPO Sγ} `{!Finitary (R := lce (P := Sγ))}  
  (α : SilLTS (Kα,E) Sα) (β : SilLTS (Kβ,E) Sβ) (γ : SilLTS (Kγ,E) Sγ) : 
  refines α β -> refines β γ -> refines α γ.
Proof.
  intros Hab Hbc. unfold refines. 
  transitivity (traces (louden β)); assumption.
Qed.