Require Import structures.DCPOSLs.

Require Import comobj.silent.SilLTS.
Require Import comobj.silent.VisLTS.
Require Import comobj.silent.Traces.

Local Open Scope set_scope.

Definition refines {E}
  {Sα : Type} `{DCPO Sα} `{!Finitary (R := lce (P := Sα))} 
  {Sβ : Type} `{DCPO Sβ} `{!Finitary (R := lce (P := Sβ))}      
  (α : SilLTS E Sα) (β : SilLTS E Sβ) :=
  traces (louden α) ⊆ traces (louden β).

Notation "α ⊒ β" := (refines α β) (at level 70, no associativity) : tsil_scope.
Notation "α ≡ β" := (traces (louden α) = traces (louden β)) (at level 70, no associativity) : tsil_scope.

Lemma refines_refl {E} {Sα : Type} `{DCPO Sα} `{!Finitary (R := lce (P := Sα))}  
  (α : SilLTS E Sα) : refines α α.
Proof.
  intros t Ht. exact Ht.
Qed.

Lemma refines_trans {E}
  {Sα : Type} `{DCPO Sα} `{!Finitary (R := lce (P := Sα))} 
  {Sβ : Type} `{DCPO Sβ} `{!Finitary (R := lce (P := Sβ))}
  {Sγ : Type} `{DCPO Sγ} `{!Finitary (R := lce (P := Sγ))}  
  (α : SilLTS E Sα) (β : SilLTS E Sβ) (γ : SilLTS E Sγ) : 
  refines α β -> refines β γ -> refines α γ.
Proof.
  intros Hab Hbc. unfold refines. 
  transitivity (traces (louden β)); assumption.
Qed.

Global Instance refines_preorder {E} {S : Type} `{DCPO S} `{!Finitary (R := lce (P := S))} :
  PreOrder (refines (E := E) (Sα := S) (Sβ := S)).
Proof.
  split.
  - intros α. apply refines_refl.
  - intros α β γ. apply refines_trans.
Qed.
