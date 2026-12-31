module

public import ToeplitzTransfer

@[expose] public section
namespace PartialComposition.Isolation.Toeplitz
open Finset
variable {M m : ℕ}

def digits (m : ℕ) : Word m ≃ Cube (Fin m) := Equiv.arrowCongr (Equiv.refl _) finTwoEquiv

def scaleCode (m : ℕ) : Fin m ↪ Cube (Fin m) where
  toFun j i := decide (j=i)
  inj' := by
    intro i j eq
    have h := congrFun eq j
    simpa using h

abbrev width (m : ℕ) := m+(2*m+(m+m))

def pack (m : ℕ) : Input m ↪ Cube (Fin (width m)) where
  toFun s := Fin.appendEquiv _ _ (scaleCode m s.1,Fin.appendEquiv _ _
    (digits _ s.2.1.1,Fin.appendEquiv _ _ (digits m s.2.1.2,s.2.2)))
  inj' := by
    rintro ⟨i,⟨a,b⟩,c⟩ ⟨j,⟨u,v⟩,z⟩ eq
    have e := Prod.mk.inj ((Fin.appendEquiv _ _).injective eq)
    have f := Prod.mk.inj ((Fin.appendEquiv _ _).injective e.2)
    have g := Prod.mk.inj ((Fin.appendEquiv _ _).injective f.2)
    exact Prod.ext ((scaleCode m).injective e.1)
      (Prod.ext (Prod.ext ((digits (2*m)).injective f.1) ((digits m).injective g.1)) g.2)

def names (h : M ≤ 2^m) : Fin M ↪ Word m :=
  (Fin.castLEEmb h).trans (order m).symm.toEmbedding

def support (h : M ≤ 2^m) : Fin M ↪ Finset (Fin m) where
  toFun i := univ.filter fun j => digits m (names h i) j = true
  inj' := by
    intro i j eq
    apply (names h).injective
    apply (digits m).injective
    funext k
    have mem := Set.ext_iff.mp (congrArg (fun S : Finset (Fin m) => (S : Set (Fin m))) eq) k
    simpa using mem

lemma fit (M : ℕ) : M ≤ 2^levels M := by
  have h : 2*M ≤ 2^levels M := Nat.le_pow_clog (by decide) _
  omega

lemma five (m : ℕ) : width m = 5*m := by unfold width; omega

end PartialComposition.Isolation.Toeplitz
