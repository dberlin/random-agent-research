module

public import GapBudget

@[expose] public section
noncomputable section
namespace PureWords.Gap
open Classical

variable {F : Type*} [Field F] {I W : Type} {r : ℕ}

def Completes (T : I → I → W → W → F) (t : ℕ) :=
  ∃ (a b : Fin t → I → F) (c d : Fin t → W → F),
    ∀ i j, i ≠ j → ∀ u v, T i j u v = ∑ l, a l i * b l j * c l u * d l v

theorem Completes.border {T : I → I → W → W → F} {t : ℕ} (h : Completes T t) : BorderAt T t := by
  obtain ⟨a,b,c,d,eq⟩ := h
  exact border_of_words T a b c d eq

private theorem exists_words [Fintype I] [Fintype W] (T : I → I → W → W → F) :
    ∃ t, Completes T t := by
  let J := I × I × W
  let e := (Fintype.equivFin J).symm
  refine ⟨Fintype.card J,fun l i => if i = (e l).1 then 1 else 0,
    fun l j => if j = (e l).2.1 then 1 else 0,
    fun l u => if u = (e l).2.2 then 1 else 0,
    fun l v => T (e l).1 (e l).2.1 (e l).2.2 v,?_⟩
  intro i j _ u v
  let g (p : J) := (if i = p.1 then (1:F) else 0) * (if j = p.2.1 then 1 else 0) *
    (if u = p.2.2 then 1 else 0) * T p.1 p.2.1 p.2.2 v
  change T i j u v = ∑ l, g (e l)
  rw [Equiv.sum_comp e g]
  simp [J,Fintype.sum_prod_type,g,ite_mul]

theorem ranks (h : Result F r) :
    ∃ (I W : Type) (_ : Fintype I) (_ : Fintype W) (T : I → I → W → W → F) (b e : ℕ),
      IsLeast {s | CutBound T s} r ∧ IsLeast {s | BorderAt T s} b ∧
      IsLeast {s | Completes T s} e ∧ (r:ℝ)^(1+1/7000:ℝ) ≤ b ∧ b ≤ e := by
  obtain ⟨I,W,fi,fw,T,hc,he,hb,_⟩ := h
  have ce := exists_words T
  have be : ∃ s, BorderAt T s := ce.imp (fun _ h => h.border)
  exact ⟨I,W,fi,fw,T,Nat.find be,Nat.find ce,⟨hc,fun _ ht => he _ ht⟩,
    ⟨Nat.find_spec be,fun _ ht => Nat.find_min' be ht⟩,
    ⟨Nat.find_spec ce,fun _ ht => Nat.find_min' ce ht⟩,
    hb _ (Nat.find_spec be),Nat.find_min' be (Nat.find_spec ce).border⟩

end PureWords.Gap
end
