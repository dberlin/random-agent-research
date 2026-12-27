module

public import RankKernel
public import RankInterpolate
public import RankAffine

@[expose] public section
noncomputable section
namespace PartitionRank.Chart
open Classical Finset MvPolynomial

structure System (k : ℕ) (J X F : Type*) where
  s : J → Finset (Fin k)
  nonempty : ∀ j, (s j).Nonempty
  a : J → (Fin k → X) → F

namespace System
variable {k : ℕ} {J X F R : Type*} [Field F] [Fintype X] [CommRing R]
variable (E : System k J X F)

def last (j : J) := (E.s j).max' (E.nonempty j)

omit [Field F] [Fintype X] in
theorem mem (j : J) : E.last j ∈ E.s j := max'_mem _ _

def M (φ : F →+* R) (z : Fin k → X → R) (i : Fin k) (j : J) (x : X) :=
  if E.last j = i then ∑ y, if y i = x then
    φ (E.a j y) * ∏ t ∈ (E.s j).erase i, z t (y t) else 0 else 0

def Solves (φ : F →+* R) (z : Fin k → X → R) :=
  ∀ j, ∑ y, φ (E.a j y) * ∏ i ∈ E.s j, z i (y i) = 0

theorem causal (φ : F →+* R) {z w : Fin k → X → R} (i : Fin k)
    (h : ∀ l, l < i → z l = w l) : E.M φ z i = E.M φ w i := by
  funext j x
  unfold M
  split
  next e =>
    apply sum_congr rfl
    intro y _
    split
    · congr 1
      apply prod_congr rfl
      intro t ht
      obtain ⟨ne,ht⟩ := mem_erase.mp ht
      have le : t ≤ i := e ▸ (show t ≤ E.last j from le_max' _ _ ht)
      rw [h t (lt_of_le_of_ne le ne)]
    · rfl
  next => rfl

theorem linearize (φ : F →+* R) (z : Fin k → X → R) (j : J) (i : Fin k) (hi : i ∈ E.s j) :
    (∑ x : X, (∑ y, if y i = x then
      φ (E.a j y) * ∏ t ∈ (E.s j).erase i, z t (y t) else 0) * z i x) =
      ∑ y, φ (E.a j y) * ∏ t ∈ E.s j, z t (y t) := by
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [← prod_erase_mul _ _ hi]
  simp [ite_mul,mul_assoc]

theorem solves_iff (φ : F →+* R) (z : Fin k → X → R) : E.Solves φ z ↔
    ∀ i j, ∑ x, E.M φ z i j x * z i x = 0 := by
  constructor
  · intro h i j
    by_cases e : E.last j = i
    · simp only [M,e,↓reduceIte]
      exact (E.linearize φ z j i (e ▸ E.mem j)).trans (h j)
    · simp [M,e]
  · intro h j
    rw [← E.linearize φ z j _ (E.mem j)]
    simpa only [M,↓reduceIte] using h (E.last j) j

theorem natural {S : Type*} [CommRing S] (φ : F →+* R) (z : Fin k → X → R)
    (ψ : R →+* S) (i : Fin k) (j : J) (x : X) :
    ψ (E.M φ z i j x) = E.M (ψ.comp φ) (fun l y => ψ (z l y)) i j x := by
  simp only [M,apply_ite ψ,map_sum,map_mul,map_prod,map_zero,RingHom.comp_apply]

def row (z : Fin k → X → F) (i : Fin k) (j : J) : (X → F) →ₗ[F] F where
  toFun w := ∑ y, E.a j y * (∏ t ∈ (E.s j).erase i, z t (y t)) * w (y i)
  map_add' p q := by simp [mul_add,sum_add_distrib]
  map_smul' c p := by simp [mul_sum,mul_left_comm]

theorem change_row (z : Fin k → X → F) (i : Fin k) (j : J) (w : X → F) (hi : i ∈ E.s j) :
    E.row z i j w =
      ∑ y, E.a j y * ∏ t ∈ E.s j, Function.update z i w t (y t) := by
  change (∑ y, E.a j y * (∏ t ∈ (E.s j).erase i, z t (y t)) * w (y i)) = _
  apply sum_congr rfl
  intro y _
  rw [← prod_erase_mul _ _ hi,Function.update_self,mul_assoc]
  congr 2
  apply prod_congr rfl
  intro t ht
  rw [Function.update_of_ne (mem_erase.mp ht).1]

theorem kernel [Fintype J] (z : Fin k → X → F) (i : Fin k) (hz : E.Solves (RingHom.id F) z) :
    (∀ j ∈ univ.filter (fun j => i ∈ E.s j), E.row z i j (z i) = 0) ∧
      ∀ w, (∀ j ∈ univ.filter (fun j => i ∈ E.s j), E.row z i j w = 0) →
        E.Solves (RingHom.id F) (Function.update z i w) := by
  constructor
  · intro j hj
    rw [E.change_row _ _ _ _ (mem_filter.mp hj).2,Function.update_eq_self]
    exact hz j
  · intro w hw j
    by_cases h : i ∈ E.s j
    · exact (E.change_row _ _ _ _ h).symm.trans (hw j (mem_filter.mpr ⟨mem_univ _,h⟩))
    · refine Eq.trans ?_ (hz j)
      apply sum_congr rfl
      intro y _
      congr 1
      apply prod_congr rfl
      intro t ht
      rw [Function.update_of_ne (show t ≠ i by rintro rfl; exact h ht)]

end System
end PartitionRank.Chart
end
