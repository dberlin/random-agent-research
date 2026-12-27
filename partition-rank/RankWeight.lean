module

public import RankRefine
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section
noncomputable section
namespace PartitionRank.Weight
open Classical Finset

variable {k : ℕ} {F X : Type*} [Field F] [Fintype X]

abbrev Table (k : ℕ) (X F : Type*) := X → (Fin k → X) → F

def value (T : Table k X F) (z : Fin k → X → F) (a : X) :=
  ∑ y, T a y * ∏ i, z i (y i)

def active (T : Table k X F) (z : Fin k → X → F) (I : Set X) :=
  univ.filter fun a => a ∈ I ∧ value T z a ≠ 0

theorem active_iff {T : Table k X F} {z : Fin k → X → F} {I : Set X} {a : X} :
    a ∈ active T z I ↔ a ∈ I ∧ value T z a ≠ 0 := by simp [active]

section Line
open Polynomial

def line (T : Table k X F) (a z : Fin k → X → F) (b : X) : Polynomial F :=
  ∑ y, C (T b y) * ∏ i, (C (z i (y i)) * Polynomial.X + C (a i (y i)))

theorem evaluate (T : Table k X F) (a z : Fin k → X → F) (b : X) (t : F) :
    (line T a z b).eval t = value T (fun i x => t * z i x + a i x) b := by
  simp only [line,value,eval_finsetSum,eval_mul,eval_prod,eval_add,eval_X,eval_C]
  simp only [mul_comm t]

private theorem linear_deg (a z : F) : (C z * Polynomial.X + C a).natDegree ≤ 1 :=
  natDegree_add_le _ _ |>.trans (max_le ((natDegree_mul_le).trans (by simp)) (by simp))

theorem line_degree (T : Table k X F) (a z : Fin k → X → F) (b : X) :
    (line T a z b).natDegree ≤ k := by
  apply natDegree_sum_le_of_forall_le
  intro y _
  apply natDegree_mul_le.trans
  rw [natDegree_C,zero_add]
  apply (natDegree_prod_le _ _).trans
  simpa using sum_le_sum (s := univ) (fun i _ => linear_deg (a i (y i)) (z i (y i)))

theorem top (T : Table k X F) (a z : Fin k → X → F) (b : X) :
    (line T a z b).coeff k = value T z b := by
  rw [line,finsetSum_coeff]
  apply sum_congr rfl
  intro y _
  have eq := coeff_prod_of_natDegree_le univ
    (fun i => C (z i (y i)) * Polynomial.X + C (a i (y i))) 1
    (fun _ _ => linear_deg _ _)
  rw [coeff_C_mul]
  congr 1
  simpa [coeff_add,coeff_C_mul,coeff_C] using eq

omit [Fintype X] in
theorem count [Fintype F] (R : Finset X) (f : X → Polynomial F) (m : ℕ)
    (degree : ∀ a ∈ R, (f a).natDegree ≤ k) (ne : ∀ a ∈ R, f a ≠ 0)
    (bound : ∀ t, (R.filter fun a => (f a).eval t ≠ 0).card ≤ m) :
    R.card * (Fintype.card F - k) ≤ Fintype.card F * m := by
  have rows (a : X) (ha : a ∈ R) :
      Fintype.card F - k ≤ ∑ t : F, if (f a).eval t ≠ 0 then 1 else (0:ℕ) := by
    let s := univ.filter fun t : F => (f a).eval t = 0
    have small : s.card ≤ k := by
      apply le_trans _ (degree a ha)
      apply card_le_degree_of_subset_roots
      intro t ht
      exact (mem_roots (ne a ha)).mpr (mem_filter.mp ht).2
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
    simp only [Ne]
    have eq := card_filter_add_card_filter_not (s := (univ : Finset F))
      (fun t => (f a).eval t = 0)
    rw [card_univ] at eq
    change s.card + _ = _ at eq
    omega
  calc
    _ = ∑ _a ∈ R, (Fintype.card F - k) := by simp
    _ ≤ ∑ a ∈ R, ∑ t : F, if (f a).eval t ≠ 0 then 1 else (0:ℕ) := sum_le_sum rows
    _ = ∑ t : F, (R.filter fun a => (f a).eval t ≠ 0).card := by
      rw [sum_comm]
      apply sum_congr rfl
      intro t _
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
    _ ≤ ∑ _t : F, m := sum_le_sum fun t _ => bound t
    _ = _ := by simp

end Line

/-- If the old witnesses already attain the global weight bound, then a
whole line through the center can acquire only a small new support. -/
theorem new_support [Fintype F] (T : Table k X F) (a z : Fin k → X → F) (I J : Set X)
    (dis : Disjoint I J) (lower : k ≤ Fintype.card F)
    (bound : ∀ t : F, (active T (fun i x => t * z i x + a i x) (I ∪ J)).card ≤
      (active T a I).card) :
    (active T z J).card * (Fintype.card F - k) ≤ k * (active T a I).card := by
  let R := active T a I ∪ active T z J
  have ne (b : X) (hb : b ∈ R) : line T a z b ≠ 0 := by
    intro h
    rcases mem_union.mp hb with ha|hz
    · apply (active_iff.mp ha).2
      simpa [h] using (evaluate T a z b 0).symm
    · apply (active_iff.mp hz).2
      rw [← top T a z,h]; simp
  have c := count R (line T a z) _ (fun b _ => line_degree T a z b) ne (fun t => by
    apply (card_le_card _).trans (bound t)
    intro b hb
    obtain ⟨hb,nz⟩ := mem_filter.mp hb
    rw [evaluate] at nz
    refine active_iff.mpr ⟨?_,nz⟩
    rcases mem_union.mp hb with ha|hz
    · exact Or.inl (active_iff.mp ha).1
    · exact Or.inr (active_iff.mp hz).1)
  have h : Disjoint (active T a I) (active T z J) := disjoint_left.mpr
    fun _ h g => Set.disjoint_left.mp dis (active_iff.mp h).1 (active_iff.mp g).1
  unfold R at c
  rw [card_union_of_disjoint h,add_mul] at c
  have eq : Fintype.card F * (active T a I).card =
      (active T a I).card * (Fintype.card F-k) + k * (active T a I).card := by
    rw [mul_comm _ (Fintype.card F-k),← add_mul,Nat.sub_add_cancel lower]
  rw [eq] at c
  exact Nat.le_of_add_le_add_left c

end PartitionRank.Weight
end
