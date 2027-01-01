module

public import PromisePriceTensor

@[expose] public section
noncomputable section
namespace PartialComposition.PriceDensity
open Finset BinExtraction
open scoped Classical
variable {I : Type} [Fintype I] {D m : ℕ}

def noise (D : ℕ) (S : Finset ℕ) := ∑ j ∈ S, toll (topBin D-j)

lemma noise_bound (S : Finset ℕ) (inside : S ⊆ range (topBin D+1)) : noise D S ≤ 2/31 := by
  have inj : Set.InjOn (fun j => topBin D-j) S := by
    intro a ha b hb eq
    have x := mem_range.mp (inside ha)
    have y := mem_range.mp (inside hb)
    change topBin D - a = topBin D - b at eq
    omega
  have sub : S.image (fun j => topBin D-j) ⊆ range (topBin D+1) := by
    intro k hk
    obtain ⟨j,_,rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le ..))
  rw [noise,← sum_image inj]
  apply (sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => by unfold toll; positivity)).trans
  simp only [toll,pow_succ,← mul_sum,← sum_mul]
  have a := geom_sum_mul_neg (1/32:ℝ) (topBin D+1)
  linarith [show 0 ≤ (1/32:ℝ)^(topBin D+1) by positivity]

lemma cutoff_sum (m : ℕ) : (∑ j ∈ range (m+1), 2^j*(m-j)) + m + 2 = 2^(m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have shift (j : ℕ) : 2^(j+1)*(m+1-(j+1)) = 2*(2^j*(m-j)) := by
      rw [Nat.succ_sub_succ_eq_sub,pow_succ',mul_assoc]
    rw [sum_range_succ',pow_succ' 2 (m+1)]
    simp only [shift,← mul_sum,pow_zero,one_mul,Nat.sub_zero]
    omega

lemma population_sum (D : ℕ) (w : I → ℕ) :
    (∑ j ∈ range (topBin D+1), ∑ i : Band D w j, w i.val) = ∑ i, w i := by
  have bin (j : ℕ) : (∑ i : Band D w j, w i.val) = ∑ i, if bucket D (w i) = j then w i else 0 := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i => bucket D (w i) = j)
      (fun i => if bucket D (w i) = j then w i else 0)]
    have a (i : Band D w j) : (if bucket D (w i.val) = j then w i.val else 0) = w i.val :=
      ite_eq_left i.property
    have b (i : {i // ¬ bucket D (w i) = j}) : (if bucket D (w i.val) = j then w i.val else 0) = 0 :=
      ite_eq_right i.property
    simp only [a,b,sum_const_zero,add_zero]
  simp_rw [bin]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have h : bucket D (w i) ∈ range (topBin D+1) := mem_range.mpr (Nat.lt_succ_of_le (min_le_right ..))
  simp [h]

def funds (q D : ℕ) (w : I → ℕ) (S : Finset ℕ) := rate q*D + ∑ j ∈ S, extra q D w j

lemma funds_limit (w : I → ℕ) {q : ℕ} (hq : 0 < q) (dp : 0 < D) :
    funds q D w (range (topBin D+1)) ≤ charge * (12*q^3*D + ∑ i, w i) := by
  have low := Nat.pow_log_le_self 2 dp.ne'
  have cut : (∑ j ∈ range (topBin D+1), 2^j*(topBin D-j)) ≤ 4*D := by
    have h := cutoff_sum (topBin D)
    rw [pow_succ,topBin,pow_succ] at h
    unfold topBin
    omega
  have b : q^2 ≤ q^3 := Nat.pow_le_pow_right hq (by decide)
  unfold funds extra rate
  rw [← mul_sum,sum_add_distrib,population_sum]
  have shifted (j : ℕ) : q^2 * 2^j * (topBin D-j) = q^2 * (2^j * (topBin D-j)) :=
    Nat.mul_assoc _ _ _
  simp only [shifted,← mul_sum]
  calc
    _ ≤ 8*q^3*charge*D + charge * (q^3*(4*D) + ∑ i, w i) :=
      Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul b cut) le_rfl))
    _ = _ := by ring

end PartialComposition.PriceDensity
