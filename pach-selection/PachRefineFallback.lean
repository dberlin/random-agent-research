module

public import PachRefineMixture

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Finset Matrix Real
variable {d : ℕ} {κ : Fin d → Type*} [∀ i, Fintype (κ i)]
  {Q : ∀ i, κ i → Mat d} {y : ∀ i, κ i → Vec d} {L : ∀ i, κ i → ℝ} {δ : ℝ}

namespace Lists
variable (h : Lists Q y L δ)
include h

lemma atom (tiny : 10*δ^2 < 1) (i : Fin d) : Nonempty (κ i) := by
  by_contra empty
  have : IsEmpty (κ i) := ⟨fun j => empty ⟨j⟩⟩
  have := h.mass i
  rw [sum_of_isEmpty] at this
  linarith only [this,tiny]

lemma base_psd (i : Fin d) : (average Q L i).PosSemidef :=
  posSemidef_sum _ fun j _ => (h.psd i j).smul (h.nn i j)

lemma base_trace (i : Fin d) : (average Q L i).trace ≤ 1 := by
  simp only [average,trace_sum,trace_smul,smul_eq_mul]
  exact le_trans (sum_le_sum fun j _ => mul_le_of_le_one_right (h.nn i j) (h.tr i j)) (h.sub i)

lemma base_cover (tiny : 10*δ^2 < 1) (i : Fin d) : Cover (Q i) (average Q L i) := by
  obtain ⟨j⟩ := h.atom tiny i
  exact sublaw (h.nn i) (h.sub i) j (h.psd i j)

lemma base_lower (hd : 2 ≤ d) : exp (-(d:ℝ))*(1-1/(d:ℝ)^8)^d ≤ mixed (average Q L) := by
  have dim : (2:ℝ) ≤ d := by exact_mod_cast hd
  have big := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) dim 8
  have err : 1/(d:ℝ)^8 < 1 := (div_lt_one (by linarith only [big])).mpr (by linarith only [big])
  have eq : groupedDiagonal (pairedDet 0 (average Q L)) = momentPencil (average Q L) := by
    apply MvPolynomial.funext
    intro z
    rw [groupedDiagonal_eval,pairedDet_eval,momentPencil_eval]
    simp
  rw [mixed,← eq]
  have total : (d:ℝ)-1/(d:ℝ)^8 ≤ ∑ i, (average Q L i).trace := by linarith only [h.deficit]
  have cap := grouped_coefficient_lower_bound (pairedDet_groupedSlices 0 h.base_psd)
    (q := 1) (L := (1-1/(d:ℝ)^8)^d) zero_lt_one le_rfl (by
      intro z hz
      rw [pairedDet_eval]
      simpa using weighted_det_lower_bound h.base_psd h.iso h.base_trace total err hz)
  rwa [one_mul] at cap

omit h in
lemma fallback_price (hd : 2 ≤ d) {F : ℝ} (small : F < -(d:ℝ)) :
    exp (2*(F+0.4*d)) ≤ exp (-(d:ℝ))*(1-1/(d:ℝ)^8)^d := by
  have dim : (2:ℝ) ≤ d := by exact_mod_cast hd
  have big := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) dim 8
  have low : exp (-(1/5:ℝ)) ≤ 1-1/(d:ℝ)^8 := by
    have c : 1/(d:ℝ)^8 ≤ 1/6 := one_div_le_one_div_of_le (by norm_num) (by linarith only [big])
    rw [exp_neg,← one_div,div_le_iff₀ (exp_pos _),mul_comm]
    exact le_trans (by norm_num : (1:ℝ) ≤ (1/5+1)*(1-1/6))
      (mul_le_mul (add_one_le_exp _) (sub_le_sub_left c 1) (by norm_num) (exp_pos _).le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le low d) (exp_pos _).le)
  rw [← exp_nat_mul,← exp_add,exp_le_exp]
  linarith only [small]

theorem fallback (hd : 2 ≤ d) (tiny : 10*δ^2 < 1) {f : ℝ} (small : paidLog y δ f < -(d:ℝ))
    (l lam c C : ℝ) : Comparison Q y δ f l lam c C := by
  choose p nn mass dom using h.base_cover tiny
  refine ⟨p,⟨nn,mass⟩,?_⟩
  rw [ite_eq_right small.not_ge]
  exact (fallback_price hd small).trans ((h.base_lower hd).trans (mixed_mono h.base_psd dom))

end Lists
end PachSelection.Refine
