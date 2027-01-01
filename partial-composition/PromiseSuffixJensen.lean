module

public import PromiseSuffixSchwarz

@[expose] public section
noncomputable section
namespace PartialComposition.Suffix
open Finset
open scoped Classical ComplexConjugate
variable {F : ℂ → ℂ} {p z : ℂ}

lemma strip_order (h : Schur F) (hp : 0 < p.im) (zero : F p = 0) (hz : 0 < z.im) :
    analyticOrderAt F z = analyticOrderAt (· - p) z + analyticOrderAt (stripZero p F) z := by
  have split : F = fun w => (w-p) * dslope F p w :=
    funext fun w => (sub_smul_dslope_of_zero zero w).symm
  have ds := (h.analytic z hz).dslope p
  have a : AnalyticAt ℂ (· - p) z := by fun_prop
  have b : AnalyticAt ℂ (· - conj p) z := by fun_prop
  have ident : analyticOrderAt (stripZero p F) z = analyticOrderAt (dslope F p) z := by
    unfold stripZero
    rw [analyticOrderAt_fun_mul b ds,analyticOrderAt_id_sub_const_of_ne (sub_ne_zero.mp (disk_den hp hz)),zero_add]
  rw [ident,← analyticOrderAt_fun_mul a ds]
  exact congrArg (fun f => analyticOrderAt f z) split

lemma strip_power (k : ℕ) (h : Schur F) (hp : 0 < p.im) (order : k ≤ analyticOrderAt F p) :
    ∃ G, Schur G ∧ (∀ z : ℂ, 0 < z.im → F z = factorDisk p z ^ k * G z) ∧
      ∀ z : ℂ, 0 < z.im → z ≠ p → analyticOrderAt F z = analyticOrderAt G z := by
  induction k generalizing F with
  | zero => exact ⟨F,h,fun _ _ => by rw [pow_zero,one_mul],fun _ _ _ => rfl⟩
  | succ k ih =>
    have zero := apply_eq_zero_of_analyticOrderAt_ne_zero
      ((show (0:ℕ∞) < (↑(k+1:ℕ):ℕ∞) by positivity).trans_le order).ne'
    have hs := strip_schur h hp zero
    rw [strip_order h hp zero hp,analyticOrderAt_id_sub_const_self,Nat.cast_add,Nat.cast_one,
      add_comm (1:ℕ∞)] at order
    obtain ⟨G,hg,eq,other⟩ := ih hs ((ENat.add_le_add_iff_right ENat.one_ne_top).mp order)
    refine ⟨G,hg,?_,?_⟩
    · intro z hz
      rw [split_zero zero hp hz,eq z hz,pow_succ',mul_assoc]
    intro z hz ne
    rw [strip_order h hp zero hz,analyticOrderAt_id_sub_const_of_ne ne,zero_add,other z hz ne]

lemma factor_cost (hp : 0 < p.im) (small : ‖p‖ ≤ 1) :
    ‖factorDisk p Complex.I‖ ≤ Real.exp (-(p.im/2)) := by
  let b := ‖Complex.I - conj p‖
  let a := ‖Complex.I - p‖
  have pos : 0 < b := norm_pos_iff.mpr (disk_den hp (by simp : 0 < Complex.I.im))
  have cap : b ≤ 2 := (norm_sub_le _ _).trans (by simpa using (show (1:ℝ)+‖p‖ ≤ 2 by linarith))
  have gap : b^2-a^2 = 4*p.im := by simpa only [Complex.I_im,mul_one] using norm_gap p Complex.I
  have diff : 4*p.im ≤ 2*b*(b-a) := by nlinarith only [gap,sq_nonneg (b-a)]
  have aux : p.im*b^2 ≤ 4*p.im := by
    nlinarith only [mul_le_mul_of_nonneg_left (show b^2 ≤ 4 by nlinarith) hp.le]
  have key : a/b ≤ 1 - p.im/2 := by
    rw [div_le_iff₀ pos]
    apply (mul_le_mul_iff_right₀ pos).mp
    nlinarith only [aux,diff]
  exact (show ‖factorDisk p Complex.I‖ = a/b from norm_div _ _).le.trans
    (key.trans (Real.one_sub_le_exp_neg _))

/-- A finite Jensen bound, counting multiplicities. No regularity at the
boundary (including the real poles) is assumed. -/
theorem half_plane_zeros {α : Type} (s : Finset α) (x : α → ℂ) (k : α → ℕ)
    (inj : Set.InjOn x ↑s) (inside : ∀ i ∈ s, 0 < (x i).im ∧ ‖x i‖ ≤ 1)
    (h : Schur F) (order : ∀ i ∈ s, k i ≤ analyticOrderAt F (x i)) :
    ‖F Complex.I‖ ≤ Real.exp (-(∑ i ∈ s, (k i:ℝ)*(x i).im)/2) := by
  induction s using Finset.induction_on generalizing F with
  | empty => simpa using h.unit Complex.I (by simp)
  | @insert i s hi ih =>
    have member := mem_insert_self i s
    have sub := subset_insert i s
    obtain ⟨hp,sm⟩ := inside i member
    obtain ⟨G,hg,eq,away⟩ := strip_power (k i) h hp (order i member)
    have rest := ih (inj.mono (fun _ hj => sub hj)) (fun j hj => inside _ (sub hj)) hg
      (fun j hj => by
        have ne : x j ≠ x i := fun e => hi ((inj (sub hj) member e) ▸ hj)
        rw [← away _ (inside _ (sub hj)).1 ne]
        exact order _ (sub hj))
    rw [eq Complex.I (by simp),norm_mul,norm_pow,sum_insert hi]
    apply (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (factor_cost hp sm) (k i)) rest
      (norm_nonneg _) (by positivity)).trans
    rw [← Real.exp_nat_mul,← Real.exp_add]
    exact le_of_eq (congrArg Real.exp (by ring))

end PartialComposition.Suffix
