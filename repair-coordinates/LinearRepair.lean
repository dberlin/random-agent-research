import RepairGeneral

/-! A linear bound in the real log-inverse density, with no additive constant.
The nonzero case uses minimum distance to absorb both rounding and the
constant in the natural-number budget. -/
namespace Repair
open Finset
noncomputable section
open scoped Classical

variable {V U : Type} [AddCommGroup V] [Fintype V] [AddCommGroup U]

private theorem density_gap {F : V → U} {d : ℕ} (hf : Deg d F) (x : V) (hx : F x ≠ 0)
    {S : V → Prop} (hs : ∀ y, S y → F y = 0) {a : ℝ} (ha : 0 ≤ a) (hd : Dense S a) :
    1 ≤ (2:ℝ)^d * a := by
  have hv : 0 < vol V := by unfold vol; positivity
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hpow : 1 - a ≤ ((2:ℝ)^a)⁻¹ := by
    rw [Real.rpow_def_of_pos (by norm_num), ← Real.exp_neg]
    exact le_trans (by linarith [mul_le_mul_of_nonneg_right hlog ha])
      (Real.add_one_le_exp (-(Real.log 2 * a)))
  have hmass : (1-a) * vol V ≤ mass S := by
    apply le_trans (mul_le_mul_of_nonneg_right hpow hv.le)
    exact (inv_mul_le_iff₀ (by positivity : (0:ℝ) < 2^a)).mpr hd
  have hsplit : mass S + mass (fun y => F y ≠ 0) ≤ vol V := by
    unfold mass
    rw [← sum_add_distrib]
    calc
      _ ≤ ∑ _y : V, (1:ℝ) := by
        refine sum_le_sum fun y _ => ?_
        by_cases hy : S y
        · simp [wt,hy,hs y hy]
        · simp only [wt,hy,ite_false,zero_add]; split <;> norm_num
      _ = vol V := by simp [vol]
  have hc : mass (fun y => F y ≠ 0) ≤ a * vol V := by linarith
  have hh := (support_lower hf x hx).trans (mul_le_mul_of_nonneg_left hc (by positivity))
  rw [← mul_assoc] at hh
  exact le_of_mul_le_mul_right (by simpa only [one_mul] using hh : 1 * vol V ≤ _ * vol V) hv

/-- A polynomial supported on the zero fiber which meets *any* prescribed
subset of that fiber of density at least `2⁻ᵃ`. -/
theorem real_cert [Module 𝔽 U] [Fintype U] {d : ℕ} {F : V → U} (hf : Deg d F)
    (S : V → Prop) (a : ℝ) (ha : 0 ≤ a) (hs : ∀ x, S x → F x = 0) (hd : Dense S a) :
    ∃ (k : ℕ) (p : V → 𝔽), (k : ℝ) ≤ (coeff d : ℝ) * (1 + 2 * (2:ℝ)^d) * a ∧
      Deg k p ∧ (∃ x, S x ∧ p x ≠ 0) ∧ ∀ x, p x ≠ 0 → F x = 0 := by
  by_cases h : ∀ x, F x = 0
  · have hn : ∃ x, S x := by
      by_contra! hempty
      have hv : 0 < vol V := by unfold vol; positivity
      exact hv.not_ge (by simpa [Dense,mass,wt,hempty] using hd)
    obtain ⟨x,hx⟩ := hn
    exact ⟨0,_,by simp only [Nat.cast_zero]; positivity,deg_const _ (1:𝔽),
      ⟨x,hx,one_ne_zero⟩,fun y _ => h y⟩
  obtain ⟨x,hx⟩ := not_forall.mp h
  have hgap := density_gap hf x hx hs ha hd
  have hm : 0 ≤ mass S := sum_nonneg fun _ _ => by unfold wt; split <;> norm_num
  have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (Nat.le_ceil a)
  rw [Real.rpow_natCast] at hh
  obtain ⟨p,hp,hit,sub⟩ := all_cert hf S ⌈a⌉₊ hs (le_trans hd (mul_le_mul_of_nonneg_right hh hm))
  refine ⟨_,p,?_,hp,hit,sub⟩
  calc
    _ ≤ (coeff d : ℝ) * ((⌈a⌉₊ : ℝ)+1) := by exact_mod_cast budget_bound d ⌈a⌉₊
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [Nat.ceil_lt_add_one ha]

/-- One set of repair positions works for every assignment of the other bits. -/
theorem fixed_repair [Module 𝔽 U] [Fintype U] {n d : ℕ} {F : (Fin n → 𝔽) → U}
    (hf : Deg d F) (a : ℝ) (ha : 0 ≤ a) (hd : Dense (fun x => F x = 0) a) :
    Repairs (fun x => F x = 0) ((coeff d : ℝ) * (1 + 2 * (2:ℝ)^d) * a) := by
  obtain ⟨_,p,hk,hp,⟨x,_,hx⟩,sub⟩ := real_cert hf _ a ha (fun _ h => h) hd
  obtain ⟨I,hI,fix⟩ := repairs_of_deg hp ⟨x,hx⟩
  refine ⟨I,hI.trans hk,fun z => ?_⟩
  obtain ⟨y,hy,he⟩ := fix z
  exact ⟨y,sub y hy,he⟩

#print axioms real_cert
#print axioms fixed_repair
end
end Repair
