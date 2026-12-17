import Window

noncomputable section
namespace ResidueMatching
open Finset Real
variable {n X Q : ℕ} {w : ℕ → ℝ}

def hit (d x : ℕ) : ℝ := if d ∣ x then 1 else 0

def AP (X : ℕ) (w : ℕ → ℝ) (z : ℂ) (d : ℕ) :=
  moment X (fun x => (w x:ℂ) * hit d x) z

lemma sum_power {z : ℂ} {d : ℕ} (hz : z^d = 1) :
    ∑ j ∈ range d, z^j = if z = 1 then (d:ℂ) else 0 := by
  split
  · subst z; simp
  rename_i h
  exact (mul_eq_zero.mp (show (∑ j ∈ range d, z^j)*(z-1) = 0 by
    rw [geom_sum_mul, hz, sub_self])).resolve_right (sub_ne_zero.mpr h)

lemma root_power {d : ℕ} (hd : 0 < d) (i : ℕ) : (root d ^ i)^d = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, (primitive hd).pow_eq_one, one_pow]

lemma orthogonal {d : ℕ} (hd : 0 < d) (a x : ℕ) :
    ∑ j ∈ range d, ((root d ^ j)^a)⁻¹ * (root d ^ j)^x =
      if x % d = a % d then (d:ℂ) else 0 := by
  have h0 := (primitive hd).pow_eq_one
  have hne := pow_ne_zero a ((primitive hd).ne_zero hd.ne')
  have he : (root d ^ a)⁻¹ * root d ^ x = 1 ↔ x % d = a % d := by
    rw [inv_mul_eq_one₀ hne, pow_eq_pow_mod a h0, pow_eq_pow_mod x h0]
    exact ⟨fun h => ((primitive hd).pow_inj (Nat.mod_lt a hd) (Nat.mod_lt x hd) h).symm,
      fun h => by rw [h]⟩
  have hz : ((root d ^ a)⁻¹ * root d ^ x)^d = 1 := by
    rw [mul_pow, inv_pow, root_power hd, root_power hd, inv_one, mul_one]
  simp only [← he]
  rw [← sum_power hz]
  exact sum_congr rfl fun j _ => by rw [mul_pow, inv_pow, pow_right_comm _ a, pow_right_comm _ x]

lemma residue_of_moments (f : ℕ → ℂ)
    (h : ∀ i : F Q, moment X f i = ∑ x ∈ segment X, (i:ℂ)^x)
    {d : ℕ} (hd : 0 < d) (hdq : d ≤ Q) (a : ℕ) :
    ∑ x ∈ (segment X).filter (fun x => x % d = a % d), (f x).re =
      ((segment X).filter (fun x => x % d = a % d)).card := by
  let t := (segment X).filter (fun x => x % d = a % d)
  have he : (d:ℂ) * (∑ x ∈ t, f x) = (d:ℂ) * t.card := by
    calc
      _ = ∑ j ∈ range d, ((root d ^ j)^a)⁻¹ * moment X f (root d ^ j) := by
        simp only [moment,mul_sum, ← mul_assoc]
        rw [sum_comm]
        simp_rw [← sum_mul, orthogonal hd]
        simp [t, sum_filter, ite_mul]
      _ = ∑ j ∈ range d, ((root d ^ j)^a)⁻¹ * ∑ x ∈ segment X, (root d ^ j)^x := by
        exact sum_congr rfl fun j _ => congrArg _ (h ⟨_,inF hd hdq (root_power hd j)⟩)
      _ = _ := by
        simp only [mul_sum]; rw [sum_comm]; simp_rw [orthogonal hd]
        simp [t, ← sum_filter, mul_comm]
  have h' := congrArg Complex.re (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hd.ne' : (d:ℂ) ≠ 0) he)
  simpa [Complex.re_sum, t] using h'

lemma expand_AP (z : ℂ) {d : ℕ} (hd : 0 < d) :
    (d:ℂ) * AP X w z d = ∑ j ∈ range d, moment X (liftR w) (z * root d ^ j) := by
  have he (x : ℕ) : ∑ j ∈ range d, (root d ^ j)^x = (d:ℂ) * hit d x := by
    simp_rw [pow_right_comm (root d) _ x, sum_power (root_power hd x),
      (primitive hd).pow_eq_one_iff_dvd]
    by_cases h : d ∣ x <;> simp [hit,h]
  rw [AP,moment,mul_sum]
  unfold moment; rw [sum_comm]
  apply sum_congr rfl; intro x _
  simp only [mul_pow, ← sum_mul, ← mul_sum, he, liftR]; ring

lemma resonance {d : ℕ} (hd : 0 < d) (z : ℂ) (L : ℂ) :
    ∑ j ∈ range d, (if z * root d ^ j = 1 then L else 0) = if z^d = 1 then L else 0 := by
  split_ifs with hz
  · have h0 : z ≠ 0 := by intro h; rw [h,zero_pow hd.ne'] at hz; exact zero_ne_one hz
    obtain ⟨i, hi, he⟩ := represent hd (show (z⁻¹)^d = 1 by rw [inv_pow,hz,inv_one])
    rw [sum_eq_single_of_mem i (mem_range.mpr hi)]
    · simp [he, h0]
    intro j hj hji
    have hne : z * root d ^ j ≠ 1 := by
      intro heq
      apply hji; apply (primitive hd).pow_inj (mem_range.mp hj) hi
      rw [he]; exact (mul_eq_one_iff_eq_inv₀ h0).mp (by rwa [mul_comm])
    simp [hne]
  apply sum_eq_zero; intro j _
  have hne : z * root d ^ j ≠ 1 := by
    intro heq; apply hz
    simpa [mul_pow, root_power hd] using congrArg (fun t => t^d) heq
  simp [hne]

lemma AP_est (hw : Window n X w) {z : ℂ} {k d : ℕ} (hz : z^k = 1) (hk : 0 < k)
    (hd : 0 < d) (hsmall : 4096*n*(k*d) ≤ X) :
    ‖(d:ℂ)*AP X w z d - (if z^d = 1 then (lengthR X:ℂ) else 0)‖ ≤ (d:ℝ)*(1/(X:ℝ)^5) := by
  rw [expand_AP z hd, ← resonance hd, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hh (j : ℕ) (_ : j ∈ range d) : ‖moment X (liftR w) (z * root d ^ j) -
      (if z * root d ^ j = 1 then (lengthR X:ℂ) else 0)‖ ≤ 1/(X:ℝ)^5 := by
    split
    · rename_i he; rw [he,hw.total,sub_self,norm_zero]; positivity
    rename_i he; rw [sub_zero]
    exact hw.decay (mul_pos hk hd) hsmall (by rw [mul_pow, pow_mul, hz, mul_comm k d,
      pow_mul, root_power hd, one_pow, one_pow, one_mul]) he
  simpa using sum_le_card_nsmul _ _ _ hh

end ResidueMatching
