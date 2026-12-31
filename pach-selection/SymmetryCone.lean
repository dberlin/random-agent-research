module

public import SymmetryLayers

@[expose] public section
noncomputable section
namespace PachSelection.OrthantWitness.Symmetry
open MeasureTheory Set
variable {X : Type*} [MeasureSpace X] {f : X → ℝ} {d : ℕ}

def ratio (d : ℕ) (f : X → ℝ) (t : ℝ) := profile d f t / (1-t)^d

private lemma weight_step (hd : 0 < d) (t : ℝ) : weight (2*d) t = 2*t^d*weight d t := by
  rw [weight,weight,show 2*d-1 = d+(d-1) by omega,pow_add,Nat.cast_mul,Nat.cast_ofNat]
  ring

private lemma crossing (hd : 0 < d) (mono : MonotoneOn (ratio d f) (Ioo 0 1))
    {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (ea : 2*a^d = symmetryFactor d)
    (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    ratio d f a * (weight (2*d) t * (1-t)^d) -
      symmetryFactor d * (ratio d f a * (weight d t * (1-t)^d)) ≤
    weight (2*d) t * profile d f t - symmetryFactor d * (weight d t * profile d f t) := by
  have hn : 0 ≤ (1-t)^d := pow_nonneg (sub_nonneg.mpr ht.2.le) _
  have hw : 0 ≤ weight d t := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht.1.le _)
  have he : ratio d f t * (1-t)^d = profile d f t :=
    div_mul_cancel₀ _ (pow_pos (sub_pos.mpr ht.2) d).ne'
  have h : 0 ≤ (2*t^d-symmetryFactor d) * (ratio d f t-ratio d f a) := by
    rcases le_total a t with h|h
    · apply mul_nonneg _ (sub_nonneg.mpr (mono ha ht h))
      rw [← ea]
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.1.le h d) (by norm_num))
    · apply mul_nonneg_of_nonpos_of_nonpos _ (sub_nonpos.mpr (mono ht ha h))
      rw [← ea]
      exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le h d) (by norm_num))
  rw [weight_step hd,← he]
  linarith only [mul_nonneg (mul_nonneg h hw) hn]

/-- Monotonicity of the level volumes relative to the cone gives the
    exact second-to-first moment ratio, with no loss at either endpoint. -/
theorem cone_comparison (hd : 0 < d) (hn : ∀ x, 0 ≤ f x) (hb : ∀ x, f x ≤ 1)
    (hi : Integrable f) (hp : 0 < ∫ x, f x) (mono : MonotoneOn (ratio d f) (Ioo 0 1)) :
    symmetryFactor d * (∫ x, f x) ≤ ∫ x, f x ^ 2 := by
  obtain ⟨a,ha,ea⟩ := intermediate_value_Ioo (f:=fun t : ℝ => 2*t^d) zero_le_one
    (by fun_prop) (show symmetryFactor d ∈ Ioo (2*0^d) (2*1^d) from by
      rw [zero_pow hd.ne',mul_zero,one_pow,mul_one]
      exact ⟨symmetryFactor_pos d,(symmetryFactor_le_one d).trans_lt one_lt_two⟩)
  have first := layer_first hd hn hb hi
  obtain ⟨second,hp'⟩ := layer_second hd hn hb hi hp
  have one : IntervalIntegrable (fun t => weight d t * profile d f t) volume 0 1 := by
    by_contra he
    exact hp.ne' (first.symm.trans (intervalIntegral.integral_undef he))
  have two : IntervalIntegrable (fun t => weight (2*d) t * profile d f t) volume 0 1 := by
    by_contra he
    exact hp'.ne' (second.symm.trans (intervalIntegral.integral_undef he))
  have cone (m : ℕ) : IntervalIntegrable (fun t => ratio d f a * (weight m t * (1-t)^d)) volume 0 1 :=
    Continuous.intervalIntegrable (by unfold weight; fun_prop) _ _
  have h := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    ((cone (2*d)).sub ((cone d).const_mul (symmetryFactor d)))
    (two.sub (one.const_mul (symmetryFactor d))) (crossing hd mono ha ea)
  rw [intervalIntegral.integral_sub (cone _) ((cone _).const_mul _),
      intervalIntegral.integral_sub two (one.const_mul _),second] at h
  simp only [intervalIntegral.integral_const_mul,first,balance hd] at h
  linarith only [h]

end PachSelection.OrthantWitness.Symmetry
