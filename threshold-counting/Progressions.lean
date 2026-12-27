module

public import Sampler

@[expose] public section

namespace ThresholdCounting
noncomputable section
open Finset
open scoped Classical

variable {m b : ℕ} {η : ℝ}

def primeCount (b : ℕ) (η : ℝ) := ⌈4 * ((b : ℝ)+1) / η⌉₊
def shiftCount (η : ℝ) := ⌈32 / η^2⌉₊

def sampleCount (b : ℕ) (η : ℝ) :=
  primeCount b η * (32 * (primeCount b η + 1)^2 * shiftCount η)

def cyclic (hm : 0 < m) (b : ℕ) (η : ℝ) := sampler hm (primeCount b η) (shiftCount η)

lemma cyclic_valid (hm : 0 < m) (size : m ≤ 2^b) (he : 0 < η) :
    (∀ t, 0 ≤ cyclic hm b η t) ∧ (∑ t, cyclic hm b η t = 1) ∧
    Bias (cyclic hm b η) η ∧ Fintype.card {t // cyclic hm b η t ≠ 0} ≤ sampleCount b η := by
  have hk : 0 < primeCount b η := Nat.ceil_pos.mpr (by positivity)
  have hq : 0 < shiftCount η := Nat.ceil_pos.mpr (by positivity)
  refine ⟨sampler_nonneg hm _ _, sampler_mass hm hk hq, sampler_bias hm size he hk ?_ (Nat.le_ceil _),
    sampler_support hm _ _⟩
  exact (div_le_div_of_nonneg_right (by linarith : 4 * (b : ℝ) ≤ 4 * (b + (1 : ℝ))) he.le).trans
    (Nat.le_ceil _)

/-- Lemma 4, including arbitrary real turns, on the canonical representatives.
`b` can be the ceiling of the binary logarithm of the interval length. -/
theorem progression_sampler (hm : 0 < m) (size : m ≤ 2^b) (he : 0 < η) :
    let ξ := η / (16 * ((b : ℝ) + 1))
    let w := rationalSampler hm (primeCount b ξ) (shiftCount ξ)
    (∀ t, 0 ≤ w t) ∧ (∑ t, w t = 1) ∧
      Fintype.card {t // w t ≠ 0} ≤ sampleCount b ξ ∧
      ∀ θ : ℝ, ‖mix (fun t => (w t : ℝ)) (fun t => turn (θ * t.val)) -
        mix (uniform m) (fun t => turn (θ * t.val))‖ ≤ η := by
  intro ξ w
  have hx : 0 < ξ := by unfold ξ; positivity
  obtain ⟨hn,hmass,hbias,hsize⟩ := cyclic_valid hm size hx
  refine ⟨fun t => Rat.cast_nonneg.mp (hn t : (0 : ℝ) ≤ (w t : ℝ)), ?_, ?_, fun θ => ?_⟩
  · exact Rat.cast_injective (α := ℝ) (by rw [Rat.cast_sum, Rat.cast_one]; exact hmass)
  · simpa [cyclic, sampler, w] using hsize
  obtain ⟨c,hc,eq⟩ := twisted_expansion hm size (fun _ => 1/2) (by intros; norm_num)
    (by intros; rw [sub_self, norm_zero]; positivity) θ
  have hnorm : (∑ i, ‖2 * c i‖) ≤ 16 * ((b : ℝ)+1) := by
    simp only [norm_mul, Complex.norm_ofNat, ← mul_sum]; linarith
  have heq (j : Fin m) : turn (θ * j.val) = ∑ i, 2 * c i * turn ((i.val : ℝ)*j.val / m) := by
    simp only [mul_assoc, ← mul_sum, ← eq _ j.isLt]; ring
  have t := expansion_transfer (F := fun (i j : Fin m) => turn ((i.val : ℝ) * j.val / m))
    (t := fun j => turn (θ * j.val)) (δ := 0) (fun j => by unfold uniform; positivity)
    (uniform_mass hm) hn hmass hx.le hnorm (fun j => by rw [heq, sub_self, norm_zero])
    (fun i => hbias i.val)
  exact t.trans_eq (by unfold ξ; field_simp; ring)

end
end ThresholdCounting
