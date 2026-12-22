import Mathlib

/-!
# The residual overlap criterion

For a finite lattice with a strictly increasing modular rank, bounds on the expected
rank of intersections transfer to every normalized increasing supermodular function.
For the Walsh application the lattice is that of dual subspaces in the quotient and
`F L` is the conditional entropy of a uniform occupied packet given its residue mod `L`.
We peel the last slope of the maximizing flag first. After subtracting this slope times
rank, monotonicity can fail; the induction only needs a maximum at the current endpoint.
-/

namespace AffineCoverRank

open Finset

variable {α ι : Type*} [Lattice α] [BoundedOrder α] [Fintype α] [Fintype ι]

/-- A rank-overlap bound controls mean supermodular mass. No independence of the
random subspace and packet coordinates, or normalization of the weights, is needed. -/
theorem overlap_supermodular (r : α → ℕ) (r0 : r ⊥ = 0) (hr : StrictMono r)
    (modular : ∀ a b, r a + r b = r (a ⊓ b) + r (a ⊔ b))
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (U : ι → α) (c : ℝ)
    (cap : ∀ x, ∑ i, p i * (r (U i ⊓ x) : ℝ) ≤ c * r x)
    (F : α → ℝ) (f0 : F ⊥ = 0) (mono : Monotone F)
    (supermod : ∀ a b, F a + F b ≤ F (a ⊓ b) + F (a ⊔ b)) :
    ∑ i, p i * F (U i) ≤ c * F ⊤ := by
  classical
  have step : ∀ n : ℕ, ∀ x : α, r x ≤ n → ∀ f : α → ℝ, f ⊥ = 0 →
      (∀ a b, f a + f b ≤ f (a ⊓ b) + f (a ⊔ b)) →
      (∀ z, z ≤ x → f z ≤ f x) → ∑ i, p i * f (U i ⊓ x) ≤ c * f x := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hn f hf0 hs hmax
      by_cases hx : x = ⊥
      · simp [hx, hf0]
      let slope (z : α) := (f x - f z) / ((r x : ℝ) - r z)
      obtain ⟨y, hy, hmin⟩ := exists_min_image (univ.filter fun z => z < x) slope
        ⟨⊥, mem_filter.mpr ⟨mem_univ _, bot_lt_iff_ne_bot.mpr hx⟩⟩
      have hyx := (mem_filter.mp hy).2
      have pos : ∀ z, z < x → 0 < (r x : ℝ) - r z := by
        intro z hz
        exact sub_pos.mpr (by exact_mod_cast hr hz)
      let b := slope y
      have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr (hmax y hyx.le)) (pos y hyx).le
      let g (z : α) := f z - b * r z
      have heq : g y = g x := by
        have h : b * ((r x : ℝ) - r y) = f x - f y := div_mul_cancel₀ _ (pos y hyx).ne'
        unfold g
        linarith
      have hg : ∀ z, z ≤ x → g z ≤ g y := by
        intro z hz
        rw [heq]
        rcases hz.eq_or_lt with h | h
        · exact le_of_eq (congrArg g h)
        have e : b * ((r x : ℝ) - r z) ≤ f x - f z :=
          (le_div_iff₀ (pos z h)).mp (hmin z (mem_filter.mpr ⟨mem_univ _, h⟩))
        unfold g
        linarith
      have gs : ∀ a d, g a + g d ≤ g (a ⊓ d) + g (a ⊔ d) := by
        intro a d
        have e : (r a : ℝ) + r d = (r (a ⊓ d) : ℝ) + r (a ⊔ d) := by
          exact_mod_cast modular a d
        unfold g
        linarith only [hs a d, congrArg (fun t : ℝ => b * t) e]
      have lower := ih (r y) (lt_of_lt_of_le (hr hyx) hn) y le_rfl g (by simp [g, hf0, r0])
        gs (fun z hz => hg z (hz.trans hyx.le))
      calc
        _ ≤ ∑ i, (p i * g (U i ⊓ y) + b * (p i * r (U i ⊓ x))) := by
          refine sum_le_sum fun i _ => ?_
          have h := gs (U i ⊓ x) y
          rw [inf_assoc, inf_eq_right.mpr hyx.le] at h
          have e : g (U i ⊓ x) ≤ g (U i ⊓ y) := by
            linarith only [h, hg _ (sup_le (inf_le_right : U i ⊓ x ≤ x) hyx.le)]
          have he := mul_le_mul_of_nonneg_left e (hp i)
          unfold g at he ⊢
          linarith only [he]
        _ = (∑ i, p i * g (U i ⊓ y)) + b * ∑ i, p i * r (U i ⊓ x) := by
          rw [sum_add_distrib, mul_sum]
        _ ≤ c * g y + b * (c * r x) := add_le_add lower (mul_le_mul_of_nonneg_left (cap x) hb)
        _ = _ := by rw [heq]; unfold g; ring
  simpa using step (r ⊤) ⊤ le_rfl F f0 supermod (fun z hz => mono hz)

/-- The arithmetic after counting isolated surviving packets: a small overlap
term yields additive width cost for a core with at most `B` points. -/
theorem overlap_packet_bound {K B s M γ loss : ℝ} (hB : 0 ≤ B) (hs : 0 < s)
    (hγ : 0 < γ) (packets : K ≤ B * s) (cover : γ ≤ M / s + loss)
    (overlap : loss ≤ γ / 2) : K ≤ 2 * B * M / γ := by
  have hm : γ / 2 * s ≤ M := (le_div_iff₀ hs).mp (by linarith)
  apply (le_div_iff₀ hγ).mpr
  calc
    _ ≤ B * s * γ := mul_le_mul_of_nonneg_right packets hγ.le
    _ = 2 * B * (γ / 2 * s) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)

end AffineCoverRank
