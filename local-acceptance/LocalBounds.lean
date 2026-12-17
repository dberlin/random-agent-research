import LocalTransfer

namespace LocalAcceptance
open Finset
open scoped Classical
noncomputable section
variable {m d L H C : ℕ} {G : Program m}

def loss (m L : ℕ) : ℝ := (2:ℝ)^m / 2^L

def errorSet (G : Program m) (d : ℕ) := accepted G (negatives m d)

def acceptsIndicator (G : Program m) (x : Cube m) : ℝ := if Accepts G x then 1 else 0

theorem threshold_pos (L H : ℕ) : 0 < threshold L H := by unfold threshold; positivity

theorem anchors_bound (hex : (exceptions G d L H).card * 2^L < 2^m) :
    ((accepted G (primes m)).card : ℝ) - loss m L ≤
      ((accepted G (primes m) \ exceptions G d L H).card : ℝ) := by
  have hbad : ((exceptions G d L H).card : ℝ) ≤ loss m L := by
    rw [loss, le_div_iff₀ (by positivity)]
    exact_mod_cast hex.le
  apply sub_le_iff_le_add.mpr
  exact le_trans (by exact_mod_cast (card_le_card_sdiff_add_card
    (s := accepted G (primes m)) (t := exceptions G d L H))) (add_le_add le_rfl hbad)

theorem nonexceptional {x : Cube m} (hx : x ∈ accepted G (primes m))
    (he : x ∉ exceptions G d L H) : threshold L H ≤ hit L H x (errorSet G d) := by
  exact le_of_not_gt fun h => he (mem_filter.mpr ⟨hx,h⟩)

/-- Theorem 1, second inequality, with the exact dyadic loss term. -/
theorem deterministic_count (hh : 0 < H) (hm : 2*H*L ≤ m)
    (hex : (exceptions G d L H).card * 2^L < 2^m) :
    threshold L H * (((accepted G (primes m)).card : ℝ) - loss m L) ≤ (errorSet G d).card := by
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_right (anchors_bound hex) (threshold_pos _ _).le).trans ?_
  exact global_count _ _ _ (kernel L H) _ (kernel_nonneg L H)
    (fun y _ => kernel_column y _ hh hm) (fun _ hx he => nonexceptional hx he)

theorem seed_sum (hex : (exceptions G d L H).card * 2^L < 2^m) :
    threshold L H * (((accepted G (primes m)).card : ℝ) - loss m L) ≤
      ∑ x ∈ primes m, ∑ y ∈ negatives m d, kernel L H x y * acceptsIndicator G y := by
  let U := accepted G (primes m) \ exceptions G d L H
  calc
    _ ≤ threshold L H * U.card := mul_le_mul_of_nonneg_left (anchors_bound hex) (threshold_pos _ _).le
    _ = ∑ _ ∈ U, threshold L H := by simp [mul_comm]
    _ ≤ ∑ x ∈ U, hit L H x (errorSet G d) := sum_le_sum fun x hx =>
      nonexceptional (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2
    _ ≤ ∑ x ∈ primes m, hit L H x (errorSet G d) :=
      sum_le_sum_of_subset_of_nonneg (sdiff_subset.trans (filter_subset _ _))
        fun _ _ _ => sum_nonneg fun _ _ => kernel_nonneg _ _ _ _
    _ = _ := by simp only [hit, errorSet, accepted, sum_filter, acceptsIndicator, mul_ite, mul_one, mul_zero]

/-- Corollary 2, before division by the prime count. The seeds may
select unrelated nondeterministic programs, but share L and H. -/
theorem randomized_count {S : Type} (seeds : Finset S) (w : S → ℝ) (g : S → Program m) (β : ℝ)
    (hw : ∀ i ∈ seeds, 0 ≤ w i) (hn : ∑ i ∈ seeds, w i = 1) (hb : 0 ≤ β)
    (hp : ∀ y ∈ negatives m d, ∑ i ∈ seeds, w i * acceptsIndicator (g i) y ≤ β)
    (hh : 0 < H) (hm : 2*H*L ≤ m)
    (hex : ∀ i ∈ seeds, (exceptions (g i) d L H).card * 2^L < 2^m) :
    threshold L H * ((∑ i ∈ seeds, w i * (accepted (g i) (primes m)).card) - loss m L) ≤
      (primes m).card * β := by
  have h := randomized (primes m) (negatives m d) seeds (kernel L H) w
    (fun i => acceptsIndicator (g i))
    (fun i => ((accepted (g i) (primes m)).card : ℝ) - loss m L) (threshold L H) β
    (kernel_nonneg L H) hw hb (fun x _ => restricted_row x _ hh hm) hp
    (fun i hi => seed_sum (hex i hi))
  simpa only [mul_sub, sum_sub_distrib, ← sum_mul, hn, one_mul] using h

#print axioms deterministic_count
#print axioms randomized_count
end
end LocalAcceptance
