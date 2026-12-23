import WidthOne
import FlatGluing

/-! Width-one gluing with a common auxiliary input. The parity direction may
change between tests; only the selected answer may depend on the auxiliary input.
Normalize a whole partial transform block, not each of its Fourier coefficients. -/
namespace AffineCoverRank.BlockParity
open Finset
open scoped Classical
noncomputable section
variable {n h : ℕ}

/-- Physical auxiliary coordinate, frequency in the primary cube. -/
def block (f : Cube h → Cube n → ℝ) (s : Cube n) (y : Cube h) := walsh (f y) s

/-- Full product Walsh support size: transform each block in the remaining variable. -/
def full (f : Cube h → Cube n → ℝ) := ∑ s, sp (block f s)

def occupied (f : Cube h → Cube n → ℝ) := (univ.filter fun s => block f s ≠ 0).card

private lemma counts (f : Cube h → Cube n → ℝ) :
    occupied f ≤ full f ∧ full f ≤ 2 ^ h * occupied f := by
  have e : full f = ∑ s ∈ univ.filter (fun s => block f s ≠ 0), sp (block f s) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro s hs hns
    have z : block f s = 0 := by simpa [hs] using hns
    simp [z, sp, wsupp, walsh]
  rw [e]
  constructor
  · have low := sum_le_sum (s := univ.filter (fun s => block f s ≠ 0))
      (f := fun _ => 1) (g := fun s => sp (block f s)) (by
        intro s hs
        exact Nat.one_le_iff_ne_zero.mpr fun h0 => (mem_filter.mp hs).2 (Flats.zero_of_sp h0))
    simpa [occupied] using low
  · have high := sum_le_sum (s := univ.filter (fun s => block f s ≠ 0))
      (f := fun s => sp (block f s)) (g := fun _ => 2 ^ h) (by
        intro s _
        simpa [sp, ZMod.card] using card_le_univ (wsupp (block f s)))
    simpa [occupied, Nat.mul_comm] using high

private def unit (v : Cube h → ℝ) (y : Cube h) := v y / Real.sqrt (∑ t, v t ^ 2)

private lemma energy (v : Cube h → ℝ) :
    ∑ y, unit v y ^ 2 = if v ≠ 0 then 1 else 0 := by
  by_cases hv : v = 0
  · simp [hv, unit]
  obtain ⟨t, ht⟩ := Function.ne_iff.mp hv
  have pos : 0 < ∑ t, v t ^ 2 :=
    sum_pos' (fun _ _ => sq_nonneg _) ⟨t,mem_univ _,sq_pos_of_ne_zero ht⟩
  simp only [unit, div_pow, ← sum_div, Real.sq_sqrt pos.le, div_self pos.ne', hv, ne_eq,
    not_false_eq_true, ite_true]

private lemma pair (v w : Cube h → ℝ) (b : Cube h → ZMod 2) :
    ∑ y, ((unit v y + sgn (b y) * unit w y) / 2) ^ 2 ≤
      if (fun y => (v y + sgn (b y) * w y) / 2) ≠ 0 then 1 else 0 := by
  split_ifs with hz
  · have bound (g : Cube h → ℝ) : ∑ y, unit g y ^ 2 ≤ 1 := by
      rw [energy]; split <;> norm_num
    calc
      _ ≤ ∑ y, (unit v y ^ 2 + unit w y ^ 2) / 2 := by
        apply sum_le_sum; intro y _
        have e : (sgn (b y) * unit w y) ^ 2 = unit w y ^ 2 := by
          rw [mul_pow, sq (sgn _), sgn_mul_self, one_mul]
        nlinarith [sq_nonneg (unit v y - sgn (b y) * unit w y)]
      _ ≤ 1 := by rw [← sum_div, sum_add_distrib]; linarith [bound v,bound w]
  · rw [not_ne_iff] at hz
    have cancel (y) : v y + sgn (b y) * w y = 0 := by
      have hy : (v y + sgn (b y) * w y) / 2 = 0 := congrFun hz y
      linarith
    have e : ∑ y, v y ^ 2 = ∑ y, w y ^ 2 := by
      apply sum_congr rfl; intro y _
      rw [show v y = -(sgn (b y) * w y) by linarith [cancel y], neg_sq, mul_pow,
        sq (sgn _), sgn_mul_self, one_mul]
    exact le_of_eq (sum_eq_zero fun y _ => by
      simp only [unit, e, ← mul_div_assoc, ← add_div, cancel, zero_div, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow])

private def synth (f : Cube h → Cube n → ℝ) (y : Cube h) (x : Cube n) :=
  ∑ s, unit (block f s) y * chi s x

private lemma synth_energy (f : Cube h → Cube n → ℝ) :
    ∑ y, ∑ x, synth f y x ^ 2 = (2 : ℝ) ^ n * occupied f := by
  unfold synth
  simp_rw [parseval]
  rw [← mul_sum, sum_comm]
  simp_rw [energy]
  rw [← sum_filter]
  simp [occupied]

private lemma transformed (f : Cube h → Cube n → ℝ) (y : Cube h) (s : Cube n) :
    walsh (synth f y) s = 2 ^ n * unit (block f s) y := by
  convert walsh_inversion (fun u => unit (block f u) y) s using 1
  simp only [synth, walsh, chi_comm]

private lemma masked (f : Cube h → Cube n → ℝ) (a : Cube n) (b : Cube h → ZMod 2) :
    ∑ y, ∑ x, parityMask a (b y) x * synth f y x ^ 2 ≤
      (2 : ℝ) ^ n * occupied (fun y => f y * parityMask a (b y)) := by
  let g := fun y => f y * parityMask a (b y)
  have e (y : Cube h) : (2 : ℝ) ^ n * ∑ x, parityMask a (b y) x * synth f y x ^ 2 =
      ∑ s, walsh (synth f y * parityMask a (b y)) s ^ 2 := by
    rw [show (∑ s, walsh (synth f y * parityMask a (b y)) s ^ 2) =
        2 ^ n * ∑ x, (synth f y * parityMask a (b y)) x ^ 2 by
      simpa only [walsh, chi_comm] using parseval (synth f y * parityMask a (b y))]
    congr 1
    apply sum_congr rfl; intro x _
    simp only [Pi.mul_apply, parityMask]; split <;> simp
  have count : (occupied g : ℝ) = ∑ s, if block g s ≠ 0 then (1 : ℝ) else 0 := by
    rw [← sum_filter]; simp [occupied]
  apply le_of_mul_le_mul_left _ (show 0 < (2 : ℝ) ^ n by positivity)
  rw [mul_sum, ← mul_assoc, ← sq, count, mul_sum]
  simp_rw [e]
  rw [sum_comm]
  apply sum_le_sum; intro s _
  have fg : block g s = fun y => (block f s y + sgn (b y) * block f (s+a) y) / 2 := by
    funext y; exact walsh_parityMask (f y) a s (b y)
  rw [fg]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (pair (block f s) (block f (s+a)) b) (sq_nonneg ((2 : ℝ) ^ n)))
  rw [mul_sum]
  apply sum_congr rfl; intro y _
  rw [walsh_parityMask, transformed, transformed]; ring

variable {ι : Type*} [Fintype ι]

/-- No balance assumption. Mask i selects an arbitrary answer b_i(y) to
one fixed primary parity a_i. The cost counts occupied primary blocks. -/
theorem primary (f : Cube h → Cube n → ℝ) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (a : ι → Cube n) (b : ι → Cube h → ZMod 2) (γ : ℝ)
    (cover : ∀ y x, γ ≤ ∑ i, p i * parityMask (a i) (b i y) x) :
    γ * occupied f ≤ ∑ i, p i * occupied (fun y => f y * parityMask (a i) (b i y)) := by
  apply le_of_mul_le_mul_left _ (show 0 < (2 : ℝ) ^ n by positivity)
  calc
    _ = ∑ y, ∑ x, γ * synth f y x ^ 2 := by simp_rw [← mul_sum]; rw [synth_energy]; ring
    _ ≤ ∑ y, ∑ x, (∑ i, p i * parityMask (a i) (b i y) x) * synth f y x ^ 2 := by
      exact sum_le_sum fun y _ => sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_right (cover y x) (sq_nonneg _)
    _ = ∑ i, p i * ∑ y, ∑ x, parityMask (a i) (b i y) x * synth f y x ^ 2 := by
      simp_rw [sum_mul, mul_assoc, mul_sum]
      rw [sum_comm (s := (univ : Finset ι))]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ i, p i * ((2 : ℝ) ^ n * occupied (fun y => f y * parityMask (a i) (b i y))) := by
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (masked f (a i) (b i)) (hp i)
    _ = _ := by rw [mul_sum]; exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- The full Walsh support bound, including the auxiliary coordinates. -/
theorem gluing (f : Cube h → Cube n → ℝ) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (mass : ∑ i, p i = 1) (a : ι → Cube n) (b : ι → Cube h → ZMod 2)
    (γ : ℝ) (hγ : 0 ≤ γ) (cover : ∀ y x, γ ≤ ∑ i, p i * parityMask (a i) (b i y) x)
    (M : ℝ) (sparse : ∀ i, 0 < p i → (full (fun y => f y * parityMask (a i) (b i y)) : ℝ) ≤ M) :
    γ * full f ≤ 2 ^ h * M := by
  have e : (full f : ℝ) ≤ 2 ^ h * (occupied f : ℝ) := by exact_mod_cast (counts f).2
  calc
    _ ≤ γ * (2 ^ h * (occupied f : ℝ)) := mul_le_mul_of_nonneg_left e hγ
    _ = 2 ^ h * (γ * (occupied f : ℝ)) := by ring
    _ ≤ 2 ^ h * ∑ i, p i * occupied (fun y => f y * parityMask (a i) (b i y)) :=
      mul_le_mul_of_nonneg_left (primary f p hp a b γ cover) (by positivity)
    _ ≤ 2 ^ h * ∑ i, p i * M := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum; intro i _
      rcases (hp i).eq_or_lt with hi | hi
      · simp [← hi]
      exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr (counts _).1).trans (sparse i hi)) hi.le
    _ = _ := by rw [← sum_mul, mass, one_mul]
end
end AffineCoverRank.BlockParity
