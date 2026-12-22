import Interp
import SortControl

/-!
# Sharp width-one bound (Theorem 5″)

`flatLabel` synthesizes a label from the signs of the unnormalized Walsh coefficients.
Thus its unnormalized coefficients are `2^d` times those signs. For a parity literal,
flattening preserves all cancellations; Parseval and coverage then give the bound.
-/

namespace AffineCoverRank

open Finset

noncomputable section

variable {d : ℕ}

/-- The test `a · x = b`. Taking `a = 0` gives both constant tests. -/
def parityMask (a : Cube d) (b : ZMod 2) (x : Cube d) : ℝ :=
  if dot a x = b then 1 else 0

/-- Pulling back any Boolean predicate along one affine bit gives a literal or a constant. -/
theorem affine_bit_mask (a : Cube d) (c : ZMod 2) (φ : ZMod 2 → Bool) :
    ∃ v b, (fun x => if φ (dot a x + c) then (1 : ℝ) else 0) = parityMask v b := by
  let f := fun t : ZMod 2 => φ (t + c)
  change ∃ v b, (fun x => if f (dot a x) then (1 : ℝ) else 0) = parityMask v b
  cases h0 : f 0 <;> cases h1 : f 1
  · refine ⟨0, 1, funext fun x => ?_⟩
    rcases zmod2_cases (dot a x) with h | h <;> simp [parityMask, h, h0, h1, show dot 0 x = 0 by simp [dot]]
  · refine ⟨a, 1, funext fun x => ?_⟩
    rcases zmod2_cases (dot a x) with h | h <;> simp [parityMask, h, h0, h1]
  · refine ⟨a, 0, funext fun x => ?_⟩
    rcases zmod2_cases (dot a x) with h | h <;> simp [parityMask, h, h0, h1]
  · refine ⟨0, 0, funext fun x => ?_⟩
    rcases zmod2_cases (dot a x) with h | h <;> simp [parityMask, h, h0, h1, show dot 0 x = 0 by simp [dot]]

theorem walsh_parityMask (h : Cube d → ℝ) (a s : Cube d) (b : ZMod 2) :
    walsh (h * parityMask a b) s = (walsh h s + sgn b * walsh h (s + a)) / 2 := by
  unfold walsh
  rw [mul_sum, ← sum_add_distrib, Finset.sum_div]
  refine sum_congr rfl fun x _ => ?_
  have e : parityMask a b x = (1 + sgn b * chi a x) / 2 := by
    unfold parityMask chi
    rcases zmod2_cases b with rfl | rfl <;> rcases zmod2_cases (dot a x) with t | t <;>
      norm_num [t, sgn]
  rw [Pi.mul_apply, e, chi_add_left]
  ring

/-- Preserve zeros, and round every nonzero coefficient to its sign. -/
def flatLabel (h : Cube d → ℝ) (x : Cube d) : ℝ :=
  ∑ s, Real.sign (walsh h s) * chi s x

theorem walsh_flatLabel (h : Cube d → ℝ) (s : Cube d) :
    walsh (flatLabel h) s = 2 ^ d * Real.sign (walsh h s) := by
  convert walsh_inversion (fun u => Real.sign (walsh h u)) s using 1
  simp only [flatLabel, walsh, chi_comm]

private lemma sign_sq (x : ℝ) : Real.sign x ^ 2 = if x ≠ 0 then 1 else 0 := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · simp [Real.sign, hx, hx.ne]
  · simp [hx]
  · simp [Real.sign, hx, hx.not_gt, hx.ne']

private lemma pair_bound (x y : ℝ) (b : ZMod 2) :
    ((Real.sign x + sgn b * Real.sign y) / 2) ^ 2 ≤
      if (x + sgn b * y) / 2 ≠ 0 then 1 else 0 := by
  split_ifs with h
  · have hx : Real.sign x ^ 2 ≤ 1 := by rw [sign_sq]; split <;> norm_num
    have hy : (sgn b * Real.sign y) ^ 2 ≤ 1 := by
      rw [mul_pow, sq (sgn b), sgn_mul_self, one_mul, sign_sq]; split <;> norm_num
    nlinarith [sq_nonneg (Real.sign x - sgn b * Real.sign y)]
  · simp only [ne_eq, not_not] at h
    rcases zmod2_cases b with rfl | rfl <;> norm_num [sgn] at h ⊢
    · rw [show x = -y by linarith, Real.sign_neg]; simp
    · rw [show x = y by linarith]; simp

private lemma support_sum (h : Cube d → ℝ) :
    (∑ s, if walsh h s ≠ 0 then (1 : ℝ) else 0) = sp h := by
  rw [← sum_filter]
  simp [sp, wsupp]

theorem flatLabel_energy (h : Cube d → ℝ) :
    ∑ x, flatLabel h x ^ 2 = 2 ^ d * sp h := by
  unfold flatLabel
  rw [parseval]
  simp_rw [sign_sq, support_sum]

/-- A single test charges at most its original product sparsity, in mean square. -/
theorem flatLabel_mask_energy (h : Cube d → ℝ) (a : Cube d) (b : ZMod 2) :
    ∑ x, parityMask a b x * flatLabel h x ^ 2 ≤ 2 ^ d * sp (h * parityMask a b) := by
  have hp : 0 < (2 : ℝ) ^ d := by positivity
  apply le_of_mul_le_mul_left _ hp
  have energy : (2 : ℝ) ^ d * ∑ x, parityMask a b x * flatLabel h x ^ 2 =
      ∑ s, walsh (flatLabel h * parityMask a b) s ^ 2 := by
    rw [show (∑ s, walsh (flatLabel h * parityMask a b) s ^ 2) =
        2 ^ d * ∑ x, (flatLabel h * parityMask a b) x ^ 2 by
      simpa only [walsh, chi_comm] using parseval (flatLabel h * parityMask a b)]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    simp only [Pi.mul_apply, parityMask]; split <;> simp
  rw [energy, ← support_sum, ← mul_assoc, ← sq, mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [walsh_parityMask, walsh_parityMask, walsh_flatLabel, walsh_flatLabel]
  convert mul_le_mul_of_nonneg_left (pair_bound (walsh h s) (walsh h (s + a)) b)
    (sq_nonneg ((2 : ℝ) ^ d)) using 1
  ring

variable {ι : Type*} [Fintype ι]

/-- The weighted estimate needs neither normalized weights nor a nonzero label. -/
theorem width_one_mean (h : Cube d → ℝ) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (V : ι → Cube d → ℝ) (hv : ∀ i, ∃ a b, V i = parityMask a b)
    (γ : ℝ) (cover : ∀ x, γ ≤ ∑ i, p i * V i x) :
    γ * sp h ≤ ∑ i, p i * sp (h * V i) := by
  apply le_of_mul_le_mul_left _ (show 0 < (2 : ℝ) ^ d by positivity)
  calc
    _ = ∑ x, γ * flatLabel h x ^ 2 := by rw [← mul_sum, flatLabel_energy]; ring
    _ ≤ ∑ x, (∑ i, p i * V i x) * flatLabel h x ^ 2 :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (cover x) (sq_nonneg _)
    _ = ∑ i, p i * ∑ x, V i x * flatLabel h x ^ 2 := by
      simp_rw [sum_mul, mul_assoc, mul_sum]
      rw [sum_comm]
    _ ≤ ∑ i, p i * (2 ^ d * sp (h * V i)) := by
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp i)
      obtain ⟨a, b, e⟩ := hv i
      rw [e]; exact flatLabel_mask_energy h a b
    _ = _ := by rw [mul_sum]; exact sum_congr rfl fun i _ => mul_left_comm _ _ _

/-- A positive-weight test attains at least `γ` times the original sparsity. -/
theorem width_one (h : Cube d → ℝ) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (mass : ∑ i, p i = 1)
    (V : ι → Cube d → ℝ) (hv : ∀ i, ∃ a b, V i = parityMask a b)
    (γ : ℝ) (cover : ∀ x, γ ≤ ∑ i, p i * V i x) :
    ∃ i, 0 < p i ∧ γ * sp h ≤ ∑ j, p j * sp (h * V j) ∧
      (∑ j, p j * sp (h * V j)) ≤ sp (h * V i) := by
  classical
  let I := univ.filter fun i => 0 < p i
  have ne : I.Nonempty := by
    by_contra hn
    have z : ∀ i, p i = 0 := fun i => le_antisymm
      (not_lt.mp fun hi => hn ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩) (hp i)
    simp [z] at mass
  obtain ⟨i, hi, hmax⟩ := exists_max_image I (fun j => sp (h * V j)) ne
  refine ⟨i, (mem_filter.mp hi).2, width_one_mean h p hp V hv γ cover, ?_⟩
  calc
    _ ≤ ∑ j, p j * (sp (h * V i) : ℝ) := by
      refine sum_le_sum fun j _ => ?_
      rcases (hp j).eq_or_lt with hj | hj
      · simp [← hj]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hmax j (mem_filter.mpr ⟨mem_univ _, hj⟩))) hj.le
    _ = _ := by rw [← sum_mul, mass, one_mul]

private lemma sp_cast (g : Cube 2 → ℤ) :
    sp (fun x => (g x : ℝ)) = (univ.filter fun s => walshZ g s ≠ 0).card := by
  have lift (s : Cube 2) : walsh (fun x => (g x : ℝ)) s = (walshZ g s : ℝ) := by
    rw [walsh, walshZ]
    push_cast
    exact sum_congr rfl (fun x _ => by rw [chi_eq_chiZ])
  unfold sp wsupp
  congr 1
  ext s
  simp [lift]

/-- Sharpness on two bits: the inner-product sign and complementary first-bit masks. -/
theorem width_one_sharp :
    let h := fun x : Cube 2 => sgn (x 0 * x 1)
    let V := parityMask (![1, 0] : Cube 2)
    sp h = 4 ∧ (∀ b, sp (h * V b) = 2) ∧ (∀ x, V 0 x + V 1 x = 1) := by
  let g := fun x : Cube 2 => if x 0 * x 1 = 0 then (1 : ℤ) else -1
  have cast (x : Cube 2) : sgn (x 0 * x 1) = (g x : ℝ) := by simp [sgn, g]
  dsimp only
  simp_rw [cast]
  refine ⟨?_, ?_, ?_⟩
  · rw [sp_cast]
    unfold g
    decide
  · intro b
    let gb := fun x : Cube 2 => if dot ![1, 0] x = b then g x else 0
    have e : (fun x => (g x : ℝ)) * parityMask ![1, 0] b = fun x => (gb x : ℝ) := by
      funext x
      simp only [Pi.mul_apply, parityMask, gb]
      split <;> simp
    rw [e, sp_cast]
    clear e
    unfold gb g
    revert b
    decide
  · intro x
    rcases zmod2_cases (dot ![1, 0] x) with hx | hx <;> simp [parityMask, hx]

/-- A width-two point test kills the synthesized packet `(3,-1,-1,-1)` but not
its sign flattening. A separate cover below refutes the width-one bound itself. -/
theorem width_two_obstruction :
    let c := fun s : Cube 2 => if s = 0 then (3 : ℝ) else -1
    let h := fun x : Cube 2 => ∑ s, c s * chi s x
    let V := fun x : Cube 2 => if x = 0 then (1 : ℝ) else 0
    h * V = 0 ∧ ∀ s, walsh (flatLabel h * V) s = -2 := by
  intro c h V
  have sum_packet (t : ℝ) : (∑ s : Cube 2, if s = 0 then t else -1) = t - 3 := by
    have e (s : Cube 2) : (if s = 0 then t else -1) = (if s = 0 then t + 1 else 0) - 1 := by
      split <;> ring
    simp_rw [e, sum_sub_distrib]
    simp
    ring
  have hc (s : Cube 2) : chi s 0 = 1 := by rw [chi_comm, chi_zero_left]
  have hw (s : Cube 2) : walsh h s = 4 * c s := by
    convert walsh_inversion c s using 1
    · simp only [walsh, h, chi_comm]
    · norm_num
  have hs (s : Cube 2) : Real.sign (walsh h s) = if s = 0 then 1 else -1 := by
    rw [hw]; unfold c; split <;> norm_num [Real.sign]
  constructor
  · have hz : h 0 = 0 := by simp only [h, hc, mul_one, c, sum_packet, sub_self]
    funext x
    by_cases hx : x = 0 <;> simp [V, hx, hz]
  · intro s
    simp [walsh, V, hc]
    simp only [flatLabel, hs, hc, mul_one, sum_packet]
    norm_num

/-- The indicator of the punctured cube. -/
def punctured (x : Cube d) : ℝ := if x = 0 then 0 else 1

/-- Accept zero as well as the complement of the hyperplane normal to `a`. -/
def puncturedMask (a x : Cube d) : ℝ := if x = 0 then 1 else parityMask a 1 x

theorem punctured_sp (hd : 2 ≤ d) : sp (@punctured d) = 2 ^ d := by
  have big : (1 : ℝ) < 2 ^ d := one_lt_pow₀ (by norm_num) (by omega)
  have all : wsupp (@punctured d) = univ := by
    ext s
    have eq : walsh (@punctured d) s = (if s = 0 then (2 : ℝ) ^ d else 0) - 1 := by
      rw [← sum_chi, walsh]
      have e (x : Cube d) : punctured x * chi s x =
          chi s x - (if x = 0 then 1 else 0) := by
        by_cases hx : x = 0
        · subst x; simp [punctured, chi_comm s 0, chi_zero_left]
        · simp [hx, punctured]
      simp_rw [e, sum_sub_distrib]
      simp
    simp only [wsupp, mem_filter, mem_univ, true_and, eq, iff_true]
    split <;> linarith
  rw [sp, all, card_univ]
  simp [ZMod.card]

theorem punctured_product (a : Cube d) (ha : a ≠ 0) :
    sp (punctured * puncturedMask a) = 2 := by
  have prod : punctured * puncturedMask a = parityMask a 1 := by
    funext x
    by_cases hx : x = 0
    · simp [hx, punctured, parityMask, dot]
    · simp [hx, punctured, puncturedMask]
  have spec (s : Cube d) : walsh (parityMask a 1) s =
      ((if s = 0 then (2 : ℝ) ^ d else 0) - (if s = a then 2 ^ d else 0)) / 2 := by
    by_cases h : s = a <;>
      simpa [walsh, sgn, sum_chi, add_eq_zero_iff_eq', sub_eq_add_neg, h] using
        walsh_parityMask (fun _ => 1) a s 1
  have supp : wsupp (parityMask a 1) = {0, a} := by
    ext s
    simp only [wsupp, mem_filter, mem_univ, true_and, spec, mem_insert, mem_singleton]
    by_cases hs : s = 0
    · simp [hs, Ne.symm ha]
    · simp [hs]
  rw [prod, sp, supp]
  simp [ha.symm]

/-- Uniform nonzero normals: mass one, exact coverage, full original spectrum,
and every positive-weight product has sparsity two. -/
theorem punctured_cover (hd : 2 ≤ d) :
    let N := (2 : ℝ) ^ d
    let p := fun a : Cube d => punctured a / (N - 1)
    (∀ a, 0 ≤ p a) ∧ (∑ a, p a) = 1 ∧
    1 / 2 < N / (2 * (N - 1)) ∧
    (∀ x, (∑ a, p a * puncturedMask a x) = if x = 0 then 1 else N / (2 * (N - 1))) ∧
    sp (@punctured d) = 2 ^ d ∧
    (∀ a, 0 < p a → sp (punctured * puncturedMask a) = 2) ∧
    2 < N / (2 * (N - 1)) * sp (@punctured d) := by
  intro N p
  have big : 4 ≤ N := by
    calc
      (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ N := pow_le_pow_right₀ (by norm_num) hd
  have pos : 0 < N - 1 := by linarith
  have mass : ∑ a, p a = 1 := by
    unfold p
    rw [← sum_div]
    have e (a : Cube d) : punctured a = 1 - (if a = 0 then 1 else 0) := by
      unfold punctured; split <;> simp
    simp_rw [e, sum_sub_distrib]
    rw [sum_const, nsmul_eq_mul, mul_one, card_univ, card_cube]
    simpa [N] using div_self pos.ne'
  refine ⟨?_, mass, ?_, ?_, punctured_sp hd, ?_, ?_⟩
  · intro a
    apply div_nonneg _ pos.le
    unfold punctured; split <;> norm_num
  · rw [lt_div_iff₀ (by positivity : 0 < 2 * (N - 1))]
    linarith
  · intro x
    by_cases hx : x = 0
    · simp [hx, puncturedMask, mass]
    have e (a : Cube d) : p a * puncturedMask a x = (1 - chi x a) / (2 * (N - 1)) := by
      by_cases ha : a = 0
      · simp [ha, p, punctured, chi_comm x 0, chi_zero_left]
      rw [chi_comm x a]
      simp only [p, punctured, ha, puncturedMask, hx, ite_false, parityMask, chi]
      rcases zmod2_cases (dot a x) with t | t <;> norm_num [t, sgn]
      field_simp
    simp_rw [e]
    rw [← sum_div, sum_sub_distrib, sum_chi, sum_const, nsmul_eq_mul, mul_one, card_univ, card_cube]
    simp [hx, N]
  · intro a ha
    apply punctured_product
    rintro rfl
    simp [p, punctured] at ha
  · rw [punctured_sp hd, Nat.cast_pow, Nat.cast_ofNat]
    change 2 < N / (2 * (N - 1)) * N
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity : 0 < 2 * (N - 1))]
    nlinarith [sq_nonneg (N - 4)]

end
end AffineCoverRank
