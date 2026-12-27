import DimGreedy
import DimLayer
import Interp

/-!
# Theorem 10: dimension of the span of the Walsh support of a binary polynomial sign

`theorem_ten`: for `f = (-1)^P`, `P` a polynomial of degree at most `D` over `𝔽₂`, arbitrary
`X, Y` with representation floor `δ > 0`, `r` the rank of the table of `f` on `X × Y` and
`μ = f̂(0)`:  `dim span S ≤ 4 D √(r (1 - |μ|)) / δ`.

`determined`: a real function is determined by the parities `dot u x`, `u` in its Walsh support
(hence by the parities on a basis of `span S`).  The converse minimality remark is
`TwoShift.period_orthogonal`.

`light_family` is the common entry point for Theorems 10–12: the retained greedy labels of
magnitude `≤ t` as a `Dual` family all of whose shifts are light.
-/

namespace AffineCoverRank.Dim
open Finset MvPolynomial TwoShift
noncomputable section
variable {n D : ℕ}

/-- The retained labels of magnitude at most `t`, as a dual family whose shifts `lin b' y` are
orthogonal to all frequencies of magnitude above `t`; so each such shift changes `f` on at most a
`2 A t²` fraction of the cube (`A = price f X Y δ = r/δ²`). -/
theorem light_family {f : Cube n → ℝ} {X Y : Finset (Cube n)} {δ : ℝ} (hδ : 0 < δ)
    (floor : ∀ z, δ * 2 ^ n ≤ ((X.filter fun x => x + z ∈ Y).card : ℝ))
    {B : Finset (Cube n)} {b : Cube n → Cube n}
    (hdual : ∀ a ∈ B, ∀ a' ∈ B, dot a (b a') = if a = a' then 1 else 0)
    (orth : ∀ t : ℝ, 0 ≤ t → ∀ a' ∈ B, |coeff f a'| ≤ t →
      ∀ u, t < |coeff f u| → dot u (b a') = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ (l : ℕ) (a' b' : Fin l → Cube n), Dual a' b' ∧
      (∀ g : Cube n → ℝ, ∑ i, g (a' i) = ∑ u ∈ B.filter (fun a => |coeff f a| ≤ t), g u) ∧
      ∀ y, energy (diff f (lin b' y)) ≤ 2 * price f X Y δ * t ^ 2 := by
  obtain ⟨a', hd, hmem, hsum⟩ := enumerate (B.filter fun a => |coeff f a| ≤ t) b
    (fun a ha a' ha' => hdual a (mem_filter.mp ha).1 a' (mem_filter.mp ha').1)
  refine ⟨_, a', fun i => b (a' i), hd, hsum, fun y => ?_⟩
  apply light_shift hδ floor _ ht
  intro u hu
  rw [dot_lin]
  refine sum_eq_zero fun j _ => ?_
  have hj := mem_filter.mp (hmem j)
  rw [orth t ht (a' j) hj.1 hj.2 u hu, mul_zero]

/-- Parity answers on the Walsh support determine a real function. -/
theorem determined (f : Cube n → ℝ) {x y : Cube n}
    (h : ∀ u ∈ wsupp f, dot u x = dot u y) : f x = f y := by
  have N : (0 : ℝ) < 2 ^ n := by positivity
  apply mul_left_cancel₀ N.ne'
  rw [← walsh_inversion, ← walsh_inversion]
  refine sum_congr rfl fun u _ => ?_
  by_cases hu : u ∈ wsupp f
  · rw [chi, chi, h u hu]
  · have : walsh f u = 0 := by
      by_contra hne
      exact hu (mem_filter.mpr ⟨mem_univ _, hne⟩)
    rw [this, zero_mul, zero_mul]

lemma abs_coeff_le_one {f : Cube n → ℝ} (sign : ∀ x, f x = 1 ∨ f x = -1) (u : Cube n) :
    |coeff f u| ≤ 1 := by
  rw [abs_coeff, div_le_one (by positivity)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have e : ∀ x, |f x * chi u x| = 1 := fun x => by
    rw [abs_mul, abs_chi, mul_one]
    rcases sign x with e | e <;> simp [e]
  simp_rw [e]
  rw [sum_const, card_univ, nsmul_eq_mul, card_cube, mul_one]

lemma coeff_pos_of_mem {f : Cube n → ℝ} {u : Cube n} (hu : u ∈ wsupp f) : 0 < |coeff f u| := by
  rw [abs_coeff]
  exact div_pos (abs_pos.mpr (mem_filter.mp hu).2) (by positivity)

/-- Counting step: a finite set of positive weights with `∑_{w ≤ u} w ≤ C u²` for all `u > 0`
and total at most `E` has at most `E/t + C t` elements, for every `t > 0`. -/
theorem count_one {ι : Type*} [DecidableEq ι] (w : ι → ℝ) {C E : ℝ} (hC : 0 ≤ C) (I : Finset ι)
    (hpos : ∀ i ∈ I, 0 < w i)
    (hG : ∀ u, 0 < u → ∑ i ∈ I.filter (fun i => w i ≤ u), w i ≤ C * u ^ 2)
    (hE : ∑ i ∈ I, w i ≤ E) {t : ℝ} (ht : 0 < t) :
    (I.card : ℝ) ≤ E / t + C * t := by
  have h1 := layer_one w hC I hpos hG ht
  rw [sum_filter] at h1
  have h2 : ∑ i ∈ I, w i / t ≤ E / t := by
    rw [← sum_div]
    exact div_le_div_of_nonneg_right hE ht.le
  calc (I.card : ℝ) = ∑ _i ∈ I, (1 : ℝ) := by simp
    _ ≤ ∑ i ∈ I, ((if w i ≤ t then 1 - w i / t else 0) + w i / t) := by
      refine sum_le_sum fun i hi => ?_
      split_ifs with hle
      · linarith
      · rw [zero_add, le_div_iff₀ ht]
        linarith
    _ = ∑ i ∈ I, (if w i ≤ t then 1 - w i / t else 0) + ∑ i ∈ I, w i / t := sum_add_distrib
    _ ≤ C * t + E / t := add_le_add h1 h2
    _ = _ := add_comm _ _

/-- **Theorem 10.** -/
theorem theorem_ten (p : MvPolynomial (Fin n) (ZMod 2)) (hp : p.totalDegree ≤ D)
    (X Y : Finset (Cube n)) {δ : ℝ} (hδ : 0 < δ)
    (floor : ∀ z, δ * 2 ^ n ≤ ((X.filter fun x => x + z ∈ Y).card : ℝ)) :
    (Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) (wsupp (fun x => sgn (eval x p)) : Set (Cube n))) : ℝ) ≤
      4 * D * Real.sqrt (((tbl (fun x => sgn (eval x p)) X Y).rank : ℝ) *
        (1 - |walsh (fun x => sgn (eval x p)) 0 / 2 ^ n|)) / δ := by
  set f : Cube n → ℝ := fun x => sgn (eval x p) with hf
  have sign : ∀ x, f x = 1 ∨ f x = -1 := fun x => sgn_sign _
  obtain ⟨B, b, hBT, hcard, hdual, orth, -⟩ := greedy_dual f
  rw [← hcard]
  set r : ℝ := ((tbl f X Y).rank : ℝ) with hr
  set q : ℝ := 1 - |walsh f 0 / 2 ^ n| with hq
  have q0 : 0 ≤ q := by
    have := abs_coeff_le_one sign 0
    rw [coeff] at this
    linarith
  have D0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hA : 1 ≤ r / δ ^ 2 := one_le_price sign hδ floor
  have rpos : 0 < r := by
    by_contra hneg
    have : r / δ ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_lt.mp hneg) (by positivity)
    linarith
  let w : Cube n → ℝ := fun a => |coeff f a|
  have wpos : ∀ a ∈ B, 0 < w a := fun a ha => coeff_pos_of_mem (hBT ha)
  -- full cube
  have full : ∑ a ∈ B, w a ≤ D * q := by
    obtain ⟨a', hd, -, hsum⟩ := enumerate B b hdual
    rw [← hsum w]
    exact level_one_full p hp hd
  -- light labels
  have light (u : ℝ) (hu : 0 < u) :
      ∑ a ∈ B.filter (fun a => w a ≤ u), w a ≤ 4 * D * (r / δ ^ 2) * u ^ 2 := by
    obtain ⟨l, a', b', hd, hsum, hen⟩ := light_family hδ floor hdual orth hu.le (X := X) (Y := Y)
    rw [← hsum w]
    refine (level_one_light p hp hd hen).trans (le_of_eq ?_)
    unfold price
    ring
  have RHS0 : 0 ≤ 4 * D * Real.sqrt (r * q) / δ := by positivity
  rcases q0.eq_or_lt with hq0 | qpos
  · -- constant sign: no retained label
    have : B = ∅ := by
      by_contra hne
      obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr hne
      have h1 : 0 < ∑ a ∈ B, w a := sum_pos wpos ⟨a, ha⟩
      rw [← hq0, mul_zero] at full
      linarith
    rw [this]
    simpa using RHS0
  have C0 : 0 ≤ 4 * D * (r / δ ^ 2) := by positivity
  set sq := Real.sqrt q with hsq
  set sr := Real.sqrt r with hsr
  have sqpos : 0 < sq := Real.sqrt_pos.mpr qpos
  have srpos : 0 < sr := Real.sqrt_pos.mpr rpos
  have sq2 : sq ^ 2 = q := Real.sq_sqrt q0
  have sr2 : sr ^ 2 = r := Real.sq_sqrt rpos.le
  have tpos : 0 < δ * sq / (2 * sr) := by positivity
  have key := count_one w C0 B wpos light full tpos
  refine key.trans (le_of_eq ?_)
  rw [Real.sqrt_mul rpos.le, ← hsq, ← hsr, ← sq2, ← sr2]
  field_simp
  ring

#check @theorem_ten
#print axioms theorem_ten
#check @determined
#print axioms determined
#print axioms light_family
#print axioms greedy_dual
#print axioms minority
#print axioms transfer
#print axioms level_one_coset

end
end AffineCoverRank.Dim
