import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Logic.Encodable.Pi
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Known and noisy residues of an unknown divisor. The public matrix has one
column per shifted power. We store the coefficients after clearing the
window denominators, so neither the reducer nor root evaluation needs reals.

The finite-index pigeonhole argument below supplies an executable (slow)
reducer. Its interface also allows a faster reducer, with room for the LLL
loss. No polynomial running time is asserted for exhaustive search.
-/

namespace NoisyRecovery

open Finset Matrix

abbrev Vec (d : ℕ) := Fin d → ℤ
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℤ

variable {d : ℕ}

def mass (v : Vec d) := ∑ i, (v i).natAbs

/-- An l¹ bound, with the l² to l¹ loss rounded up to `d` and the
`2^((d-1)/4)` reduction loss rounded up to `2^(d/4)` for even `d`. -/
def allowance (d D : ℕ) := d ^ d * 2 ^ ((d / 2) ^ 2) * D

/-- The usual first-vector LLL guarantee in integer arithmetic implies the
allowance. Here `D` is the absolute determinant and the input dimension is
even, as in every public matrix below. -/
theorem allowance_of_lll {D : ℕ} {v : Vec d} (he : d / 2 * 2 = d)
    (h : (∑ i, (v i).natAbs ^ 2) ^ d ≤ 2 ^ (d * (d - 1) / 2) * D ^ 2) :
    mass v ^ d ≤ allowance d D := by
  have hs : mass v ^ 2 ≤ d * ∑ i, (v i).natAbs ^ 2 := by
    simpa [mass] using sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin d => (1 : ℕ))
      (fun i => (v i).natAbs)
  have he' : d * (d - 1) / 2 ≤ (d / 2) ^ 2 * 2 := by
    have h1 := Nat.mul_le_mul_left d (Nat.sub_le d 1)
    have h2 : d * d = (d / 2) ^ 2 * 2 * 2 := by
      calc
        _ = (d / 2 * 2) * (d / 2 * 2) := by rw [he]
        _ = _ := by ring
    omega
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [← pow_mul, Nat.mul_comm d 2, pow_mul]
  refine (Nat.pow_le_pow_left hs d).trans ?_
  rw [mul_pow, allowance, mul_pow, mul_pow, ← pow_mul (2 : ℕ)]
  apply le_trans (Nat.mul_le_mul_left _ h)
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_self_pow (by decide) _)
    (Nat.pow_le_pow_right (by decide) he'))

structure Reducer where
  run : ∀ {d : ℕ} (A : Mat d) (D : ℕ), 0 < d → 0 < D → A.det = (D : ℤ) → Vec d
  spec : ∀ {d : ℕ} (A : Mat d) (D : ℕ) hd hD hA, let v := run A D hd hD hA
    v ≠ 0 ∧ (∃ z, A.mulVec z = v) ∧ mass v ^ d ≤ allowance d D

/-- The quotient counted here is the actual column lattice, not an upper
bound obtained by treating congruences as independent. -/
theorem column_index (A : Mat d) (ha : A.det ≠ 0) :
    Nat.card (Vec d ⧸ LinearMap.range (Matrix.toLin' A)) = A.det.natAbs := by
  let f := Matrix.toLin' A
  have hi : Function.Injective f := Matrix.mulVec_injective_of_det_ne_zero ha
  have h := Submodule.natAbs_det_equiv (LinearMap.range f) (LinearEquiv.ofInjective f hi)
  change (LinearMap.det f).natAbs = _ at h
  rw [← h, LinearMap.det_toLin']

/-- Two points of a cube collide modulo the column lattice. The resulting
vector actually satisfies the stronger l∞ bound without reduction loss. -/
theorem short_vector (A : Mat d) (D : ℕ) (hd : 0 < d) (hD : 0 < D)
    (ha : A.det = (D : ℤ)) :
    ∃ z, A.mulVec z ≠ 0 ∧ mass (A.mulVec z) ^ d ≤ d ^ d * D := by
  let r := Nat.findGreatest (fun n => n ^ d ≤ D) D
  have hr : r ^ d ≤ D := Nat.findGreatest_spec (P := fun n => n ^ d ≤ D) (Nat.zero_le D)
    (show 0 ^ d ≤ D by simp [hd.ne'])
  have hl : D < (r + 1) ^ d := by
    by_contra! h
    exact Nat.findGreatest_is_greatest (P := fun n => n ^ d ≤ D) (Nat.lt_succ_self r)
      ((Nat.le_self_pow hd.ne' _).trans h) h
  let S := LinearMap.range (Matrix.toLin' A)
  have hc : Nat.card (Vec d ⧸ S) = D := by
    rw [column_index A (by rw [ha]; omega), ha, Int.natAbs_natCast]
  let : Finite (Vec d ⧸ S) := Nat.finite_of_card_ne_zero (by omega)
  let : Fintype (Vec d ⧸ S) := Fintype.ofFinite _
  let pt (x : Fin d → Fin (r + 1)) : Vec d := fun i => (x i).val
  obtain ⟨x, y, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun x => (Submodule.Quotient.mk (pt x) : Vec d ⧸ S)) (by
      rw [← Nat.card_eq_fintype_card, hc, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      exact hl)
  obtain ⟨z, hz⟩ := (Submodule.Quotient.eq S).mp he
  change A.mulVec z = pt x - pt y at hz
  refine ⟨z, ?_, ?_⟩ <;> rw [hz]
  · intro h
    apply hne
    funext i
    apply Fin.ext
    exact Int.natCast_inj.mp (congrFun (sub_eq_zero.mp h) i)
  · have h : mass (pt x - pt y) ≤ d * r := by
      calc
        _ ≤ ∑ _ : Fin d, r := by
          apply sum_le_sum
          intro i _
          change ((↑(x i).val : ℤ) - (y i).val).natAbs ≤ r
          omega
        _ = _ := by simp
    exact (Nat.pow_le_pow_left h d).trans (by rw [mul_pow]; gcongr)

private def trial (A : Mat d) (n : ℕ) : Vec d :=
  A.mulVec ((Encodable.decode n : Option (Vec d)).getD 0)

private theorem search_terminates (A : Mat d) (D : ℕ) (hd : 0 < d) (hD : 0 < D)
    (ha : A.det = (D : ℤ)) :
    ∃ n, trial A n ≠ 0 ∧ mass (trial A n) ^ d ≤ allowance d D := by
  obtain ⟨z, hn, hs⟩ := short_vector A D hd hD ha
  refine ⟨Encodable.encode z, ?_⟩
  simp only [trial, Encodable.encodek, Option.getD_some]
  exact ⟨hn, hs.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by positivity)))⟩

def exhaustive : Reducer where
  run A D hd hD ha := trial A (Nat.find (search_terminates A D hd hD ha))
  spec A D hd hD ha := by
    have h := Nat.find_spec (search_terminates A D hd hD ha)
    exact ⟨h.1, ⟨_, rfl⟩, h.2⟩

/-- All data used by the algorithm. In particular, neither `p` nor a divisor
of `M` nor the correct window is supplied. `K = 1` gives the quarter threshold. -/
structure Public where
  N : ℕ
  R : ℕ
  M : ℕ
  a : ℕ
  b : ℕ
  α : ℚ
  K : ℕ
  hn : 0 < N
  hr : 0 < R
  hm : 0 < M
  hnr : N.Coprime R
  hnm : N.Coprime M
  hrm : R.Coprime M
  ha : 0 ≤ α
  hb : α ≤ 1
  hk : 0 < K
  hw : 4 * K ≤ N.sqrt

namespace Public

variable (u : Public)

def B := u.N.sqrt
def s := 4 * u.K
def L := 4 + u.N.size + u.R.size + u.M.size
def rank := 16 * u.L
def k := ⌊(u.rank : ℚ) * u.α⌋₊
def c := (Nat.chineseRemainder (u.hnm.mul_left u.hrm)
  (Nat.chineseRemainder u.hnr 0 u.a).val u.b).val

def center (i : ℕ) := (2 * u.K + 2 * i + 1) * u.B

def hit (p : ℕ) := Int.gcd ((p : ℤ) - u.b) u.M

def scale (j : ℕ) := u.N ^ (u.rank / 2 - j) * u.R ^ (u.rank - j) * u.M ^ (u.k - j)

def divisor (p : ℕ) := p ^ (u.rank / 2) * u.R ^ u.rank * u.hit p ^ u.k

lemma rank_pos : 0 < u.rank := by unfold rank L; omega
lemma s_pos : 0 < u.s := by unfold s; have := u.hk; omega
lemma B_pos : 0 < u.B := u.s_pos.trans_le u.hw
lemma k_le : u.k ≤ u.rank := by
  have h := mul_le_mul_of_nonneg_left u.hb (Nat.cast_nonneg (α := ℚ) u.rank)
  rw [mul_one] at h
  exact Nat.floor_le_of_le h

lemma c_lt : u.c < u.N * u.R * u.M :=
  Nat.chineseRemainder_lt_mul _ _ _ (Nat.mul_pos u.hn u.hr).ne' u.hm.ne'

lemma crt : u.N ∣ u.c ∧ u.c ≡ u.a [MOD u.R] ∧ u.c ≡ u.b [MOD u.M] := by
  let x := Nat.chineseRemainder u.hnr 0 u.a
  have h := (Nat.chineseRemainder (u.hnm.mul_left u.hrm) x.val u.b).property
  exact ⟨Nat.modEq_zero_iff_dvd.mp ((h.1.of_dvd (dvd_mul_right _ _)).trans x.property.1),
    (h.1.of_dvd (dvd_mul_left _ _)).trans x.property.2, h.2⟩

lemma hit_dvd (p : ℕ) : u.hit p ∣ u.M :=
  Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _)

lemma hit_pos (p : ℕ) : 0 < u.hit p := Nat.pos_of_dvd_of_pos (u.hit_dvd p) u.hm

private lemma channel {g m x : ℕ} (hg : g ∣ m) (hx : g ∣ x) (k j : ℕ) :
    g ^ k ∣ m ^ (k - j) * x ^ j :=
  dvd_trans (pow_dvd_pow g (show k ≤ k - j + j by omega))
    (by rw [pow_add]; exact mul_dvd_mul (pow_dvd_pow_of_dvd hg _) (pow_dvd_pow_of_dvd hx _))

/-- The basis polynomial `scale(j) (X-c)^j`, evaluated without expanding. -/
def basisValue (j p : ℕ) : ℤ := u.scale j * ((p : ℤ) - u.c) ^ j

theorem basis_dvd {p : ℕ} (hp : p ∣ u.N) (ha : p ≡ u.a [MOD u.R]) (j : ℕ) :
    (u.divisor p : ℤ) ∣ u.basisValue j p := by
  obtain ⟨hn, hr, hm⟩ := u.crt
  have h1 : p ∣ ((p : ℤ) - u.c).natAbs :=
    Int.natCast_dvd.mp (dvd_sub (dvd_refl _) (Int.natCast_dvd_natCast.mpr (hp.trans hn)))
  have h2 := Int.natCast_dvd.mp (Nat.modEq_iff_dvd.mp (hr.trans ha.symm))
  have h3 : u.hit p ∣ ((p : ℤ) - u.c).natAbs := by
    apply Int.natCast_dvd.mp
    rw [show (p : ℤ) - u.c = (p - (u.b : ℤ)) + (u.b - (u.c : ℤ)) by ring]
    exact dvd_add (Int.gcd_dvd_left _ _) (dvd_trans (Int.gcd_dvd_right _ _)
      (Nat.modEq_iff_dvd.mp hm))
  rw [Int.natCast_dvd, basisValue, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow,
    divisor, scale]
  have hnr := (u.hnr.of_dvd_left hp).pow (u.rank / 2) u.rank
  have hnm := ((u.hnm.of_dvd_left hp).of_dvd_right (u.hit_dvd p)).pow (u.rank / 2) u.k
  have hrm := (u.hrm.of_dvd_right (u.hit_dvd p)).pow u.rank u.k
  apply (hnm.mul_left hrm).mul_dvd_of_dvd_of_dvd
  · apply hnr.mul_dvd_of_dvd_of_dvd
    · exact dvd_trans (channel hp h1 _ j) (mul_dvd_mul_right
        (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
    · exact dvd_trans (channel (dvd_refl _) h2 _ j) (mul_dvd_mul_right
        (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
  · exact dvd_trans (channel (u.hit_dvd p) h3 _ j) (mul_dvd_mul_right (dvd_mul_left _ _) _)

/-- Twice this sum is `n(n+1)`. -/
def T (n : ℕ) := ∑ j ∈ range n, (n - j)

lemma twice_T (n : ℕ) : 2 * T n = n * (n + 1) := by
  induction n with
  | zero => simp [T]
  | succ n ih =>
    have h : T (n + 1) = T n + (n + 1) := by
      simp [T, sum_range_succ']
    rw [h, mul_add, ih]; ring

private lemma sum_drop {k : ℕ} (h : k ≤ d) :
    ∑ j : Fin d, (k - j.val) = T k := by
  rw [Fin.sum_univ_eq_sum_range (fun j => k - j)]
  exact (sum_subset (range_mono h) fun j _ hj => Nat.sub_eq_zero_of_le
    (le_of_not_gt (mt mem_range.mpr hj))).symm

lemma twice_last (n : ℕ) : 2 * T (n - 1) = n * (n - 1) := by
  cases n with
  | zero => simp [T]
  | succ n => simp only [Nat.add_sub_cancel, twice_T, mul_comm n]

def index := u.N ^ T (u.rank / 2) * u.R ^ T u.rank * u.M ^ T u.k

/-- Coefficient `i` of `scale(j) t^(d-1-j) (b X + w)^j`. -/
def coeffMatrix (t b : ℕ) (w : ℤ) : Mat u.rank := Matrix.of fun i j =>
  (u.scale j.val : ℤ) * (t : ℤ) ^ (u.rank - 1 - j.val) *
    (b : ℤ) ^ i.val * w ^ (j.val - i.val) * j.val.choose i.val

theorem triangular_det (t b : ℕ) (w : ℤ) :
    (u.coeffMatrix t b w).det = ((u.index * t ^ T (u.rank - 1) * b ^ T (u.rank - 1) : ℕ) : ℤ) := by
  have ht : (u.coeffMatrix t b w).IsUpperTriangular := by
    intro i j h
    change j.val < i.val at h
    simp [coeffMatrix, Nat.choose_eq_zero_of_lt h]
  have hsum : ∑ i : Fin u.rank, i.val = T (u.rank - 1) := by
    rw [← sum_drop (Nat.sub_le u.rank 1), Fin.sum_univ_eq_sum_range (fun i => i),
      Fin.sum_univ_eq_sum_range (fun i => u.rank - 1 - i)]
    exact (sum_range_reflect (fun i => i) u.rank).symm
  rw [det_of_isUpperTriangular ht]
  simp only [coeffMatrix, Matrix.of_apply, Nat.sub_self, pow_zero, mul_one, Nat.choose_self,
    Nat.cast_one, scale, Nat.cast_mul, Nat.cast_pow, prod_mul_distrib, prod_pow_eq_pow_sum,
    sum_drop (Nat.div_le_self u.rank 2), sum_drop le_rfl, sum_drop u.k_le,
    sum_drop (Nat.sub_le u.rank 1), hsum, index]

/-- Unscaled coefficient lattice, including the CRT shift. -/
theorem basis_det : (u.coeffMatrix 1 1 (-(u.c : ℤ))).det = (u.index : ℤ) := by
  simp [triangular_det]

def matrix (i : ℕ) := u.coeffMatrix u.s u.B ((u.center i : ℤ) - u.s * (u.c : ℤ))
def volume := u.index * u.s ^ T (u.rank - 1) * u.B ^ T (u.rank - 1)

theorem matrix_det (i : ℕ) : (u.matrix i).det = (u.volume : ℤ) :=
  u.triangular_det _ _ _

lemma volume_pos : 0 < u.volume := by
  have := u.hn
  have := u.hr
  have := u.hm
  have := u.s_pos
  have := u.B_pos
  unfold volume index
  positivity

/-! ## The finite threshold -/

noncomputable def lg (n : ℕ) := Real.logb 2 n

private lemma lg_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    lg (a * b) = lg a + lg b := by
  unfold lg
  rw [Nat.cast_mul, Real.logb_mul (by positivity) (by positivity)]

private lemma lg_pow (a n : ℕ) : lg (a ^ n) = n * lg a := by
  unfold lg
  rw [Nat.cast_pow, Real.logb_pow]

private lemma lg_two : lg 2 = 1 := by
  unfold lg
  rw [Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num)]

private lemma lg_mono {a b : ℕ} (ha : 0 < a) (h : a ≤ b) : lg a ≤ lg b :=
  (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (by positivity)
    (by have := ha.trans_le h; positivity)).mpr (by exact_mod_cast h)

private lemma lg_nn {a : ℕ} (ha : 0 < a) : 0 ≤ lg a :=
  Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ a from ha))

private lemma lg_size {a : ℕ} (ha : 0 < a) : lg a ≤ a.size := by
  have h := lg_mono ha (Nat.size_le.mp (le_refl a.size)).le
  rwa [lg_pow, lg_two, mul_one] at h

private lemma lg_rank : lg u.rank ≤ (u.rank : ℝ) / 8 := by
  have h : ∀ n : ℕ, 4 ≤ n → 16 * n ≤ 2 ^ (2 * n) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      rw [Nat.mul_succ, Nat.mul_succ, pow_add]
      omega
  have t := lg_mono u.rank_pos (h u.L (by unfold L; omega))
  rw [lg_pow, lg_two] at t
  unfold rank at *
  push_cast at *
  linarith

/-- Exact net credit; the unknown gcd is only used in the guarantee. -/
noncomputable def score (p : ℕ) :=
  lg u.R + 2 * (u.α : ℝ) * lg (u.hit p) - (u.α : ℝ) ^ 2 * lg u.M

/-- Rounding `k` down loses at most `2d log M` on the hit side; the
linear part of the triangular number costs at most another `d log M`. -/
private lemma round_loss (d k a h m : ℝ) (hd : 0 ≤ d) (hk : 0 ≤ k)
    (h1 : k ≤ d * a) (h2 : d * a < k + 1) (h3 : k ≤ d)
    (hh : 0 ≤ h) (hm : h ≤ m) :
    d ^ 2 * (2 * a * h - a ^ 2 * m) - 3 * d * m ≤ 2 * d * k * h - k * (k + 1) * m := by
  have t1 := mul_le_mul_of_nonneg_right h2.le (show 0 ≤ d * h by positivity)
  have t2 := mul_le_mul_of_nonneg_left hm hd
  have t3 := mul_le_mul_of_nonneg_right h3 (hh.trans hm)
  have t4 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hk h1 2) (hh.trans hm)
  linarith only [t1, t2, t3, t4]

private lemma cast_T (n : ℕ) : (T n : ℝ) = (n : ℝ) * (n + 1) / 2 := by
  have h := congrArg Nat.cast (α := ℕ) (β := ℝ) (twice_T n)
  push_cast at h
  linarith

private lemma cast_half : ((u.rank / 2 : ℕ) : ℝ) = (u.rank : ℝ) / 2 := by
  have h : u.rank / 2 * 2 = u.rank := by unfold rank; omega
  have e := congrArg (Nat.cast : ℕ → ℝ) h
  push_cast at e
  linarith

private lemma cast_prev : ((u.rank - 1 : ℕ) : ℝ) = (u.rank : ℝ) - 1 := by
  rw [Nat.cast_sub u.rank_pos, Nat.cast_one]

private lemma log_index : lg u.index =
    (u.rank / 2 : ℝ) * (u.rank / 2 + 1) / 2 * lg u.N +
    (u.rank : ℝ) * (u.rank + 1) / 2 * lg u.R +
    (u.k : ℝ) * (u.k + 1) / 2 * lg u.M := by
  have := u.hn
  have := u.hr
  have := u.hm
  rw [index, lg_mul (by positivity) (by positivity), lg_mul (by positivity) (by positivity),
    lg_pow, lg_pow, lg_pow, cast_T, cast_T, cast_T, cast_half]

private lemma log_divisor {p : ℕ} (hp : 0 < p) : lg (u.divisor p) =
    (u.rank / 2 : ℝ) * lg p + u.rank * lg u.R + u.k * lg (u.hit p) := by
  have := u.hr
  have := u.hit_pos p
  rw [divisor, lg_mul (by positivity) (by positivity), lg_mul (by positivity) (by positivity),
    lg_pow, lg_pow, lg_pow, cast_half]

theorem weighted_bound {p : ℕ} (hp : 0 < p) :
    (u.rank : ℝ) ^ 2 * (u.score p + lg p - lg u.N / 4) - 3 * u.rank * (u.L : ℝ) ≤
      2 * u.rank * lg (u.divisor p) - 2 * lg u.index := by
  have hk1 : (u.k : ℝ) ≤ u.rank * (u.α : ℝ) := by
    have := u.ha
    exact_mod_cast (Nat.floor_le (show (0 : ℚ) ≤ u.rank * u.α by positivity))
  have hk2 : u.rank * (u.α : ℝ) < u.k + 1 := by
    exact_mod_cast Nat.lt_floor_add_one ((u.rank : ℚ) * u.α)
  have loss := round_loss u.rank u.k u.α (lg (u.hit p)) (lg u.M) (by positivity)
    (by positivity) hk1 hk2 (by exact_mod_cast u.k_le) (lg_nn (u.hit_pos p))
    (lg_mono (u.hit_pos p) (Nat.le_of_dvd u.hm (u.hit_dvd p)))
  have budget : lg u.N / 2 + lg u.R + 3 * lg u.M ≤ 3 * u.L := by
    unfold L
    push_cast
    linarith [lg_size u.hn, lg_size u.hr, lg_size u.hm, lg_nn u.hn, lg_nn u.hr]
  have hb := mul_le_mul_of_nonneg_left budget (Nat.cast_nonneg (α := ℝ) u.rank)
  rw [log_divisor u hp, log_index, score]
  linarith only [loss, hb]

/-- A clean sufficient condition on the unobserved gcd. -/
theorem score_of_hit {p : ℕ} (h : (u.α : ℝ) * lg u.M ≤ lg (u.hit p)) :
    lg u.R + (u.α : ℝ) ^ 2 * lg u.M ≤ u.score p := by
  have ha : (0 : ℝ) ≤ u.α := by exact_mod_cast u.ha
  unfold score
  linarith [mul_le_mul_of_nonneg_left h ha]

/-- No primality needed. These are the proof obligations for a hidden factor. -/
structure Good (p : ℕ) : Prop where
  nontrivial : 1 < p
  proper : p < u.N
  divides : p ∣ u.N
  lower : u.N ≤ (2 * p) ^ 2
  upper : p ≤ u.B
  known : p ≡ u.a [MOD u.R]
  credit : lg u.N / 4 - lg u.K ≤ u.score p

variable {p : ℕ}

private lemma credit_window (h : u.Good p) :
    lg u.B - lg u.s + 1 ≤ u.score p + lg p - lg u.N / 4 := by
  have hb := lg_mono (pow_pos u.B_pos 2) (Nat.le_sqrt'.mp (le_refl u.B))
  have hl := lg_mono u.hn h.lower
  rw [lg_pow] at hb hl
  rw [lg_mul (by decide) (by have := h.nontrivial; omega), lg_two] at hl
  have hs : lg u.s = 2 + lg u.K := by
    rw [s, lg_mul (by decide) u.hk, show 4 = 2 ^ 2 by decide, lg_pow, lg_two]
    norm_num
  rw [hs]
  norm_num at hb hl
  linarith only [hb, hl, h.credit]

/-- After clearing the window scale, even the rounded-up reduction allowance
is strictly below the guaranteed multiple. -/
theorem threshold (h : u.Good p) :
    allowance u.rank u.volume < (u.s ^ (u.rank - 1) * u.divisor p) ^ u.rank := by
  have hp := Nat.zero_lt_of_lt h.nontrivial
  have hd := u.rank_pos
  have hs := u.s_pos
  have hb := u.B_pos
  have hi : 0 < u.index := by
    have := u.hn
    have := u.hr
    have := u.hm
    unfold index
    positivity
  have hg : 0 < u.divisor p := by
    have := u.hr
    have := u.hit_pos p
    unfold divisor
    positivity
  have hv := u.volume_pos
  apply lt_of_not_ge
  intro hle
  have t := lg_mono (by positivity) hle
  rw [allowance, lg_mul (by positivity) hv, lg_mul (by positivity) (by positivity), lg_pow,
    lg_pow, lg_pow, lg_two, lg_mul (by positivity) hg, lg_pow, volume,
    lg_mul (by positivity) (by positivity), lg_mul hi (by positivity), lg_pow, lg_pow,
    cast_T, cast_prev, Nat.cast_pow, cast_half] at t
  have a := u.weighted_bound hp
  have b := mul_le_mul_of_nonneg_left (u.credit_window h) (sq_nonneg (u.rank : ℝ))
  have c := mul_le_mul_of_nonneg_left u.lg_rank (Nat.cast_nonneg (α := ℝ) u.rank)
  have e := mul_le_mul_of_nonneg_left (lg_mono hs u.hw) (Nat.cast_nonneg (α := ℝ) u.rank)
  change (u.rank : ℝ) * lg u.s ≤ u.rank * lg u.B at e
  have f : (u.rank : ℝ) * (u.L : ℝ) = (u.rank : ℝ) ^ 2 / 16 := by
    unfold rank; push_cast; ring
  have g : 0 < (u.rank : ℝ) ^ 2 := by positivity
  linarith only [a, b, c, e, f, g, t]

/-! ## Integral evaluation on the windows -/

def offset (i x : ℕ) : ℤ := u.s * (x : ℤ) - u.center i

/-- Integer window coverage, including both endpoints. -/
theorem cover (h : u.Good p) : ∃ i < u.K, (u.offset i p).natAbs ≤ u.B := by
  have hk := u.hk
  have hb := u.B_pos
  have h0 : u.B ≤ 2 * p := by
    have hh := (Nat.le_sqrt'.mp (le_refl u.B)).trans h.lower
    by_contra! hh'
    exact (Nat.pow_lt_pow_left hh' (by decide : 2 ≠ 0)).not_ge hh
  have l : 2 * u.K * u.B ≤ u.s * p := by
    unfold s
    nlinarith only [Nat.mul_le_mul_left (2 * u.K) h0]
  have r : u.s * p ≤ 4 * u.K * u.B := Nat.mul_le_mul_left _ h.upper
  let y := u.s * p - 2 * u.K * u.B
  let i := min (y / (2 * u.B)) (u.K - 1)
  have hi : i < u.K := by unfold i; omega
  have lo : i * (2 * u.B) ≤ y :=
    (Nat.mul_le_mul_right _ (min_le_left _ _)).trans (Nat.div_mul_le_self _ _)
  have up : y ≤ (i + 1) * (2 * u.B) := by
    unfold i
    rcases le_total (y / (2 * u.B)) (u.K - 1) with he | he
    · rw [min_eq_left he, mul_comm]
      exact (Nat.lt_mul_div_succ y (by positivity : 0 < 2 * u.B)).le
    · rw [min_eq_right he, Nat.sub_add_cancel hk]
      unfold y
      rw [Nat.sub_le_iff_le_add]
      exact r.trans (by ring_nf; exact le_rfl)
  have eq : u.center i = 2 * u.K * u.B + i * (2 * u.B) + u.B := by unfold center; ring
  rw [add_mul, one_mul] at up
  refine ⟨i, hi, ?_⟩
  rw [offset, ← Nat.cast_mul, eq]
  unfold y at lo up
  omega

end Public

/-- Homogenized evaluation. This is `B^(d-1)` times the coefficient
polynomial at `y/B`. -/
def value (B : ℕ) (v : Vec d) (y : ℤ) :=
  ∑ i, v i * y ^ i.val * (B : ℤ) ^ (d - 1 - i.val)

theorem value_bound (B : ℕ) (v : Vec d) {y : ℤ} (hy : y.natAbs ≤ B) :
    (value B v y).natAbs ≤ mass v * B ^ (d - 1) := by
  unfold value mass
  rw [Finset.sum_mul]
  refine (Int.natAbs_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  calc
    _ ≤ (v i).natAbs * B ^ i.val * B ^ (d - 1 - i.val) := by gcongr
    _ = _ := by rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega : i.val ≤ d - 1)]

private lemma binomial (j : Fin d) (B : ℕ) (y w : ℤ) :
    (∑ i : Fin d, (B : ℤ) ^ i.val * w ^ (j.val - i.val) * j.val.choose i.val *
      y ^ i.val * (B : ℤ) ^ (d - 1 - i.val)) =
      (B : ℤ) ^ (d - 1) * (y + w) ^ j.val := by
  rw [add_pow, Finset.mul_sum]
  rw [sum_subset (range_mono (show j.val + 1 ≤ d from j.isLt)) (f := fun i =>
    (B : ℤ) ^ (d - 1) * (y ^ i * w ^ (j.val - i) * j.val.choose i)) (by
      intro i _ hi
      rw [Nat.choose_eq_zero_of_lt (by simp at hi; omega : j.val < i)]
      simp)]
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  have h : (B : ℤ) ^ i.val * (B : ℤ) ^ (d - 1 - i.val) = B ^ (d - 1) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega : i.val ≤ d - 1)]
  rw [← h]
  ring

namespace Public

variable (u : Public) {p : ℕ}

/-- The ordinary shifted polynomial, recovered from a lattice combination. -/
def combination (z : Vec u.rank) (x : ℕ) := ∑ j, z j * u.basisValue j.val x

theorem combination_dvd (h : u.Good p) (z : Vec u.rank) :
    (u.divisor p : ℤ) ∣ u.combination z p :=
  Finset.dvd_sum fun _ _ => dvd_mul_of_dvd_right (u.basis_dvd h.divides h.known _) _

theorem evaluation (i x : ℕ) (z : Vec u.rank) :
    value u.B ((u.matrix i).mulVec z) (u.offset i x) =
      (u.B : ℤ) ^ (u.rank - 1) * (u.s : ℤ) ^ (u.rank - 1) * u.combination z x := by
  let w := (u.center i : ℤ) - u.s * (u.c : ℤ)
  let y := u.offset i x
  have he : y + w = u.s * ((x : ℤ) - u.c) := by unfold y w offset; ring
  unfold value combination
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  let a := (u.scale j.val : ℤ) * (u.s : ℤ) ^ (u.rank - 1 - j.val) * z j
  calc
    _ = a * (∑ l : Fin u.rank, (u.B : ℤ) ^ l.val * w ^ (j.val - l.val) *
        j.val.choose l.val * y ^ l.val * (u.B : ℤ) ^ (u.rank - 1 - l.val)) := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun l _ => ?_
      simp only [matrix, coeffMatrix, Matrix.of_apply, a, w, y]
      ring
    _ = _ := by
      rw [binomial, he, mul_pow]
      have hs : (u.s : ℤ) ^ (u.rank - 1 - j.val) * (u.s : ℤ) ^ j.val =
          (u.s : ℤ) ^ (u.rank - 1) := by
        rw [← pow_add, Nat.sub_add_cancel (by omega : j.val ≤ u.rank - 1)]
      rw [← hs]
      unfold a basisValue
      ring

def vector (red : Reducer) (i : ℕ) :=
  red.run (u.matrix i) u.volume u.rank_pos u.volume_pos (u.matrix_det i)

theorem vanishing (red : Reducer) (h : u.Good p) {i : ℕ} (hi : (u.offset i p).natAbs ≤ u.B) :
    u.vector red i ≠ 0 ∧ value u.B (u.vector red i) (u.offset i p) = 0 := by
  obtain ⟨hne, ⟨z, hz⟩, hs⟩ := red.spec _ _ u.rank_pos u.volume_pos (u.matrix_det i)
  change (u.matrix i).mulVec z = u.vector red i at hz
  change mass (u.vector red i) ^ u.rank ≤ _ at hs
  have ht := (Nat.pow_lt_pow_iff_left u.rank_pos.ne').mp (hs.trans_lt (u.threshold h))
  have hv := value_bound _ (u.vector red i) hi
  have hd := u.combination_dvd h z
  rw [← hz, evaluation, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow,
    Int.natAbs_natCast, Int.natAbs_natCast] at hv
  have hz0 : u.combination z p = 0 := by
    by_contra hn
    have hl := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natCast_dvd.mp hd)
    have hp := u.B_pos
    rw [hz, mul_assoc, mul_comm (mass _)] at hv
    exact (Nat.mul_lt_mul_of_pos_left (ht.trans_le (Nat.mul_le_mul_left _ hl))
      (pow_pos hp _)).not_ge hv
  refine ⟨hne, ?_⟩
  rw [← hz, evaluation, hz0, mul_zero]

end Public

/-! ## Exact root search by dyadic subdivision

An interval can be discarded if neither endpoint is a root and no forward
difference strictly changes sign between the endpoints. Starting with the
identically zero d-th difference, each lower difference is then monotone
on the interval. We compute differences by the binomial sum, not by an
exponential recursion. A live interval contains a real root of a nonzero
difference polynomial, giving a quadratic bound on the width of each level.
-/

namespace Roots

open Polynomial

variable {f : ℕ → ℤ} {l r x : ℕ}

def jet (f : ℕ → ℤ) (j x : ℕ) : ℤ :=
  ∑ k ∈ range (j + 1), ((-1 : ℤ) ^ (j - k) * j.choose k) * f (x + k)

private lemma jet_eq (f : ℕ → ℤ) (j x : ℕ) :
    jet f j x = (fwdDiff 1)^[j] f x := by
  simp [jet, fwdDiff_iter_eq_sum_shift]

lemma jet_succ (f : ℕ → ℤ) (j x : ℕ) :
    jet f (j + 1) x = jet f j (x + 1) - jet f j x := by
  simp only [jet_eq, Function.iterate_succ_apply', fwdDiff]

lemma jet_zero (f : ℕ → ℤ) : jet f 0 = f := funext fun x => jet_eq f 0 x

def Live (f : ℕ → ℤ) (d l r : ℕ) : Prop :=
  f l = 0 ∨ f r = 0 ∨ ∃ j ∈ range d, jet f j l * jet f j r < 0

instance (f : ℕ → ℤ) (d l r : ℕ) : Decidable (Live f d l r) := by
  unfold Live
  infer_instance

private lemma ordered {g : ℕ → ℤ} (hl : l ≤ x) (hr : x ≤ r)
    (h : ∀ y, l ≤ y → y < r → g y ≤ g (y + 1)) :
    g l ≤ g x ∧ g x ≤ g r := by
  have mono : ∀ a b, l ≤ a → a ≤ b → b ≤ r → g a ≤ g b := by
    intro a b ha hab hb
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b hab ih => exact (ih (by omega)).trans (h b (by omega) hb)
  exact ⟨mono l x le_rfl hl hr, mono x r hl hr le_rfl⟩

theorem live_of_root (hz : jet f d = 0) (hl : l ≤ x) (hr : x ≤ r) (hx : f x = 0) :
    Live f d l r := by
  by_contra h
  unfold Live at h
  push Not at h
  have between (j : ℕ) (hj : j ≤ d) : ∀ y, l ≤ y → y ≤ r →
      min (jet f j l) (jet f j r) ≤ jet f j y ∧
        jet f j y ≤ max (jet f j l) (jet f j r) := by
    induction hj using Nat.decreasingInduction with
    | self => simp [hz]
    | of_succ j hj ih =>
      intro y hy hy'
      have sign : 0 ≤ jet f (j + 1) l * jet f (j + 1) r := by
        rcases (show j + 1 ≤ d from hj).eq_or_lt with he | ht
        · simp [he, hz]
        · exact h.2.2 _ (mem_range.mpr ht)
      rcases mul_nonneg_iff.mp sign with ⟨a, b⟩ | ⟨a, b⟩
      · have w := ordered (g := jet f j) hy hy' fun z hz1 hz2 => by
          have t := ih z hz1 hz2.le
          rw [jet_succ f j z] at t
          omega
        omega
      · have w := ordered (g := fun z => -jet f j z) hy hy' fun z hz1 hz2 => by
          have t := ih z hz1 hz2.le
          rw [jet_succ f j z] at t
          omega
        omega
  have w := between 0 (Nat.zero_le d) x hl hr
  rw [jet_zero] at w
  by_cases hd : d = 0
  · rw [hd, jet_zero] at hz
    exact h.1 (congrFun hz l)
  have a := h.2.2 0 (mem_range.mpr (Nat.pos_of_ne_zero hd))
  rw [jet_zero] at a
  rcases lt_or_gt_of_ne h.1 with h1 | h1
  · exact (mul_neg_of_neg_of_pos h1 (by omega : 0 < f r)).not_ge a
  · exact (mul_neg_of_pos_of_neg h1 (by omega : f r < 0)).not_ge a

def left (n i : ℕ) := i * 2 ^ n
def right (n i : ℕ) := (i + 1) * 2 ^ n - 1

/-- Surviving prefixes after `m` splits with `n` bits remaining. -/
def boxes (f : ℕ → ℤ) (d : ℕ) : ℕ → ℕ → Finset ℕ
  | _, 0 => {0}
  | n, m + 1 =>
    ((boxes f d (n + 1) m).biUnion fun i => {2 * i, 2 * i + 1}).filter
      fun i => Live f d (left n i) (right n i)

def search (f : ℕ → ℤ) (d bits : ℕ) :=
  (boxes f d 0 bits).filter fun x => f x = 0

private lemma boxes_mem (hz : jet f d = 0) (hx : f x = 0) (n m : ℕ)
    (hb : x < 2 ^ (n + m)) : x / 2 ^ n ∈ boxes f d n m := by
  induction m generalizing n with
  | zero => simp [boxes, Nat.div_eq_of_lt (by simpa using hb : x < 2 ^ n)]
  | succ m ih =>
    rw [boxes, mem_filter]
    have h := ih (n + 1) (by rwa [show n + 1 + m = n + (m + 1) by omega])
    rw [pow_succ, ← Nat.div_div_eq_div_mul] at h
    refine ⟨mem_biUnion.mpr ⟨_, h, ?_⟩, live_of_root hz (Nat.div_mul_le_self _ _) ?_ hx⟩
    · simp only [mem_insert, mem_singleton]; omega
    · unfold right
      rw [mul_comm]
      exact Nat.le_sub_one_of_lt (Nat.lt_mul_div_succ x (by positivity))

variable {P : ℝ[X]}

def Models (P : ℝ[X]) (f : ℕ → ℤ) := ∀ x : ℕ, P.eval (x : ℝ) = (f x : ℝ)

private lemma jet_cast (hf : Models P f) (j x : ℕ) :
    (jet f j x : ℝ) = (fwdDiff 1)^[j] P.eval (x : ℝ) := by
  induction j generalizing x with
  | zero => rw [jet_zero]; exact (hf x).symm
  | succ j ih =>
    rw [jet_succ, Int.cast_sub, ih, ih, Function.iterate_succ_apply']
    simp [fwdDiff]

theorem search_mem (hf : Models P f) (hp : P.natDegree < d)
    {bits : ℕ} (hb : x < 2 ^ bits) (hx : f x = 0) : x ∈ search f d bits := by
  have hz : jet f d = 0 := by
    funext i
    apply Int.cast_injective (α := ℝ)
    rw [jet_cast hf, Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hp]
    simp
  exact mem_filter.mpr ⟨by simpa using boxes_mem hz hx 0 bits (by simpa using hb), hx⟩

private noncomputable def diffPoly (P : ℝ[X]) : ℕ → ℝ[X]
  | 0 => P
  | j + 1 => (diffPoly P j).comp (X + C 1) - diffPoly P j

private lemma diff_model (hf : Models P f) (j : ℕ) : Models (diffPoly P j) (jet f j) := by
  induction j with
  | zero => rw [diffPoly, jet_zero]; exact hf
  | succ j ih =>
    intro x
    rw [diffPoly, eval_sub, eval_comp, eval_add, eval_X, eval_C, ← Nat.cast_succ, ih, ih,
      jet_succ, Int.cast_sub]

private lemma diff_degree (P : ℝ[X]) (j : ℕ) : (diffPoly P j).natDegree ≤ P.natDegree := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [diffPoly]
    refine (natDegree_sub_le _ _).trans ?_
    rwa [natDegree_comp, natDegree_X_add_C, mul_one, max_self]

private lemma live_root (hf : Models P f) (hne : P ≠ 0) (hd : 0 < d) (hlr : l ≤ r)
    (h : Live f d l r) : ∃ j ∈ range d, ∃ t ∈ (diffPoly P j).roots,
      (l : ℝ) ≤ t ∧ t ≤ r := by
  have hlr' : (l : ℝ) ≤ r := by exact_mod_cast hlr
  rcases h with h | h | ⟨j, hj, hs⟩
  · refine ⟨0, mem_range.mpr hd, l, (mem_roots hne).mpr ?_, le_rfl, hlr'⟩
    rw [IsRoot.def, hf, h, Int.cast_zero]
  · refine ⟨0, mem_range.mpr hd, r, (mem_roots hne).mpr ?_, hlr', le_rfl⟩
    rw [IsRoot.def, hf, h, Int.cast_zero]
  let Q := diffPoly P j
  have hc : Q.eval (l : ℝ) * Q.eval (r : ℝ) < 0 := by
    rw [diff_model hf, diff_model hf]
    exact_mod_cast hs
  have hq : Q ≠ 0 := by intro hq; simp [hq] at hc
  have root : (0 : ℝ) ∈ Q.eval '' Set.Icc (l : ℝ) r := by
    rcases mul_neg_iff.mp hc with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · exact intermediate_value_Icc' hlr' Q.continuous.continuousOn ⟨hr.le, hl.le⟩
    · exact intermediate_value_Icc hlr' Q.continuous.continuousOn ⟨hl.le, hr.le⟩
  obtain ⟨t, ht, ht0⟩ := root
  exact ⟨j, hj, t, (mem_roots hq).mpr ht0, ht⟩

/-- At most `d²` intervals survive any one level, independently of the
length of the integer interval. Each is split into just two children. -/
theorem boxes_card (hf : Models P f) (hne : P ≠ 0) (hp : P.natDegree < d) (n m : ℕ) :
    (boxes f d n m).card ≤ d ^ 2 := by
  classical
  have hd := Nat.zero_lt_of_lt hp
  cases m with
  | zero => simpa [boxes] using (show 1 ≤ d ^ 2 from Nat.pow_pos hd)
  | succ m =>
    let roots := (range d).biUnion fun j => (diffPoly P j).roots.toFinset
    let code (t : ℝ) := ⌊t / (↑(2 ^ n : ℕ) : ℝ)⌋₊
    have hcard : roots.card ≤ d ^ 2 := by
      apply le_trans (card_biUnion_le_card_mul _ _ d fun j _ =>
        ((Multiset.toFinset_card_le _).trans (card_roots' _)).trans
          ((diff_degree P j).trans hp.le))
      rw [card_range, sq]
    refine le_trans (card_le_card (t := roots.image code) ?_) (card_image_le.trans hcard)
    intro i hi
    rw [boxes, mem_filter] at hi
    have hpow : 0 < (2 : ℕ) ^ n := by positivity
    have ht : left n i ≤ right n i := by unfold left right; rw [add_mul, one_mul]; omega
    obtain ⟨j, hj, t, htr, hl, hr⟩ := live_root hf hne hd ht hi.2
    refine mem_image.mpr ⟨t, mem_biUnion.mpr ⟨j, hj, Multiset.mem_toFinset.mpr htr⟩, ?_⟩
    have hpow' : (0 : ℝ) < ↑(2 ^ n : ℕ) := by positivity
    apply (Nat.floor_eq_iff (div_nonneg ((Nat.cast_nonneg _).trans hl) hpow'.le)).mpr
    constructor
    · rw [le_div_iff₀ hpow', ← Nat.cast_mul]
      exact hl
    · rw [div_lt_iff₀ hpow', ← Nat.cast_succ, ← Nat.cast_mul]
      exact hr.trans_lt (by exact_mod_cast Nat.sub_lt (by positivity) (by decide : 0 < 1))

theorem search_card (hf : Models P f) (hne : P ≠ 0) (bits : ℕ) :
    (search f d bits).card ≤ P.natDegree := by
  classical
  refine le_trans (card_le_card_of_injOn (t := P.roots.toFinset) (fun x => (x : ℝ)) ?_
    (fun _ _ _ _ h => Nat.cast_injective h)) ((Multiset.toFinset_card_le _).trans (card_roots' _))
  intro x hx
  rw [mem_coe, Multiset.mem_toFinset, mem_roots hne, IsRoot.def, hf, (mem_filter.mp hx).2,
    Int.cast_zero]

end Roots

namespace Public

open Polynomial

variable (u : Public) {p : ℕ}

/-- Integer-only evaluation function passed to dyadic search. -/
def test (v : Vec u.rank) (i x : ℕ) := value u.B v (u.offset i x)

/-- This polynomial is used only in the proof, never to compute roots. -/
noncomputable def poly (v : Vec u.rank) (i : ℕ) : ℝ[X] :=
  (∑ j : Fin u.rank, C ((v j : ℝ) * (u.B : ℝ) ^ (u.rank - 1 - j.val)) * X ^ j.val).comp
    (C (u.s : ℝ) * X - C (u.center i : ℝ))

theorem models (v : Vec u.rank) (i : ℕ) : Roots.Models (u.poly v i) (u.test v i) := by
  intro x
  simp only [poly, eval_comp, eval_sub, eval_mul, eval_X, eval_C, eval_finsetSum,
    eval_pow, test, value, offset]
  push_cast
  refine sum_congr rfl fun j _ => ?_
  ring

private lemma degree_inner (i : ℕ) :
    (C (u.s : ℝ) * X - C (u.center i : ℝ)).natDegree = 1 := by
  have := u.s_pos
  rw [natDegree_sub_C, natDegree_C_mul_X _ (by positivity)]

theorem degree_bound (v : Vec u.rank) (i : ℕ) :
    (u.poly v i).natDegree < u.rank := by
  rw [poly, natDegree_comp, degree_inner, mul_one]
  apply Nat.lt_of_le_of_lt _ (Nat.sub_lt u.rank_pos (by decide : 0 < 1))
  exact natDegree_sum_le_of_forall_le _ _ fun j _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (by omega)

theorem poly_ne {v : Vec u.rank} (hv : v ≠ 0) (i : ℕ) : u.poly v i ≠ 0 := by
  rw [poly, ne_eq, comp_eq_zero_iff]
  rintro (hz | ⟨_, he⟩)
  · apply hv
    funext j
    have h := congrArg (fun P : ℝ[X] => P.coeff j.val) hz
    simp only [finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero, Fin.val_inj,
      sum_ite_eq, mem_univ, ite_true] at h
    have := u.B_pos
    exact Int.cast_injective (α := ℝ) (by
      rw [Pi.zero_apply, Int.cast_zero]
      exact (mul_eq_zero.mp h).resolve_right (by positivity))
  · have t := congrArg natDegree he
    rw [degree_inner, natDegree_C] at t
    contradiction

/-- Each window uses only one reduced vector, without inspecting the hidden
factor. Each search level has at most `rank²` live dyadic intervals. -/
theorem level_bound (red : Reducer) (i n m : ℕ) :
    (Roots.boxes (u.test (u.vector red i) i) u.rank n m).card ≤ u.rank ^ 2 :=
  Roots.boxes_card (u.models _ _) (u.poly_ne
    (red.spec _ _ u.rank_pos u.volume_pos (u.matrix_det i)).1 i) (u.degree_bound _ _) n m

def candidates (red : Reducer) : Finset ℕ :=
  (range u.K).biUnion fun i =>
    Roots.search (u.test (u.vector red i) i) u.rank u.B.size

theorem candidates_card (red : Reducer) :
    (u.candidates red).card ≤ u.K * (u.rank - 1) := by
  unfold candidates
  refine (card_biUnion_le_card_mul _ _ (u.rank - 1) ?_).trans (by rw [card_range])
  intro i _
  have hv := (red.spec _ _ u.rank_pos u.volume_pos (u.matrix_det i)).1
  exact (Roots.search_card (u.models _ _) (u.poly_ne hv i) _).trans
    (Nat.le_sub_one_of_lt (u.degree_bound _ _))

def recoverWith (red : Reducer) :=
  (u.candidates red).filter fun x => 1 < x ∧ x < u.N ∧ x ∣ u.N

theorem recoverWith_correct (red : Reducer) (h : u.Good p) : p ∈ u.recoverWith red := by
  obtain ⟨i, hi, ho⟩ := u.cover h
  refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨i, mem_range.mpr hi, ?_⟩, h.nontrivial, h.proper,
    h.divides⟩
  exact Roots.search_mem (u.models _ _) (u.degree_bound _ _)
    (h.upper.trans_lt (Nat.size_le.mp le_rfl)) (u.vanishing red h ho).2

def recover := u.recoverWith exhaustive

theorem recover_correct (h : u.Good p) : p ∈ u.recover := u.recoverWith_correct exhaustive h

def factorWith (red : Reducer) := (u.recoverWith red).sup id

theorem factor_spec (red : Reducer) (h : ∃ p, u.Good p) :
    1 < u.factorWith red ∧ u.factorWith red < u.N ∧ u.factorWith red ∣ u.N := by
  obtain ⟨p, hp⟩ := h
  have hs : (u.recoverWith red).Nonempty := ⟨p, u.recoverWith_correct red hp⟩
  have hm : u.factorWith red ∈ u.recoverWith red := by
    simpa [factorWith] using sup_mem_of_nonempty (f := id) hs
  exact (mem_filter.mp hm).2

/-- The original noisy-gcd condition, stated with real powers. -/
theorem noisy_credit (hh : (u.M : ℝ) ^ (u.α : ℝ) ≤ u.hit p)
    (hs : (u.N : ℝ) ^ (1 / 4 : ℝ) ≤ (u.K : ℝ) * u.R * (u.M : ℝ) ^ ((u.α : ℝ) ^ 2)) :
    lg u.N / 4 - lg u.K ≤ u.score p := by
  have := u.hn
  have := u.hr
  have := u.hm
  have := u.hk
  have := u.hit_pos p
  have h1 := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (by positivity)
    (by positivity)).mpr hh
  have h2 := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (by positivity)
    (by positivity)).mpr hs
  rw [Real.logb_rpow_eq_mul_logb_of_pos (by positivity)] at h1
  rw [Real.logb_rpow_eq_mul_logb_of_pos (by positivity),
    Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity),
    Real.logb_rpow_eq_mul_logb_of_pos (by positivity)] at h2
  apply le_trans _ (u.score_of_hit h1)
  unfold lg
  linarith only [h2]

/-- Public-data recovery under the single known residue and noisy-residue
promise. For one window the right side in `hs` is `R M^(α²)`. -/
theorem noisy_recovery (hp : 1 < p) (hlt : p < u.N) (hd : p ∣ u.N)
    (hl : u.N ≤ (2 * p) ^ 2) (hu : p ^ 2 ≤ u.N) (ha : p ≡ u.a [MOD u.R])
    (hh : (u.M : ℝ) ^ (u.α : ℝ) ≤ u.hit p)
    (hs : (u.N : ℝ) ^ (1 / 4 : ℝ) ≤ (u.K : ℝ) * u.R * (u.M : ℝ) ^ ((u.α : ℝ) ^ 2)) :
    p ∈ u.recover :=
  u.recover_correct ⟨hp, hlt, hd, hl, Nat.le_sqrt'.mpr hu, ha, u.noisy_credit hh hs⟩

/-! ## Bit bounds for the interface to reduction -/

private def Fits (x n : ℕ) := x ≤ 2 ^ n

private lemma Fits.mono {x n m : ℕ} (hx : Fits x n) (h : n ≤ m) : Fits x m :=
  le_trans hx (Nat.pow_le_pow_right (by decide) h)

private lemma Fits.of_le {x y n : ℕ} (hy : Fits y n) (h : x ≤ y) : Fits x n := le_trans h hy

private lemma Fits.mul {x y n m : ℕ} (hx : Fits x n) (hy : Fits y m) : Fits (x * y) (n + m) :=
  (Nat.mul_le_mul hx hy).trans (pow_add _ _ _).symm.le

private lemma Fits.power {x n j k : ℕ} (hx : Fits x n) (h : j ≤ k) : Fits (x ^ j) (n * k) := by
  unfold Fits
  rw [pow_mul]
  exact (Nat.pow_le_pow_left hx j).trans (Nat.pow_le_pow_right (by positivity) h)

private lemma Fits.add {x y n : ℕ} (hx : Fits x n) (hy : Fits y n) : Fits (x + y) (n + 1) := by
  unfold Fits at *
  rw [pow_succ]
  omega

private lemma Fits.bits {x n : ℕ} (h : Fits x n) : x.size ≤ n + 1 :=
  (Nat.size_le_size h).trans Nat.size_pow.le

private lemma fits_size (x : ℕ) : Fits x x.size := (Nat.size_le.mp le_rfl).le

private lemma fits_N : Fits u.N u.L := (fits_size _).mono (by unfold L; omega)
private lemma fits_R : Fits u.R u.L := (fits_size _).mono (by unfold L; omega)
private lemma fits_M : Fits u.M u.L := (fits_size _).mono (by unfold L; omega)
private lemma fits_B : Fits u.B u.L := u.fits_N.of_le (Nat.sqrt_le_self _)
private lemma fits_s : Fits u.s u.L := u.fits_B.of_le u.hw
private lemma fits_c : Fits u.c u.L :=
  (((fits_size u.N).mul (fits_size u.R)).mul (fits_size u.M)).mono
    (by unfold L; omega) |>.of_le u.c_lt.le

private lemma fits_center {i : ℕ} (hi : i < u.K) : Fits (u.center i) (u.L + u.L) :=
  (u.fits_s.of_le (show 2 * u.K + 2 * i + 1 ≤ u.s by unfold s; omega)).mul u.fits_B

private lemma fits_shift {i : ℕ} (hi : i < u.K) :
    Fits ((u.center i : ℤ) - u.s * (u.c : ℤ)).natAbs (3 * u.L) := by
  have h := ((u.fits_center hi).add (u.fits_s.mul u.fits_c)).mono
    (show u.L + u.L + 1 ≤ 3 * u.L by unfold L; omega)
  apply h.of_le
  simpa only [Int.natAbs_mul, Int.natAbs_natCast] using
    Int.natAbs_sub_le (u.center i) ((u.s : ℤ) * u.c)

private lemma fits_scale (j : ℕ) : Fits (u.scale j) (3 * u.L * u.rank) := by
  refine (((u.fits_N.power (show u.rank / 2 - j ≤ u.rank by omega)).mul
    (u.fits_R.power (Nat.sub_le u.rank j))).mul
      (u.fits_M.power ((Nat.sub_le u.k j).trans u.k_le))).mono ?_
  exact le_of_eq (by ring)

theorem entry_bits {i : ℕ} (hi : i < u.K) (l j : Fin u.rank) :
    ((u.matrix i l j).natAbs).size ≤ 9 * u.L * u.rank + 1 := by
  simp only [matrix, coeffMatrix, Matrix.of_apply, Int.natAbs_mul, Int.natAbs_pow,
    Int.natAbs_natCast]
  have hb : Fits (j.val.choose l.val) u.rank :=
    Fits.mono (Nat.choose_le_two_pow _ _) j.isLt.le
  have h := ((((u.fits_scale j.val).mul
    (u.fits_s.power (show u.rank - 1 - j.val ≤ u.rank by omega))).mul
    (u.fits_B.power l.isLt.le)).mul
    ((u.fits_shift hi).power (show j.val - l.val ≤ u.rank by omega))).mul hb
  apply Fits.bits
  apply h.mono
  have hl : 0 < u.L := by unfold L; omega
  linarith only [Nat.le_mul_of_pos_left u.rank hl]

private lemma tri_le {m : ℕ} (hm : m ≤ d) : T m ≤ d ^ 2 := by
  calc
    T m ≤ ∑ _ ∈ range m, d := sum_le_sum fun _ _ => (Nat.sub_le _ _).trans hm
    _ = m * d := by simp
    _ ≤ d ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hm

private lemma fits_volume : Fits u.volume (5 * u.L * u.rank ^ 2) := by
  have h := ((((u.fits_N.power (tri_le (Nat.div_le_self u.rank 2))).mul
    (u.fits_R.power (tri_le (le_refl u.rank)))).mul (u.fits_M.power (tri_le u.k_le))).mul
    (u.fits_s.power (tri_le (Nat.sub_le u.rank 1)))).mul
    (u.fits_B.power (tri_le (Nat.sub_le u.rank 1)))
  exact h.mono (le_of_eq (by ring))

theorem volume_bits : u.volume.size ≤ 5 * u.L * u.rank ^ 2 + 1 := u.fits_volume.bits

theorem vector_bits (red : Reducer) (i : ℕ) :
    (mass (u.vector red i)).size ≤ 7 * u.L * u.rank + 1 := by
  have h := (red.spec _ _ u.rank_pos u.volume_pos (u.matrix_det i)).2.2
  have h1 : Fits u.rank u.rank := Nat.lt_two_pow_self.le
  have h2 : Fits (2 ^ ((u.rank / 2) ^ 2)) (u.rank ^ 2) :=
    Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left (Nat.div_le_self _ _) _)
  have h3 := (((h1.power (le_refl u.rank)).mul h2).mul u.fits_volume).of_le h
  apply Fits.bits
  apply (Nat.pow_le_pow_iff_left u.rank_pos.ne').mp
  rw [← pow_mul]
  apply h3.mono
  have hl : 0 < u.L := by unfold L; omega
  linarith only [Nat.le_mul_of_pos_left (u.rank ^ 2) hl]

/-- Bound the number of children tested through every level of a single
root search. The `B.size` levels, unlike `B` individual inputs, are linear
in the input length. -/
theorem child_bound (red : Reducer) (i : ℕ) :
    (∑ m ∈ range u.B.size,
      2 * (Roots.boxes (u.test (u.vector red i) i) u.rank (u.B.size - m) m).card)
      ≤ 2 * u.L * u.rank ^ 2 := by
  have hsize : u.B.size ≤ u.L :=
    (Nat.size_le_size (Nat.sqrt_le_self _)).trans (by unfold L; omega)
  calc
    _ ≤ ∑ _ ∈ range u.B.size, 2 * u.rank ^ 2 :=
      sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (u.level_bound red _ _ _)
    _ = u.B.size * (2 * u.rank ^ 2) := by simp
    _ ≤ u.L * (2 * u.rank ^ 2) := Nat.mul_le_mul_right _ hsize
    _ = _ := by ring

private lemma fits_value {x i : ℕ} (hi : i < u.K) (hx : x ≤ 2 ^ u.B.size + u.rank)
    (red : Reducer) :
    Fits (u.test (u.vector red i) i x).natAbs
      (7 * u.L * u.rank + 1 + (u.L + u.rank + 2) * u.rank) := by
  have hsize : u.B.size ≤ u.rank := by
    have h := Nat.size_le_size (Nat.sqrt_le_self u.N)
    unfold B rank L
    omega
  have hx' : Fits x (u.rank + 1) :=
    (Fits.add (Nat.pow_le_pow_right (by decide : 0 < 2) hsize)
      (show Fits u.rank u.rank from Nat.lt_two_pow_self.le)).of_le hx
  have hl : u.L ≤ u.rank := by unfold rank; omega
  have ho : Fits (u.offset i x).natAbs (u.L + u.rank + 2) := by
    have h := (u.fits_s.mul hx').add ((u.fits_center hi).mono
      (show u.L + u.L ≤ u.L + (u.rank + 1) by omega))
    refine (h.mono (by omega)).of_le ?_
    simpa only [Int.natAbs_mul, Int.natAbs_natCast, offset] using
      Int.natAbs_sub_le ((u.s : ℤ) * x) (u.center i)
  let V := u.vector red i
  let W := 2 ^ (u.L + u.rank + 2)
  have hb : u.B ≤ W := u.fits_B.mono (by omega)
  have hv : (u.test V i x).natAbs ≤ mass V * W ^ u.rank := by
    unfold test value mass
    rw [sum_mul]
    refine (Int.natAbs_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    calc
      _ ≤ (V j).natAbs * W ^ j.val * W ^ (u.rank - 1 - j.val) := by
        have : (u.offset i x).natAbs ≤ W := ho
        gcongr
      _ ≤ _ := by
        rw [mul_assoc, ← pow_add]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by unfold W; positivity) (by omega))
  have hmass : Fits (mass V) (7 * u.L * u.rank + 1) :=
    (Nat.size_le.mp (u.vector_bits red i)).le
  exact (hmass.mul (Fits.power (show Fits W (u.L + u.rank + 2) from le_rfl)
    (le_refl u.rank))).of_le hv

/-- The binomial formula evaluates the j-th difference at a dyadic endpoint
using j+1 integer values. Intermediate absolute sums satisfy this same bound. -/
theorem difference_bits (red : Reducer) {i j x : ℕ} (hi : i < u.K) (hj : j < u.rank)
    (hx : x < 2 ^ u.B.size) :
    (Roots.jet (u.test (u.vector red i) i) j x).natAbs.size ≤
      u.rank + (u.rank + (7 * u.L * u.rank + 1 + (u.L + u.rank + 2) * u.rank)) + 1 := by
  let b := 7 * u.L * u.rank + 1 + (u.L + u.rank + 2) * u.rank
  have hn : Fits (j + 1) u.rank := le_trans hj Nat.lt_two_pow_self.le
  apply Fits.bits
  apply (hn.mul (show Fits (2 ^ (u.rank + b)) (u.rank + b) from le_rfl)).of_le
  unfold Roots.jet
  refine (Int.natAbs_sum_le _ _).trans ?_
  have hc : (j + 1) * 2 ^ (u.rank + b) = ∑ _ ∈ range (j + 1), 2 ^ (u.rank + b) := by simp
  rw [hc]
  apply sum_le_sum
  intro k hk
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow,
    one_mul, Int.natAbs_natCast]
  exact (Fits.mono (Nat.choose_le_two_pow j k) hj.le).mul
    (u.fits_value hi (by have := mem_range.mp hk; omega) red)

end Public
end NoisyRecovery

#print axioms NoisyRecovery.allowance_of_lll
#print axioms NoisyRecovery.short_vector
#print axioms NoisyRecovery.Public.basis_dvd
#print axioms NoisyRecovery.Public.basis_det
#print axioms NoisyRecovery.Public.matrix_det
#print axioms NoisyRecovery.Public.weighted_bound
#print axioms NoisyRecovery.Public.threshold
#print axioms NoisyRecovery.Public.cover
#print axioms NoisyRecovery.Public.vanishing
#print axioms NoisyRecovery.Public.entry_bits
#print axioms NoisyRecovery.Public.volume_bits
#print axioms NoisyRecovery.Public.vector_bits
#print axioms NoisyRecovery.Public.level_bound
#print axioms NoisyRecovery.Public.child_bound
#print axioms NoisyRecovery.Public.difference_bits
#print axioms NoisyRecovery.Public.candidates_card
#print axioms NoisyRecovery.Public.recoverWith_correct
#print axioms NoisyRecovery.Public.factor_spec
#print axioms NoisyRecovery.Public.noisy_recovery
