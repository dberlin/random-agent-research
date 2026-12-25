module

public import TriMeanSlope
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace SliceCore.TriMean
open Classical Module

variable {F X Y Z : Type} [Field F] [AddCommGroup X] [Module F X]
    [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]

def mean {I : Type} [Fintype I] (f : I → ℝ) : ℝ := (∑ i, f i) / Fintype.card I

/-- Uniform points of the zero fibre, grouped by their second coordinate.
The inner uniform law is precisely uniform measure on the corresponding kernel. -/
abbrev Fibre (T : X →ₗ[F] Y →ₗ[F] Dual F Z) := Σ y : Y, ↥(LinearMap.ker (T.flip y))

def r (T : X →ₗ[F] Y →ₗ[F] Dual F Z) (x : X) := finrank F (LinearMap.range (T x))

def s (T : X →ₗ[F] Y →ₗ[F] Dual F Z) (y : Y) := r T.flip y

private def swap (T : X →ₗ[F] Y →ₗ[F] Dual F Z) : Fibre T ≃ Fibre T.flip where
  toFun p := ⟨p.2, p.1, p.2.property⟩
  invFun p := ⟨p.2, p.1, p.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype F] [Fintype X] [Fintype Y] (T : X →ₗ[F] Y →ₗ[F] Dual F Z)

/-- Negative base-q logarithm of the zero-fibre density. -/
def analyticRank : ℝ :=
  -Real.log ((Fintype.card (Fibre T) : ℝ) / (Fintype.card X * (Fintype.card Y : ℝ))) /
    Real.log (Fintype.card F)

omit [Fintype Y] in
private theorem kernel_count (y : Y) :
    Fintype.card (LinearMap.ker (T.flip y)) * Fintype.card F ^ s T y = Fintype.card X := by
  rw [Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker (T.flip y)),
    Module.card_eq_pow_finrank (K := F) (V := X), ← pow_add, add_comm,
    show s T y = finrank F (LinearMap.range (T.flip y)) from rfl,
    LinearMap.finrank_range_add_finrank_ker]

omit [Fintype F] in
/-- Counting by either projection of the zero fibre, for arbitrary observables. -/
theorem zero_fibre (f : X → Y → ℝ) :
    mean (fun p : Fibre T => f p.2 p.1) =
      (∑ y, ∑ x : LinearMap.ker (T.flip y), f x y) / Fintype.card (Fibre T) ∧
    mean (fun p : Fibre T => f p.2 p.1) =
      (∑ x, ∑ y : LinearMap.ker (T x), f x y) / Fintype.card (Fibre T) := by
  unfold mean
  constructor
  · rw [Fintype.sum_sigma]
  · rw [← Equiv.sum_comp (swap T).symm (fun p : Fibre T => f p.2 p.1), Fintype.sum_sigma]
    rfl

private theorem count_moment :
    (∑ y, ∑ _ : LinearMap.ker (T.flip y), (Fintype.card F : ℝ) ^ s T y) =
      Fintype.card X * (Fintype.card Y : ℝ) := by
  have term (y : Y) : (∑ _ : LinearMap.ker (T.flip y), (Fintype.card F : ℝ) ^ s T y) =
      (Fintype.card X : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact_mod_cast kernel_count T y
  simp only [term, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- Exact q-exponential moments for both rank marginals. -/
theorem moments :
    mean (fun p : Fibre T => (Fintype.card F : ℝ) ^ r T p.2) =
      (Fintype.card F : ℝ) ^ analyticRank T ∧
    mean (fun p : Fibre T => (Fintype.card F : ℝ) ^ s T p.1) =
      (Fintype.card F : ℝ) ^ analyticRank T := by
  have : Nonempty (Fibre T) := ⟨⟨0,0⟩⟩
  have hq : 1 < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := F)
  have prod : 0 < (Fintype.card X : ℝ) * Fintype.card Y :=
    mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)
  have npos : 0 < (Fintype.card (Fibre T) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have power : (Fintype.card F : ℝ) ^ analyticRank T =
      (Fintype.card X * (Fintype.card Y : ℝ)) / Fintype.card (Fibre T) := by
    rw [Real.rpow_def_of_pos (by linarith : 0 < (Fintype.card F : ℝ)), analyticRank,
      mul_div_cancel₀ _ (Real.log_pos hq).ne', ← Real.log_inv, inv_div, Real.exp_log (div_pos prod npos)]
  rw [power, (zero_fibre T (fun x _ => (Fintype.card F : ℝ) ^ r T x)).2,
    (zero_fibre T (fun _ y => (Fintype.card F : ℝ) ^ s T y)).1, count_moment]
  refine ⟨?_, rfl⟩
  rw [mul_comm (Fintype.card X : ℝ)]
  exact congrArg (· / (Fintype.card (Fibre T) : ℝ)) (count_moment T.flip)

/-- Tangent-line Jensen with the equality criterion, applied at the exact moment. -/
private theorem jensen {I : Type} [Fintype I] [Nonempty I] (f : I → ℕ) {q a : ℝ}
    (hq : 1 < q) (moment : mean (fun i => q ^ f i) = q ^ a) :
    mean (fun i => (f i : ℝ)) ≤ a ∧
    (mean (fun i => (f i : ℝ)) = a → ∀ i, (f i : ℝ) = a) := by
  have qpos : 0 < q := by linarith
  have logpos := Real.log_pos hq
  have npos : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have apos : 0 < q ^ a := by positivity
  let u := fun i => q ^ f i / q ^ a
  have up (i) : 0 < u i := div_pos (pow_pos qpos _) apos
  have lu (i) : Real.log (u i) = ((f i : ℝ) - a) * Real.log q := by
    unfold u
    rw [Real.log_div (pow_pos qpos _).ne' apos.ne', Real.log_pow,
      Real.log_rpow qpos, sub_mul]
  have point : ∀ i ∈ Finset.univ, Real.log (u i) ≤ u i - 1 :=
    fun i _ => Real.log_le_sub_one_of_pos (up i)
  have rhs : (∑ i, (u i - 1)) = 0 := by
    have h := (div_eq_iff npos.ne').mp moment
    simp only [u, Finset.sum_sub_distrib, div_eq_mul_inv, ← Finset.sum_mul, h,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    field_simp
    ring
  have lhs : (∑ i, Real.log (u i)) = ((∑ i, (f i : ℝ)) - Fintype.card I * a) * Real.log q := by
    simp only [lu, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  constructor
  · have le := Finset.sum_le_sum point
    rw [lhs, rhs] at le
    apply (div_le_iff₀ npos).mpr
    rw [mul_comm]
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_left le logpos)
  intro he i
  have eq : (∑ i, Real.log (u i)) = ∑ i, (u i - 1) := by
    rw [lhs, rhs, (div_eq_iff npos.ne').mp he, mul_comm a, sub_self, zero_mul]
  have one : u i = 1 := by
    by_contra hn
    exact (Real.log_lt_sub_one_of_pos (up i) hn).ne
      ((Finset.sum_eq_sum_iff_of_le point).mp eq i (Finset.mem_univ i))
  have h := lu i
  rw [one, Real.log_one] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_right logpos.ne')

/-- Both means are bounded by analytic rank; either equality forces the
whole form to vanish, since every x occurs with y = 0 and conversely. -/
theorem rank_means :
    let m := mean (fun p : Fibre T => (r T p.2 : ℝ))
    let n := mean (fun p : Fibre T => (s T p.1 : ℝ))
    m ≤ analyticRank T ∧ n ≤ analyticRank T ∧
      (T ≠ 0 → m < analyticRank T ∧ n < analyticRank T) := by
  have : Nonempty (Fibre T) := ⟨⟨0,0⟩⟩
  have hq : 1 < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hx := jensen (fun p : Fibre T => r T p.2) hq (moments T).1
  have hy := jensen (fun p : Fibre T => s T p.1) hq (moments T).2
  refine ⟨hx.1, hy.1, fun ht => ⟨hx.1.lt_of_ne ?_, hy.1.lt_of_ne ?_⟩⟩
  · intro he
    apply ht
    apply LinearMap.ext
    intro x
    have h := (hx.2 he ⟨0,x,by simp⟩).trans (hx.2 he ⟨0,0⟩).symm
    have h' : r T x = r T 0 := Nat.cast_injective (R := ℝ) h
    unfold r at h'
    rw [map_zero, LinearMap.range_zero, finrank_bot, Submodule.finrank_eq_zero,
      LinearMap.range_eq_bot] at h'
    exact h'
  · intro he
    apply ht
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    have h := (hy.2 he ⟨y,0⟩).trans (hy.2 he ⟨0,0⟩).symm
    have h' : s T y = s T 0 := Nat.cast_injective (R := ℝ) h
    unfold s r at h'
    rw [map_zero, LinearMap.range_zero, finrank_bot, Submodule.finrank_eq_zero,
      LinearMap.range_eq_bot] at h'
    exact LinearMap.congr_fun h' x

#check zero_fibre
#print axioms zero_fibre
#check moments
#print axioms moments
#check rank_means
#print axioms rank_means
end SliceCore.TriMean
end
