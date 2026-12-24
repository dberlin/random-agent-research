module

public import PhaseBound
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section
namespace SymmetricPeriods
open Finset

variable {K I A : Type} [Field K] [CharZero K] {ζ : K} {p q h : ℕ}

omit [CharZero K] in
private theorem orthogonal (root : IsPrimitiveRoot ζ q) (pos : 0 < q) (x y : Fin q) :
    (∑ j : Fin q, (ζ ^ x.val / ζ ^ y.val) ^ j.val) = if x = y then (q : K) else 0 := by
  have nz := pow_ne_zero y.val (root.ne_zero pos.ne')
  split
  · subst x; simp [div_self nz]
  next ne =>
    let a := ζ ^ x.val / ζ ^ y.val
    have diff : a ≠ 1 := fun e => ne (Fin.ext (root.pow_inj x.isLt y.isLt ((div_eq_one_iff_eq nz).mp e)))
    have pow : a^q = 1 := by
      have hq (n : ℕ) : (ζ^n)^q = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, root.pow_eq_one, one_pow]
      unfold a
      rw [div_pow, hq, hq, div_one]
    change (∑ j : Fin q, a^j.val) = 0
    rw [Fin.sum_univ_eq_sum_range (fun j => a^j)]
    exact (mul_eq_zero.mp ((geom_sum_mul a q).trans (sub_eq_zero.mpr pow))).resolve_right
      (sub_ne_zero.mpr diff)

variable [Fintype A] [DecidableEq A]

private def kernel (ζ : K) (x y j : A → Fin q) := ∏ a, (ζ ^ (x a).val / ζ ^ (y a).val) ^ (j a).val

private theorem invert (root : IsPrimitiveRoot ζ q) (pos : 0 < q) (g : (A → Fin q) → K)
    (x : A → Fin q) :
    g x = ∑ j, ∑ y, (g y / (q : K)^Fintype.card A) * kernel ζ x y j := by
  have norm : (q : K)^Fintype.card A ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr pos.ne')
  rw [sum_comm]
  have mass (y : A → Fin q) : (∑ j, kernel ζ x y j) = ∏ a, if x a = y a then (q : K) else 0 := by
    unfold kernel
    rw [← Fintype.prod_sum (fun a (j : Fin q) => (ζ ^ (x a).val / ζ ^ (y a).val) ^ j.val)]
    exact prod_congr rfl fun a _ => orthogonal root pos (x a) (y a)
  rw [sum_eq_single x]
  · rw [← mul_sum, mass]; simp [div_mul_cancel₀ _ norm]
  · intro y _ ne
    obtain ⟨a, ha⟩ := Function.ne_iff.mp ne
    rw [← mul_sum, mass, prod_eq_zero (mem_univ a) (by simp [Ne.symm ha]), mul_zero]
  · simp

def residue (pos : 0 < q) (w : A → I → ℕ) (B : Finset I) (a : A) : Fin q :=
  ⟨(∑ i ∈ B, w a i) % q, Nat.mod_lt _ pos⟩

private def freq (ζ : K) (w : A → I → ℕ) (j : A → Fin q) (i : I) :=
  ∏ a, (ζ ^ w a i) ^ (j a).val

omit [CharZero K] [DecidableEq A] in
private theorem separate (root : IsPrimitiveRoot ζ q) (pos : 0 < q) (w : A → I → ℕ)
    (B : Finset I) (y j : A → Fin q) :
    kernel ζ (residue pos w B) y j =
      (∏ a, ((ζ ^ (y a).val) ^ (j a).val)⁻¹) * ∏ i ∈ B, freq ζ w j i := by
  unfold freq kernel
  rw [prod_comm (s := B), ← prod_mul_distrib]
  refine prod_congr rfl fun a _ => ?_
  have eq : ζ ^ (residue pos w B a).val = ζ ^ (∑ i ∈ B, w a i) := by
    change ζ ^ ((∑ i ∈ B, w a i) % q) = _
    rw [root.eq_orderOf, pow_mod_orderOf]
  rw [eq, div_pow, div_eq_mul_inv, mul_comm, Finset.prod_pow, prod_pow_eq_pow_sum]

/-- Arbitrary nonlinear decoding of `card A` simultaneous cyclic sums.
    No independence or surjectivity of the measurements is required. -/
theorem cyclic_expansion (root : IsPrimitiveRoot ζ q) (pos : 0 < q) (w : A → I → ℕ)
    (g : (A → Fin q) → K) (f : ℕ → K) (decode : ∀ B : Finset I, f B.card = g (residue pos w B)) :
    ∃ (c : (A → Fin q) → K) (v : (A → Fin q) → I → K),
      Expansion f c v ∧ ∀ j i, v j i ^ q = 1 := by
  refine ⟨fun j => ∑ y, (g y / (q : K)^Fintype.card A) *
      ∏ a, ((ζ ^ (y a).val) ^ (j a).val)⁻¹, freq ζ w, ?_, ?_⟩
  · intro B
    rw [decode, invert root pos g (residue pos w B)]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun y _ => by rw [separate root pos, mul_assoc]
  · intro j i
    unfold freq
    rw [← Finset.prod_pow]
    apply prod_eq_one
    intro a _
    rw [← pow_mul ζ, ← pow_mul, Nat.mul_comm _ q, pow_mul, root.pow_eq_one, one_pow]

/-- Finite capacity test: a period-p table which moves under a q-shift
    needs at least `2^h` characters whenever `q*h + p - 1` bits fit. -/
theorem cyclic_capacity [DecidableEq I] [Fintype I] (root : IsPrimitiveRoot ζ q)
    (pos : 0 < q) (hp : 0 < p) (w : A → I → ℕ) (g : (A → Fin q) → K) (f : ℕ → K)
    (decode : ∀ B : Finset I, f B.card = g (residue pos w B)) (per : ∀ i, f (i+p) = f i)
    (change : ∃ i, f (i+q) ≠ f i) (fit : q*h+(p-1) ≤ Fintype.card I) :
    2^h ≤ q^Fintype.card A := by
  classical
  obtain ⟨c, v, rep, roots⟩ := cyclic_expansion root pos w g f decode
  have ball := phase_bound root pos (le_refl h) (by omega) rep roots
    (detects_orbit hp per change fit)
  rwa [Nat.sum_range_choose, Fintype.card_fun, Fintype.card_fin] at ball

end SymmetricPeriods
