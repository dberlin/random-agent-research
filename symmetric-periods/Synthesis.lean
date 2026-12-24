module

public import Network
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod

@[expose] public section
namespace SymmetricPeriods
open Finset

variable {I K : Type} [DecidableEq I] [Fintype I] [Field K]
  {p q b k S d : ℕ} [Fact p.Prime]

private theorem weighted_input (v : I → ℕ) (B : Finset I) :
    (∑ j : I × Bool, (if j.2 then 0 else v j.1) * (literal j B).toNat) = ∑ i ∈ B, v i := by
  rw [Fintype.sum_prod_type]
  trans ∑ i, if i ∈ B then v i else 0
  · refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ B <;> simp [literal, hi]
  · rw [← sum_filter, filter_mem_eq_inter, univ_inter]

private def test (q : ℕ) (v : I → ℕ) (r : Fin q) : Signal I :=
  fun B => decide ((∑ i ∈ B, v i) % q = r.val)

omit [Fact p.Prime] in
private theorem bottom_test (v : I → ℕ) (r : Fin q) :
    Gate (q*p^b) literal (test q v r) := by
  refine ⟨fun j => if j.2 then 0 else v j.1, fun n => decide (n % q = r.val),
    fun n => by simp, fun B => ?_⟩
  rw [weighted_input]; rfl

omit [DecidableEq I] [Fintype I] in
private theorem project [Algebra (ZMod p) K] (φ : K →ₗ[ZMod p] ZMod p) (c ζ : K) (root : IsPrimitiveRoot ζ q)
    (pos : 0 < q) (v : I → ℕ) (B : Finset I) :
    (∑ r : Fin q, ((φ (c * ζ^r.val)).val : ZMod p) * ((test q v r B).toNat : ZMod p)) =
      φ (c * ∏ i ∈ B, ζ ^ v i) := by
  let n := ∑ i ∈ B, v i
  let r : Fin q := ⟨n % q, Nat.mod_lt _ pos⟩
  rw [sum_eq_single r]
  · have yes : test q v r B = true := decide_eq_true rfl
    rw [yes, Bool.toNat_true, Nat.cast_one, mul_one, ZMod.natCast_zmod_val, Finset.prod_pow_eq_pow_sum]
    have exp : ζ ^ r.val = ζ ^ n := by
      change ζ ^ (n % q) = ζ ^ n
      rw [root.eq_orderOf, pow_mod_orderOf]
    rw [exp]
  · intro s _ h
    have no : n % q ≠ s.val := fun e => h (Fin.ext e.symm)
    simp [test, show (∑ i ∈ B, v i) % q ≠ s.val from no]
  · simp

/-- One bottom residue test per term and residue, repeated by its projected
    coefficient in `0,…,p−1`. The single upper gate tests one modulo p. -/
theorem synthesize [Algebra (ZMod p) K] {ζ : K} (root : IsPrimitiveRoot ζ q)
    (pos : 0 < q) (hk : 0 < k) (b : ℕ) {out : Signal I}
    (h : Cost q S (fun B => ((out B).toNat : K))) : Network I p q b k (S*q) 1 out := by
  have : NeZero q := ⟨pos.ne'⟩
  obtain ⟨J, inst, c, w, size, roots, eq⟩ := h
  choose v _ hv using fun j i => root.eq_pow_of_pow_eq_one (roots j i)
  obtain ⟨φ, one⟩ := Module.Projective.exists_dual_eq_one (ZMod p) (one_ne_zero : (1 : K) ≠ 0)
  let x (z : J × Fin q) := test q (v z.1) z.2
  let weight (z : J × Fin q) := (φ (c z.1 * ζ^z.2.val)).val
  refine Network.layer x (by rw [Fintype.card_prod, Fintype.card_fin]; exact Nat.mul_le_mul_right q size)
    (fun z => Network.bottom (bottom_test _ _)) ?_
  refine ⟨weight, fun n => decide ((n : ZMod p) = 1), ?_, ?_⟩
  · intro n
    simp [zero_pow hk.ne']
  · intro B
    have paid : ((∑ z, weight z * (x z B).toNat : ℕ) : ZMod p) = φ ((out B).toNat : K) := by
      dsimp only at eq
      rw [eq B, map_sum, Fintype.sum_prod_type, Nat.cast_sum]
      refine sum_congr rfl fun j _ => ?_
      simp only [Nat.cast_sum, Nat.cast_mul, weight, x]
      simpa only [hv] using project φ (c j) ζ root pos (v j) B
    simp only [paid]
    cases out B <;> simp [one]

/-- Only pairs of fitting weights must agree. -/
def Period (f : ℕ → Bool) (n u : ℕ) : Prop := ∀ i, i+u ≤ n → f (i+u) = f i

private theorem wrap {f : ℕ → Bool} {n u : ℕ} (per : Period f n u) (hu : 0 < u)
    (i : ℕ) (hi : i ≤ n) : f (i % u) = f i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases small : i < u
    · rw [Nat.mod_eq_of_lt small]
    rw [Nat.mod_eq_sub_mod (by omega), ih (i-u) (by omega) (by omega)]
    simpa only [Nat.sub_add_cancel (Nat.le_of_not_lt small)] using (per (i-u) (by omega)).symm

/-- Every finite periodic table has a physical two-layer realization. -/
theorem period_network [CharP K p] [Algebra (ZMod p) K] {ζ : K} (root : IsPrimitiveRoot ζ q)
    (hq : 1 < q) (hk : 0 < k) (b : ℕ) {j : ℕ} {f : ℕ → Bool}
    (per : Period f (Fintype.card I) (q*p^j)) :
    Network I p q b k ((1 + Fintype.card I * 2)^(q*p^j)*q) 1 (fun B => f B.card) := by
  have pos : 0 < q := by omega
  have hu := Nat.mul_pos pos (pow_pos (Fact.out : p.Prime).pos j)
  let g (n : ℕ) : K := (f (n % (q*p^j))).toNat
  have h := periodic_gate root pos j univ (fun i : I => literal (i,false)) (fun _ => 1)
    (fun i _ => literal_cost root hq (i,false))
    (fun a ha i _ => literal_phase (i,false) a ha pos) g (by simp [g])
  have eq (B : Finset I) : (∑ i : I, 1 * (literal (i,false) B).toNat) = B.card := by
    simpa only [Fintype.sum_prod_type, Fintype.sum_bool, zero_mul, zero_add, ite_true,
      Bool.false_eq_true, ite_false, sum_const, smul_eq_mul, mul_one] using
      (weighted_input (fun _ => 1) B)
  simp only [eq, card_univ] at h
  apply synthesize root pos hk b
  have agree (B : Finset I) : g B.card = ((f B.card).toNat : K) := by
    unfold g; rw [wrap per hu _ (card_le_univ B)]
  simpa only [agree] using h

end SymmetricPeriods
