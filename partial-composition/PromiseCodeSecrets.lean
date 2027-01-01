module

public import PromiseCodePrivacy
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section
noncomputable section
namespace PartialComposition.Unbounded.PromiseCode
open Finset Polynomial
open scoped Classical

/-- A coordinate probes an evaluation of the message polynomial at a
nonzero field point by an arbitrary Boolean function. The zero summand is
constant in the message; retaining it keeps the denominator equal to |K|. -/
abbrev Index (K : Type) := K × (K → Bool)
abbrev Message (K : Type) (d : ℕ) := Fin d → K

variable {K : Type} [_root_.Field K] {d : ℕ}

def poly (m : Message K d) : K[X] := ((degreeLTEquiv K d).symm m).val

def secret (m : Message K d) := (poly m).eval 0

def encode (m : Message K d) : Cube (Index K) :=
  fun i => i.2 (if i.1 = 0 then 0 else (poly m).eval i.1)

lemma factor_zero (x : K) : (1-C x⁻¹ * X : K[X]).eval 0 = 1 := by simp

lemma factor_degree (x : K) : (1-C x⁻¹ * X : K[X]).natDegree ≤ 1 := by
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · simp
  exact natDegree_mul_le.trans (by simp)

def blind (S : Finset (Index K)) := ∏ i ∈ S, (1-C i.1⁻¹ * X : K[X])

lemma blind_degree {S : Finset (Index K)} (small : S.card < d) : blind S ∈ degreeLT K d := by
  have bound : (blind S).natDegree ≤ S.card := by
    unfold blind
    apply (natDegree_prod_le ..).trans
    calc
      _ ≤ ∑ _i ∈ S, 1 := sum_le_sum fun i _ => factor_degree _
      _ = _ := by simp
  rw [mem_degreeLT]
  exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (bound.trans_lt small))

lemma normalized (S : Finset (Index K)) : (blind S).eval 0 = 1 := by
  rw [blind,eval_prod]
  exact prod_eq_one fun i _ => factor_zero _

lemma hidden {S : Finset (Index K)} {i : Index K} (hi : i ∈ S) (nz : i.1 ≠ 0) :
    (blind S).eval i.1 = 0 := by
  rw [blind,eval_prod]
  apply prod_eq_zero hi
  simp [nz]

/-- Translate by a polynomial normalized at zero and vanishing at all
queried nonzero evaluation points. This bijects the secret-zero and
secret-one fibres, preserving the complete joint view of the queries. -/
theorem hide [Fintype K] (d : ℕ) : Private (encode (K:=K) (d:=d)) secret d := by
  intro S small t depends
  let v := degreeLTEquiv K d ⟨blind S,blind_degree small⟩
  have plus (m : Message K d) : poly (m+v) = poly m + blind S := by
    unfold poly v
    rw [map_add,LinearEquiv.symm_apply_apply]
    rfl
  have sec (m : Message K d) : secret (m+v) = secret m + 1 := by
    rw [secret,plus,eval_add,normalized,secret]
  have val (m : Message K d) : t m = t (m+v) := by
    apply depends
    intro i hi
    by_cases z : i.1 = 0
    · simp [encode,z]
    simp [encode,z,plus,hidden hi z]
  unfold layer
  rw [← Equiv.sum_comp (Equiv.addRight v) (fun m => if secret m = 1 then t m else 0)]
  apply sum_congr rfl
  intro m _
  change (if secret m = 0 then t m else 0) = if secret (m+v) = 1 then t (m+v) else 0
  rw [sec,← val]
  simp

theorem hard [Fintype K] (d : ℕ) (inj : Function.Injective (encode (K:=K) (d:=d))) :
    d ≤ udeg (ordinary (Index K)) (outer encode (testZero (secret (d:=d)))) (1/3) := by
  apply private_lower (hide d) _ inj
  exact ⟨0,by simp [secret,poly]⟩

end PartialComposition.Unbounded.PromiseCode
