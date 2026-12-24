module

public import Settings
public import SplitAtoms
public import Expectation

@[expose] public section
namespace GeodesicConsensus.Settings
open Finset Split Real
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I]

def signed (f : Word I → Bool) (x : Word I) : ℝ := if f x then 1/2 else -1/2

def incidenceSum (M : Finset I) (f : Word I → Bool) (k : ℕ) (b : Bool) : ℝ :=
  ∑ i ∈ M, ∑ x ∈ (layer I k).filter (fun x => x i = b), signed f x

private lemma variance (M : Finset I) (k : ℕ) (size : 2 ≤ Fintype.card I) (hk : k ≤ Fintype.card I) :
    (∑ x ∈ layer I k, ((∑ i ∈ M, Split.bit x i) - k * ((M.card:ℝ)/Fintype.card I))^2) ≤
      (layer I k).card * (M.card : ℝ) := by
  let q : ℝ := Fintype.card I
  let m : ℝ := M.card
  have q2 : 2 ≤ q := by unfold q; exact_mod_cast size
  have qp : 0 < q := by linarith
  have km : (k:ℝ) ≤ q := by unfold q; exact_mod_cast hk
  let z : Word I := fun i => decide (i ∈ M)
  have mean : ∑ i, ((z i).toNat : ℝ) = q * (m/q) := by
    rw [mul_div_cancel₀ _ qp.ne']
    have ind (i : I) : ((z i).toNat : ℝ) = if i ∈ M then 1 else 0 := by
      by_cases h : i ∈ M <;> simp [z,h]
    simp [ind,m]
  have eq := binary_square k z (m/q) mean
  have pick (x : Word I) : picked x (fun i => (z i).toNat) = ∑ i ∈ M, Split.bit x i := by
    unfold picked
    rw [← univ_inter M,← filter_mem_eq_inter,sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : i ∈ M <;> simp [z,h]
  simp_rw [pick] at eq
  apply le_of_mul_le_mul_left _ (mul_pos qp (show 0 < q-1 by linarith))
  unfold q at *
  rw [eq,mul_div_cancel₀ _ qp.ne']
  let Q : ℝ := Fintype.card I
  have fac : (k:ℝ)*(Q-k) ≤ Q*(Q-1) := by
    unfold Q; nlinarith [sq_nonneg ((Fintype.card I:ℝ)-2*k)]
  have nn : 0 ≤ (k:ℝ)*(Q-k) := mul_nonneg (by positivity) (sub_nonneg.mpr km)
  have small : m*(1-m/Q) ≤ m := by nlinarith [show 0 ≤ m*(m/Q) by unfold m Q; positivity]
  calc
    _ = (layer I k).card * ((k:ℝ)*(Q-k) * (m*(1-m/Q))) := by unfold Q; ring
    _ ≤ (layer I k).card * (Q*(Q-1)*m) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (mul_le_mul_of_nonneg_left small nn).trans (mul_le_mul_of_nonneg_right fac (by unfold m; positivity))
    _ = _ := by unfold Q m; ring

/-- Both endpoint errors use the same one-sided covariance bound: the
lower incidence counts zeros, and the upper incidence counts ones. -/
theorem endpoint_bias (M : Finset I) (ne : M.Nonempty) (f : Word I → Bool) (k : ℕ)
    (size : 2 ≤ Fintype.card I) (hk : k ≤ Fintype.card I) :
    (k:ℝ) * ((M.card:ℝ)/Fintype.card I) * (∑ x ∈ layer I k, signed f x) ≤
      incidenceSum M f k true + (layer I k).card * √(M.card:ℝ) / 2 := by
  let d := fun x : Word I => (∑ i ∈ M, Split.bit x i) - k * ((M.card:ℝ)/Fintype.card I)
  let t := √(M.card:ℝ)
  have tp : 0 < t := sqrt_pos.mpr (Nat.cast_pos.mpr (card_pos.mpr ne))
  have ts : t^2 = M.card := sq_sqrt (by positivity)
  have pt (x : Word I) : -(4*t)*(d x * signed f x) ≤ d x ^ 2 + M.card := by
    unfold signed; split <;> nlinarith [sq_nonneg (d x+t),sq_nonneg (d x-t)]
  have h := sum_le_sum (s := layer I k) fun x _ => pt x
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at h
  have v : (∑ x ∈ layer I k, d x ^ 2) ≤ (layer I k).card * (M.card : ℝ) := variance M k size hk
  have eq : incidenceSum M f k true = ∑ x ∈ layer I k, (∑ i ∈ M, Split.bit x i) * signed f x := by
    unfold incidenceSum; simp_rw [sum_filter]; rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_mul]; refine sum_congr rfl fun i _ => ?_
    unfold Split.bit; cases x i <;> simp
  rw [eq]
  simp only [d,sub_mul,sum_sub_distrib,← mul_sum] at h
  unfold d at v
  apply le_of_mul_le_mul_left _ tp
  unfold t at *
  linarith only [h,v,congrArg (fun y : ℝ => (layer I k).card * y) ts]

end
end GeodesicConsensus.Settings
