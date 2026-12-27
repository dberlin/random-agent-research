module

public import JointSharpBinomial

@[expose] public section
noncomputable section
namespace JointSharp
open Finset Layer JumpCharge
open scoped BigOperators

variable {I : Type*} [Fintype I] {N m : ℕ}

/-- Sites with sign `+1`. -/
def plus (x : Cube I) := univ.filter fun i => x i = false

theorem signs_eq (x : Cube I) : signs x = 2*((plus x).card:ℝ) - Fintype.card I := by
  have he (i : I) : walsh {i} x = 2*(if x i = false then (1:ℝ) else 0)-1 := by
    cases h : x i <;> norm_num [walsh,h]
  simp only [signs,he,sum_sub_distrib,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul,mul_one,
    card_univ,plus]

def slice (N m : ℕ) (x : Cube I) : ℝ := if (plus x).card = N+m then 1 else 0

theorem uniform_slice [DecidableEq I] (hn : Fintype.card I = 2*N) (m : ℕ) :
    (𝔼 x : Cube I, slice N m x) = ((2*N).choose (N+m):ℝ) / 4^N := by
  classical
  let T := (univ : Finset I).powersetCard (N+m)
  let bits (A : Finset I) : Cube I := fun i => decide (i ∉ A)
  have h (A : Finset I) : plus (bits A) = A := by ext i; simp [plus,bits]
  have he : (univ.filter (fun x : Cube I => (plus x).card = N+m)).card = T.card := by
    refine card_bij' (fun x _ => plus x) (fun A _ => bits A) ?_ ?_ ?_ ?_
    · exact fun x hx => mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp hx).2⟩
    · exact fun A hA => mem_filter.mpr ⟨mem_univ _,by rw [h]; exact (mem_powersetCard.mp hA).2⟩
    · intro x _; funext i; cases hx : x i <;> simp [bits,plus,hx]
    · exact fun A _ => h A
  have hc : Fintype.card (Cube I) = 4^N := by
    change Fintype.card (I → Bool) = _
    rw [Fintype.card_fun,Fintype.card_bool,hn,pow_mul,show (2:ℕ)^2 = 4 by norm_num]
  simp only [expect_eq_sum_div_card,slice,← sum_filter,sum_const,nsmul_eq_mul,mul_one,he,T,
    card_powersetCard,card_univ,hn,hc,Nat.cast_pow,Nat.cast_ofNat]

private theorem near (hm : m ≤ N) :
    ((N:ℝ)-m^2)*(N.centralBinom:ℝ) ≤ N*((2*N).choose (N+m):ℝ) := by
  induction m with
  | zero => simp [Nat.centralBinom]
  | succ m ih =>
    have h := Layer.bin_step (2*N) (N+m) (by omega)
    push_cast at h
    rw [← Nat.add_assoc,Nat.cast_succ]
    have hn : (0:ℝ) < (N:ℝ)-m := sub_pos.mpr (by exact_mod_cast (show m < N by omega))
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (N:ℝ)+m+1)
    linarith only [mul_le_mul_of_nonneg_left (ih (by omega)) hn.le,
      congrArg (fun a : ℝ => (N:ℝ)*a) h,
      show 0 ≤ (2*(m:ℝ)+1)*((m:ℝ)^2+m+1)*N.centralBinom by positivity]

theorem slice_lower [DecidableEq I] (hn : Fintype.card I = 2*N) (hN : 0 < N) (hm : 2*(m:ℝ)^2 ≤ N) :
    central N ≤ 2 * (𝔼 x : Cube I, slice N m x) := by
  have hm' : m ≤ N := by
    have ht : 2*m^2 ≤ N := by exact_mod_cast hm
    nlinarith
  rw [uniform_slice hn,central,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < N)
  linarith only [near hm',mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α := ℝ) N.centralBinom)]

end JointSharp
#check JointSharp.slice_lower
#print axioms JointSharp.uniform_slice
#print axioms JointSharp.slice_lower
