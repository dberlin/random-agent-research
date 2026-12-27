module

public import LayerTrace

@[expose] public section
noncomputable section
namespace JointSharp
open Finset Layer JumpCharge

variable {I : Type*} [Fintype I] [DecidableEq I] {N r : ℕ}

def evenPart (r : ℕ) (x : Cube I) := (-1:ℝ)^r * homogeneous I (2*r) x

private def oddPart (r : ℕ) (x : Cube I) := signs x * ((-1:ℝ)^r * homogeneous I (2*r+1) x)

private theorem even_step (hn : Fintype.card I = 2*N) (hr : r < N) (x : Cube I) :
    2*((r:ℝ)+1)*evenPart (r+1) x = 2*((N:ℝ)-r)*evenPart r x - oddPart r x := by
  have h := radial_recurrence I (2*r+1) x
  simp only [Nat.add_sub_cancel,Nat.succ_ne_zero,↓reduceIte,hn,Nat.cast_sub (by omega : 2*r ≤ 2*N)] at h
  push_cast at h
  rw [evenPart,evenPart,oddPart,pow_succ,show 2*(r+1)=2*r+1+1 by omega]
  linear_combination (-1:ℝ)^r * h

private theorem odd_step (hn : Fintype.card I = 2*N) (hr : r < N) (x : Cube I) :
    (2*(r:ℝ)+3)*oddPart (r+1) x = signs x^2 * evenPart (r+1) x +
      (2*((N:ℝ)-r)-1)*oddPart r x := by
  have h := radial_recurrence I (2*(r+1)) x
  rw [ite_eq_right (by omega),hn,show 2*(r+1)-1=2*r+1 by omega,Nat.cast_sub (by omega)] at h
  push_cast at h
  simp only [oddPart,evenPart,pow_succ (-1:ℝ)]
  linear_combination signs x * (-1:ℝ)^r * h

/-- The even-level loss grows by at most `S²/N` per level. Multiplying
    the odd level by `S` keeps the induction independent of its sign. -/
private theorem radial (hn : Fintype.card I = 2*N) (x : Cube I) (hr : 2*r ≤ N)
    (hs : (r:ℝ)*signs x^2 ≤ N) :
    ((N:ℝ)-r*signs x^2)*N.choose r ≤ N*evenPart r x ∧ evenPart r x ≤ N.choose r ∧
    0 ≤ oddPart r x ∧ oddPart r x ≤ signs x^2*N.choose r := by
  induction r with
  | zero =>
    have he : homogeneous I 0 x = 1 := by simp [homogeneous,sym,walsh]
    have ho : homogeneous I 1 x = signs x := by
      unfold homogeneous sym signs; rw [powersetCard_one,sum_map]; rfl
    simp [oddPart,evenPart,he,ho,sq]
    exact mul_self_nonneg _
  | succ r ih =>
    rw [Nat.cast_succ] at hs
    obtain ⟨hl,hu,ho,ho'⟩ := ih (by omega) (by linarith [sq_nonneg (signs x)])
    have he := even_step hn (by omega : r < N) x
    have hc := bin_step N r (by omega)
    have ht : 2*(r:ℝ)+2 ≤ N := by exact_mod_cast (show 2*r+2 ≤ N by omega)
    have hN : (0:ℝ) < N := by linarith
    have hp : 0 < (N:ℝ)-r := by linarith
    have h₁ : ((N:ℝ)-((r:ℝ)+1)*signs x^2)*N.choose (r+1) ≤ N*evenPart (r+1) x := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*((r:ℝ)+1))
      have h₂ : (N:ℝ)*oddPart r x ≤ 2*((N:ℝ)-r)*(signs x^2*N.choose r) :=
        mul_le_mul (by linarith) ho' ho (by positivity)
      linarith only [mul_le_mul_of_nonneg_left hl hp.le,h₂,
        congrArg (fun a : ℝ => (N:ℝ)*a) he,
        congrArg (fun a : ℝ => ((N:ℝ)-((r:ℝ)+1)*signs x^2)*a) hc]
    have h₂ : evenPart (r+1) x ≤ N.choose (r+1) := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*((r:ℝ)+1))
      linarith only [he,ho,hc,mul_le_mul_of_nonneg_left hu hp.le]
    have h₃ : 0 ≤ evenPart (r+1) x := by
      apply nonneg_of_mul_nonneg_right _ hN
      exact (mul_nonneg (sub_nonneg.mpr hs) (Nat.cast_nonneg _)).trans h₁
    have ht' : 0 ≤ 2*((N:ℝ)-r)-1 := by linarith
    have hod := odd_step hn (by omega : r < N) x
    have hpos : 0 < 2*(r:ℝ)+3 := by positivity
    rw [Nat.cast_succ]
    refine ⟨h₁,h₂,nonneg_of_mul_nonneg_right ?_ hpos,le_of_mul_le_mul_left ?_ hpos⟩
    · rw [hod]; exact add_nonneg (mul_nonneg (sq_nonneg _) h₃) (mul_nonneg ht' ho)
    · linarith only [hod,mul_le_mul_of_nonneg_left h₂ (sq_nonneg (signs x)),
        mul_le_mul_of_nonneg_left ho' ht',congrArg (fun a : ℝ => signs x^2*a) hc,
        show 0 ≤ signs x^2*N.choose r by positivity]

theorem even_bounds (hn : Fintype.card I = 2*N) (hN : 0 < N) (x : Cube I) (hr : 2*r ≤ N)
    (hs : 2*(r:ℝ)*signs x^2 ≤ N) :
    (N.choose r:ℝ) ≤ 2*evenPart r x ∧ evenPart r x ≤ N.choose r ∧
      (signs x = 0 → evenPart r x = N.choose r) := by
  obtain ⟨hl,hu,_⟩ := radial hn x hr (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hp : (0:ℝ) < N := by positivity
  refine ⟨le_of_mul_le_mul_left ?_ hp,hu,fun h => hu.antisymm (le_of_mul_le_mul_left ?_ hp)⟩
  · linarith only [hl,mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) (N.choose r))]
  · simpa only [h,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] using hl

end JointSharp
#check JointSharp.even_bounds
#print axioms JointSharp.even_bounds
