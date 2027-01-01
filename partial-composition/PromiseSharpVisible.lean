module

public import PromiseSharpSmall

@[expose] public section
noncomputable section
namespace PartialComposition.Sharp
open Finset Unbounded.PromiseCode
open scoped Classical
variable {X J : Type} [Fintype X] [Fintype J] [Nonempty J]

lemma corr_cs (u t : J → ℝ) (unit : ∀ j, |t j| ≤ 1) : corr u t ^ 2 ≤ corr u u := by
  let v := fun j => corr u t * t j
  have b := complete_square u (fun j => v j / 2)
  have lhs : corr u (fun j => v j/2) = (corr u t / 2) * corr u t := by
    change (∑ j, u j*(v j/2))/Fintype.card J = _
    conv_rhs => rhs; unfold corr
    rw [← mul_div_assoc,mul_sum]
    congr 1
    apply sum_congr rfl
    intro j _; unfold v; ring
  have rhs : corr (fun j => v j/2) (fun j => v j/2) = (corr u t / 2)^2 * corr t t := by
    change (∑ j, v j/2*(v j/2))/Fintype.card J = _
    conv_rhs => rhs; unfold corr
    rw [← mul_div_assoc,mul_sum]
    congr 1
    apply sum_congr rfl
    intro j _; unfold v; ring
  rw [lhs,rhs] at b
  linarith only [b,mul_le_mul_of_nonneg_left (unit_square t unit) (sq_nonneg (corr u t / 2))]

lemma visible_count (c : X → Cube J) (t : J → ℝ) (unit : ∀ j, |t j| ≤ 1)
    {ρ δ : ℝ} (p : 0 < ρ) (nn : 0 ≤ δ) (gap : 2*δ ≤ ρ^2)
    (cross : ∀ x y, x ≠ y → |corr (word c x) (word c y)| ≤ δ)
    (large : ∀ x, ρ ≤ |corr (word c x) t|) : (Fintype.card X:ℝ)*ρ^2 ≤ 2 := by
  let n : ℝ := Fintype.card X
  let v := word c
  let a := fun x => if 0 ≤ corr (v x) t then (1:ℝ) else -1
  have abs (x) : |a x| = 1 := by unfold a; split <;> norm_num
  have hit (x) : ρ ≤ a x * corr (v x) t := by
    apply (large x).trans_eq
    change |corr (v x) t| = _
    unfold a
    split
    · rename_i h; rw [abs_of_nonneg h,one_mul]
    · rename_i h; rw [abs_of_neg (not_le.mp h),neg_one_mul]
  let u := fun j => ∑ x, a x * v x j
  have lower : n*ρ ≤ corr u t := by
    unfold u
    rw [combination]
    simpa only [sum_const,card_univ,nsmul_eq_mul,n] using sum_le_sum (s:=univ) (fun x _ => hit x)
  have row (x) : a x * corr (v x) u ≤ 1 + n*δ := by
    rw [corr_symm]
    unfold u
    rw [combination,mul_sum]
    calc
      _ ≤ ∑ y, ((if y = x then (1:ℝ) else 0)+δ) := by
        apply sum_le_sum
        intro y _
        apply (le_abs_self _).trans
        rw [abs_mul,abs_mul,abs,abs,one_mul,one_mul]
        by_cases e : y = x
        · subst y; simp [v,diagonal,nn]
        rw [ite_eq_right e,zero_add]
        exact cross y x e
      _ = _ := by simp [sum_add_distrib,n]
  have upper : corr u u ≤ n*(1+n*δ) := by
    rw [show corr u u = ∑ x, a x*corr (v x) u from combination v a u]
    simpa only [sum_const,card_univ,nsmul_eq_mul,n] using sum_le_sum (s:=univ) (fun x _ => row x)
  have sq := (pow_le_pow_left₀ (mul_nonneg (show 0 ≤ n by unfold n; positivity) p.le) lower 2).trans
    ((corr_cs u t unit).trans upper)
  by_cases z : n = 0
  · change n*ρ^2 ≤ 2; rw [z]; norm_num
  have np := lt_of_le_of_ne (show 0 ≤ n by unfold n; positivity) (Ne.symm z)
  change n*ρ^2 ≤ 2
  apply le_of_mul_le_mul_left _ np
  nlinarith only [sq,mul_le_mul_of_nonneg_left gap (sq_nonneg n)]

end PartialComposition.Sharp
