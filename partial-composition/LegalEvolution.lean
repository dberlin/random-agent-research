module

public import Recovery
public import UnboundedComposition

@[expose] public section
noncomputable section
namespace PartialComposition.Unbounded.LegalProduct
open Spectral Finset Complex
open scoped Classical
variable {I J Ω : Type} [Fintype I] [Fintype Ω] {r D : ℕ} {x : J → Ω → ℝ} {g : Promise Ω}

def input (x : J → Ω → ℝ) (e : I × J) (y : I → Ω) := x e.2 (y e.1)

variable (P : Pair x g r) (p : (I → Ω) → ℝ)

def expect (z : I → ℂ) := ∑ y : I → Ω, (p y : ℂ) * ∏ i, P.law (z i) (y i)

/-- Distinct outer blocks all use the same arbitrary input alphabet Ω.
    In particular Ω need not contain any illegal inner input. -/
lemma order (hp : Deg (input x) D p) (w : I → ℂ) (s : Cube I) :
    Order D (fun z => expect P p (ray w s z)) := by
  let H (d : ℕ) (q : (I → Ω) → ℝ) := ∀ (n : I → ℕ) (a : I → Ω → ℝ),
    (∀ i, Deg x (n i) (a i)) → Order (d + ∑ i, n i)
      (fun z => expect P (fun y => q y * ∏ i, a i (y i)) (ray w s z))
  have proof : H D p := by
    apply hp.by_var H
    · intro c n a d
      have h := (Order.constant (k:=0) (c:ℂ)).mul (Order.prod univ n
        (fun i z => ∑ v, P.law (ray w s z i) v * a i v) (fun i => P.order (d i) (w i) (s i)))
      convert h using 1
      funext z
      unfold expect
      rw [Fintype.prod_sum (κ:=fun _ : I => Ω),mul_sum]
      apply sum_congr rfl
      intro y _
      rw [prod_mul_distrib,ofReal_mul,ofReal_prod]
      ring
    · intro d f h u v n a e
      convert (u n a e).add (v n a e) using 1
      funext z
      simp only [expect,add_mul,ofReal_add,sum_add_distrib]
    · intro d f u t n a e
      let b := fun i v => a i v * (if i=t.1 then x t.2 v else 1)
      let m := fun i => n i + (if i=t.1 then 1 else 0)
      have deg (i) : Deg x (m i) (b i) := by
        by_cases h : i = t.1
        · simpa only [m,b,ite_eq_left h] using (e i).mul (Deg.var t.2)
        · simpa only [m,b,ite_eq_right h,mul_one,add_zero] using e i
      have eq : (∑ i, m i) = (∑ i, n i) + 1 := by simp [m,sum_add_distrib]
      have shift (y : I → Ω) : (∏ i, b i (y i)) = (∏ i, a i (y i)) * input x t y := by
        simp only [b,prod_mul_distrib]
        simp [input]
      have h := u m b deg
      rw [eq] at h
      convert h using 1
      · omega
      · funext z
        unfold expect
        apply sum_congr rfl
        intro y _
        dsimp only
        rw [shift]
        push_cast
        ring
    · intro d e f h le n a deg
      exact (h n a deg).mono (Nat.add_le_add_right le _)
  simpa using proof (fun _ => 0) (fun _ _ => 1) (fun _ => Deg.const 1)

lemma modulus (b : ∀ y, |p y| ≤ 1) (w : I → ℂ) (hw : ∀ i, ‖w i‖ = 1) :
    ‖expect P p w‖ ≤ 1 := by
  have h (i : I) : ∑ v, ‖P.law (w i) v‖ = 1 := by
    have ne : w i ≠ 0 := norm_ne_zero_iff.mp ((hw i) ▸ one_ne_zero)
    simp only [P.nonneg _ _ (hw i),← re_sum,P.total _ ne,one_re]
  unfold expect
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ y : I → Ω, ∏ i, ‖P.law (w i) (y i)‖ := by
      refine sum_le_sum fun y _ => ?_
      rw [norm_mul,norm_prod,norm_real,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (by positivity) (b y)
    _ = _ := by
      rw [← Fintype.prod_sum (fun i v => ‖P.law (w i) v‖)]
      exact prod_eq_one fun i _ => h i

lemma annulus (hp : Deg (input x) D p) (b : ∀ y, |p y| ≤ 1) {R : ℝ} (hr : 1 ≤ R)
    (w : I → ℂ) (hw : ∀ i, R⁻¹ ≤ ‖w i‖ ∧ ‖w i‖ ≤ R) : ‖expect P p w‖ ≤ R^D := by
  refine polytorus hr (order P p hp) (modulus P p b) ?_ w hw
  intro u i z nz
  unfold expect
  apply DifferentiableAt.fun_sum
  intro y _
  apply DifferentiableAt.const_mul
  apply DifferentiableAt.fun_finsetProd
  intro j _
  by_cases he : j = i
  · subst j
    simpa using P.regular (y i) z nz
  · simp only [Function.update_of_ne he]
    exact differentiableAt_const _

end PartialComposition.Unbounded.LegalProduct
