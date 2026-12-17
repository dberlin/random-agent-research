module
public import Polytorus
@[expose] public section
namespace PartialComposition.Spectral
open Finset Complex
open scoped Classical
noncomputable section
variable {ι : Type} [Fintype ι] {J : ι → Type} [∀ i,Fintype (J i)]
variable {g : (i : ι) → Promise (Cube (J i))} {r D : ℕ}

abbrev System (g : (i : ι) → Promise (Cube (J i))) (r : ℕ) :=
  (i : ι) → Pair (ordinary (J i)).coord (g i) r

omit [Fintype ι] in
theorem Order.prod (s : Finset ι) (n : ι → ℕ) (a : ι → ℂ → ℂ) (h : ∀ i,Order (n i) (a i)) :
    Order (∑ i ∈ s,n i) (fun z => ∏ i ∈ s,a i z) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty,prod_empty]; exact Order.constant _
  | @insert i s e t => simp only [sum_insert e,prod_insert e]; exact (h i).mul t

variable (P : System g r) (p : Blocks J → ℝ)

def expect (z : ι → ℂ) := ∑ x : Blocks J,(p x:ℂ)*∏ i,(P i).law (z i) (x i)

theorem product_order (t : Deg (blocks J).coord D p) (w : ι → ℂ) (s : ι → Bool) :
    Order D (fun z => expect P p (ray w s z)) := by
  let H := fun D (p : Blocks J → ℝ) => ∀ (n : ι → ℕ) (f : (i : ι) → Cube (J i) → ℝ),
    (∀ i,Deg (ordinary (J i)).coord (n i) (f i)) →
    Order (D+∑ i,n i) (fun z => expect P (fun x => p x*∏ i,f i (x i)) (ray w s z))
  have k : H D p := by
    apply t.by_var H
    · intro a n f d
      have b := (Order.constant (k:=0) (a:ℂ)).mul (Order.prod univ n
        (fun i z => ∑ y,(P i).law (ray w s z i) y*f i y) (fun i => (P i).order (d i) (w i) (s i)))
      convert b using 1
      ext1 z; unfold expect
      rw [Fintype.prod_sum (κ:=fun i => Cube (J i)),mul_sum]; apply sum_congr rfl; intro x _
      rw [prod_mul_distrib,ofReal_mul,ofReal_prod]; ring
    · intro j a b u v n f d
      have l := (u n f d).add (v n f d); convert l using 1
      ext1 z; simp only [expect,add_mul,ofReal_add,sum_add_distrib]
    · intro j a u e n f d
      let i := e.1
      let m := fun t => n t+(if t=i then 1 else 0)
      let F := fun (t : ι) (y : Cube (J t)) => if h : t=i then f t y*bit (h.symm ▸ e.2) y else f t y
      have l : ∀ t,Deg (ordinary (J t)).coord (m t) (F t) := by
        intro t; by_cases h : t=i
        · subst t; simp only [m,F,ite_true,dite_true]; exact (d _).mul (Deg.var _)
        · simpa only [m,F,ite_eq_right h,dite_eq_right h,add_zero] using d t
      have eq : ∑ t,m t=(∑ t,n t)+1 := by simp [m,sum_add_distrib]
      have pr (x : Blocks J) : ∏ t,F t (x t)=(∏ t,f t (x t))*(blocks J).coord e x := by
        rw [← mul_prod_erase _ (fun t => F t (x t)) (mem_univ i),
          ← mul_prod_erase _ (fun t => f t (x t)) (mem_univ i)]
        have j : ∏ t ∈ univ.erase i,F t (x t)=∏ t ∈ univ.erase i,f t (x t) := by
          apply prod_congr rfl; intro t h; simp [F,(mem_erase.mp h).1]
        rw [j]; simp only [F,dite_true]; change f i (x i)*bit e.2 (x i)*_=_*bit e.2 (x i); ring
      have y := u m F l; rw [eq] at y
      convert y using 1
      · omega
      · ext1 z; unfold expect; apply sum_congr rfl; intro x _; dsimp only; rw [pr]; push_cast; ring
    · intro j k a u l n f d; exact (u n f d).mono (Nat.add_le_add_right l _)
  simpa using k (fun _ => 0) (fun _ _ => 1) (fun _ => Deg.const 1)

theorem unit_bound (b : ∀ x,|p x|≤1) (u : ι → ℂ) (h : ∀ i,‖u i‖=1) : ‖expect P p u‖≤1 := by
  unfold expect; refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ x : Blocks J,∏ i,‖(P i).law (u i) (x i)‖ := by
      apply sum_le_sum; intro x _; rw [norm_mul,norm_prod,norm_real,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (by positivity) (b x)
    _ = _ := by
      rw [← Fintype.prod_sum (fun i y => ‖(P i).law (u i) y‖)]
      apply prod_eq_one; intro i _
      simp only [(P i).nonneg _ _ (h i),← re_sum,(P i).total _ (norm_ne_zero_iff.mp ((h i) ▸ one_ne_zero)),one_re]

theorem expect_diff (u : ι → ℂ) (i : ι) (z : ℂ) (h : z≠0) :
    DifferentiableAt ℂ (fun a => expect P p (Function.update u i a)) z := by
  unfold expect; apply DifferentiableAt.fun_sum; intro x _
  apply DifferentiableAt.const_mul; apply DifferentiableAt.fun_finsetProd; intro j _
  by_cases a : j=i
  · subst j; simpa using (P i).regular (x i) z h
  · simp only [Function.update_of_ne a]; exact differentiableAt_const _

theorem annulus_bound (d : Deg (blocks J).coord D p) (b : ∀ x,|p x|≤1)
    {R : ℝ} (l : 1≤R) (u : ι → ℂ) (h : ∀ i,R⁻¹≤‖u i‖ ∧ ‖u i‖≤R) : ‖expect P p u‖≤R^D :=
  polytorus l (product_order P p d) (unit_bound P p b) (expect_diff P p) u h

variable {Ω : Type} [Fintype Ω] {M L : ℝ}

theorem substitute (a : Ω → ℂ) (W : ι → ℂ → Ω → ℂ) (U : ι → Ω → ℂ) (c : ι → ℂ)
    (cl : ∀ i,‖c i‖≤L/2) (l : 0<L)
    (d : ∀ i x,HasDerivAt (fun z => W i z x) (U i x) 1)
    (s : ∀ i x,DifferentiableOn ℂ (fun z => W i z x) (Metric.ball 1 L))
    (b : ∀ z : ι → ℂ,(∀ i,z i ∈ Metric.ball 1 L) → ‖∑ x,a x*∏ i,W i (z i) x‖≤M) :
    ‖∑ x,a x*∏ i,(W i 1 x+c i*U i x)‖≤M := by
  let V := fun (S : Finset ι) (z : ι → ℂ) (i : ι) (x : Ω) =>
    if i ∈ S then W i 1 x+c i*U i x else W i (z i) x
  suffices ∀ S,∀ z : ι → ℂ,(∀ i,z i ∈ Metric.ball 1 L) → ‖∑ x,a x*∏ i,V S z i x‖≤M by
    simpa [V] using this univ (fun _ => 1) (fun _ => Metric.mem_ball_self l)
  intro S; induction S using Finset.induction_on with
  | empty => simpa [V] using b
  | @insert i S j ih =>
    intro z h
    let q := fun x => a x*∏ t ∈ univ.erase i,V S z t x
    let F := fun w => ∑ x,q x*W i w x
    have y : ∀ w ∈ Metric.ball 1 L,‖F w‖≤M := by
      intro w e
      have k := ih (Function.update z i w) (by
        intro t; by_cases t' : t=i
        · simpa [t'] using e
        · rw [Function.update_of_ne t']; exact h t)
      convert k using 2; apply sum_congr rfl; intro x _
      rw [← prod_erase_mul _ (fun t => V S (Function.update z i w) t x) (mem_univ i)]
      have r : ∏ t ∈ univ.erase i,V S (Function.update z i w) t x=∏ t ∈ univ.erase i,V S z t x := by
        apply prod_congr rfl; intro t t'; simp only [V,Function.update_of_ne (mem_erase.mp t').1]
      rw [r]; simp [V,q,j,mul_assoc]
    have k : HasDerivAt F (∑ x,q x*U i x) 1 := HasDerivAt.fun_sum fun x _ => (d i x).const_mul _
    have m : DifferentiableOn ℂ F (Metric.ball 1 L) := by
      apply DifferentiableOn.fun_sum; intro x _; exact (s i x).const_mul _
    have e := contract l (cl i) k m y
    convert e using 2; unfold F; rw [mul_sum,← sum_add_distrib]; apply sum_congr rfl; intro x _
    rw [← prod_erase_mul _ (fun t => V (insert i S) z t x) (mem_univ i)]
    have r : ∏ t ∈ univ.erase i,V (insert i S) z t x=∏ t ∈ univ.erase i,V S z t x := by
      apply prod_congr rfl; intro t t'; simp [V,(mem_erase.mp t').1]
    rw [r]; simp only [V,q,mem_insert_self,ite_true]; ring

#print axioms annulus_bound
#print axioms substitute
end
end PartialComposition.Spectral
