module
public import ProductEvolution
@[expose] public section
namespace PartialComposition.Spectral
open Finset Complex
open scoped Classical
noncomputable section
variable {ι : Type} [Fintype ι] {J : ι → Type} [∀ i,Fintype (J i)]
variable {g : (i : ι) → Promise (Cube (J i))} {r D n : ℕ}
variable (P : System g r) (p : Blocks J → ℝ)

def mix (i : ι) (x : Cube (J i)) (w : ℂ) :=
  ((1+w)*((P i).plus x:ℂ)^2+(1-w)*((P i).minus x:ℂ)^2)/2

def lift : Field (Cube ι) ι := fun _ w => ∑ x : Blocks J,(p x:ℂ)*∏ i,mix P i (x i) (w i)

theorem lift_form : Form (ordinary ι).coord (Fintype.card ι) 0 (lift P p) := by
  apply Form.sum; intro x _
  have h (s : Finset ι) : Form (ordinary ι).coord s.card 0
      (fun _ (w : ι → ℂ) => (p x:ℂ)*∏ i ∈ s,mix P i (x i) (w i)) := by
    induction s using Finset.induction_on with
    | empty => simp only [card_empty,prod_empty,mul_one]; exact .scalar (.const _)
    | @insert i s a ih =>
      let u := (P i).plus (x i); let v := (P i).minus (x i)
      have l : Form (ordinary ι).coord 1 0 (fun _ (w : ι → ℂ) => mix P i (x i) (w i)) := by
        convert ((Form.scalar (I:=ι) (Deg.const ((u^2+v^2)/2))).mono (by decide : 0≤1) le_rfl).add
          ((Form.scalar (Deg.const ((u^2-v^2)/2))).slot i) using 1
        funext y w; unfold mix u v; push_cast; ring
      rw [card_insert_of_notMem a]; convert ih.mul l using 1; funext y w; rw [prod_insert a]; ring
  exact h univ

def radius (n : ℕ) : ℝ := 1+1/(2*n)

theorem lift_bound (d : Deg (blocks J).coord D p) (b : ∀ x,|p x|≤1) (l : 0<n) (e : 16384*n≤r)
    (z : Cube ι) (t : ℂ) (q : ‖t‖≤128) : ‖Form.line (lift P p) bit z 0 t‖≤radius n^D := by
  have h : (1:ℝ)≤n := by exact_mod_cast l
  have j : 0<r := by omega
  let L : ℝ := 1/(4*n)
  have hl : 0<L := by unfold L; positivity
  let c := fun i => t*sgn (z i)*I/(2*(P i).rate)
  have a (i : ι) : ‖c i‖≤L/2 := by
    have f : (16384:ℝ)*n≤r := by exact_mod_cast e
    have y := (P i).bound
    have u : 0<(P i).rate := by linarith
    unfold c L; rw [norm_div,norm_mul,norm_I,mul_one,norm_mul,norm_real,Real.norm_eq_abs,abs_sgn,mul_one,
      norm_mul,Complex.norm_ofNat,norm_real,Real.norm_eq_abs,abs_of_pos u]
    field_simp; nlinarith [mul_le_mul_of_nonneg_right q (Nat.cast_nonneg (α:=ℝ) n)]
  have m (w : ℂ) (k : w ∈ Metric.ball (1:ℂ) L) : (radius n)⁻¹≤‖w‖ ∧ ‖w‖≤radius n := by
    rw [Metric.mem_ball,dist_eq_norm] at k
    have v := abs_le.mp ((abs_norm_sub_norm_le w 1).trans k.le)
    rw [norm_one] at v
    have y : (radius n)⁻¹≤1-L := by
      rw [inv_le_iff_one_le_mul₀ (by unfold radius; positivity)]; unfold L radius; field_simp; nlinarith
    have u : L≤1/(2*n) := by unfold L; field_simp; linarith
    constructor
    · linarith
    · unfold radius; linarith
  have k := substitute (fun x => (p x:ℂ)) (fun i w x => (P i).law w (x i))
    (fun i x => (P i).changeAt (x i)) c a hl (fun i x => (P i).derivative (x i)) (by
      intro i x w v
      have nz : w≠0 := norm_pos_iff.mp (lt_of_lt_of_le (by unfold radius; positivity) (m w v).1)
      exact ((P i).regular (x i) w nz).differentiableWithinAt)
    (fun u h => annulus_bound P p d b (R:=radius n) (by unfold radius; simp) u (fun i => m _ (h i)))
  simp only [c,Pair.affine _ _ _ _ j] at k
  simpa only [Form.line,lift,Pi.zero_apply,zero_add,bit,mix,mul_comm t] using k

theorem small_tail (l : 0<n) (D : ℕ) : radius n^D*(2/128)^(D/n+1) ≤ 1/32 := by
  have g : 1 ≤ radius n := by unfold radius; simp
  have e : radius n^n ≤ 2 := by
    calc
      _ ≤ (Real.exp (1/(2*n)))^n := by
        apply pow_le_pow_left₀ (by linarith); unfold radius; rw [add_comm]; apply Real.add_one_le_exp
      _ = Real.exp (1/2) := by rw [← Real.exp_nat_mul]; congr 1; field_simp
      _ ≤ 2 := by
        have a := Real.add_one_le_exp (-(1/2)); rw [Real.exp_neg] at a
        rw [← one_div,le_div_iff₀ (Real.exp_pos _)] at a; linarith
  have t := Nat.lt_mul_div_succ D l
  have p : radius n^D ≤ 2^(D/n+1) := by
    apply (pow_le_pow_right₀ g t.le).trans; rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) e _
  apply (mul_le_mul_of_nonneg_right p (by positivity : 0≤(2/128:ℝ)^(D/n+1))).trans
  rw [← mul_pow,pow_succ]
  have u := pow_le_one₀ (by norm_num : (0:ℝ)≤2*(2/128)) (by norm_num) (n:=D/n)
  linarith

def avg (z : Cube ι) := ∑ x : Blocks J,p x*∏ i,(P i).selected (z i) (x i)

theorem at_one (z : Cube ι) : Form.line (lift P p) bit z 0 1=(avg P p z:ℂ) := by
  simp only [Form.line,lift,avg,Pi.zero_apply,zero_add,mul_one,ofReal_sum,ofReal_mul,ofReal_prod]
  apply sum_congr rfl; intro x _; congr 1; apply prod_congr rfl; intro i _
  unfold bit; cases z i <;> norm_num [sgn,mix,Pair.selected]

omit [∀ i,Fintype (J i)] in
theorem complete_value (f : Promise (Cube ι)) {x : Blocks J} {z : Cube ι} (e : complete g x z) :
    composition f g x=f z := by
  unfold composition; have u : ∃ z,complete g x z := ⟨z,e⟩
  rw [dite_eq_left u]; congr 1; ext i; exact Option.some.inj ((u.choose_spec i).symm.trans (e i))

theorem averaged {f : Promise (Cube ι)} (h : Approx (blocks J) (composition f g) D p (1/3)) :
    (∀ z,|avg P p z|≤1) ∧ ∀ z w,f z=some w → 1/3≤sgn w*avg P p z := by
  let W := fun (z : Cube ι) (x : Blocks J) => ∏ i,(P i).selected (z i) (x i)
  have a (z x) : 0≤W z x := by
    apply prod_nonneg; intro i _; unfold Pair.selected; split <;> exact sq_nonneg _
  have b (z) : ∑ x,W z x=1 := by
    unfold W; rw [← Fintype.prod_sum (fun i y => (P i).selected (z i) y)]
    exact prod_eq_one fun i _ => (P i).selected_total _
  constructor
  · intro z; apply (abs_sum_le_sum_abs ..).trans; rw [← b z]; apply sum_le_sum; intro x _
    rw [abs_mul,abs_of_nonneg (a z x)]; exact mul_le_of_le_one_left (a z x) (h.2.1 x)
  · intro z w e; unfold avg; rw [mul_sum]
    calc
      _ = ∑ x,(1/3)*W z x := by rw [← mul_sum,b,mul_one]
      _ ≤ _ := by
        apply sum_le_sum; intro x _; rw [← mul_assoc]
        by_cases t : complete g x z
        · exact mul_le_mul_of_nonneg_right (h.2.2 x w ((complete_value f t).trans e)) (a z x)
        unfold complete at t; push Not at t; obtain ⟨i,l⟩ := t
        have k : W z x=0 := prod_eq_zero (mem_univ i) ((P i).selected_support _ _ l)
        change _ ≤ _*W z x; rw [k,mul_zero,mul_zero]

theorem extract (d : Deg (blocks J).coord D p) (b : ∀ x,|p x|≤1) (l : 0<n) (e : 16384*n≤r) :
    ∃ Q,Deg (ordinary ι).coord (D/n) Q ∧ ∀ z,|avg P p z-Q z|≤1/32 := by
  have h := lift_form P p
  have j := h.truncate bit (m:=1) (fun i => Deg.var _) (D/n)
  obtain ⟨Q,a,u⟩ := j.apply_real (m:=0) (fun _ _ => 0) (fun _ => Deg.const 0)
  refine ⟨Q,by simpa using a,fun z => ?_⟩
  have s := h.line_poly bit z 0
  have k := Disk.tail (p:=Disk.series (Form.line (lift P p) bit z 0)) (D/n+1)
    (show (1:ℝ)≤128 by norm_num) (by intro t q; rw [s.eval]; exact lift_bound P p d b l e z t q)
  have g := k.trans (small_tail l D)
  rw [s.eval,at_one] at g
  have v : Form.cut (lift P p) bit (D/n) z 0=(Q z:ℂ) := by
    change Form.cut (lift P p) bit (D/n) z (fun _ => 0)=(Q z:ℂ)
    simpa only [ofReal_zero] using u z
  unfold Form.cut at v
  rw [v,← ofReal_sub,norm_real,Real.norm_eq_abs] at g; exact g

#print axioms averaged
#print axioms extract
end
end PartialComposition.Spectral
