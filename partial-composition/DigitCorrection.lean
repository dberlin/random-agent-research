module
public import MaskMixing
@[expose] public section
namespace PartialComposition.Secret
open Finset Interpolate
open scoped Classical
noncomputable section
variable {T A : Type} [Fintype T] [Fintype A] [AddCommGroup A] {D : ℕ} {δ : ℝ}

abbrev Scalar := Field Unit Unit
def Simple (d : ℕ) := Form (fun (_ : Unit) (_ : Unit) => (0:ℝ)) (I:=Unit) d 0

theorem real_line {I : Type} {F : Field Unit I}
    (h : Form (fun (_ : Unit) (_ : Unit) => (0:ℝ)) D 0 F)
    (v : I → Scalar) (l : ∀ i,Simple 1 (v i)) : Simple D (fun z w => F z (fun i => v i z w)) := by
  generalize e : (0:ℕ)=c at h
  induction h with
  | scalar t => exact Form.scalar (t.mono e.ge)
  | add _ _ ih jh => exact Form.add (ih e) (jh e)
  | slot i _ ih => exact Form.mul (ih e) (l i)
  | mono _ h g ih => exact Form.mono (ih (by omega)) h (le_refl _)

def bias (D : ℕ) : ℝ := 1/(64*D^2)

omit [AddCommGroup A] in
/-- A signed mixture of planted words can be extrapolated through any
    admissible ellipse, independently of the decoder. -/
theorem planted_extrapolate (c : (T → A) → ℝ) {f : Row T A → ℝ}
    (h : Deg (ordinary _).coord D f) (v : 0<δ) {a₀ r : ℝ}
    (ha : 0 ≤ a₀) (hm : a₀ ≤ 1/2) (hr : 1 < r) (reach : 4*a₀ ≤ (r-1)^2/(2*r))
    (b : ∀ p, a₀ ≤ p → p ≤ 1 → |∑ x, c x * ∑ z, spread p x z * f z| ≤ δ) :
    |∑ x, c x * ∑ z, spread 0 x z * f z| ≤ r^D * δ := by
  obtain ⟨F,a,e⟩ := Interpolate.polynomial h (fun (_ : Unit) (_ : Unit) => (0:ℝ))
  let u := fun t : ℝ => (t+1)/4+a₀
  let V := fun (x : T → A) (i : T × A) (_ : Unit) (w : Unit → ℂ) =>
    if i.2=x i.1 then (1:ℂ) else w ()/2+(2*(a₀:ℂ)-1/2)
  have l (x i) : Simple 1 (V x i) := by
    unfold V; split
    · unfold Simple; simpa only [Complex.ofReal_one] using (Form.scalar (Deg.const (1:ℝ))).mono (by decide : 0≤1) (le_refl 0) (I:=Unit)
        (x:=fun (_ : Unit) (_ : Unit) => (0:ℝ))
    · unfold Simple
      convert (Form.slot () (Form.scalar (Deg.const (1/2)))).add
        ((Form.scalar (Deg.const (2*a₀-1/2))).mono (by decide : 0≤1) (le_refl 0)) using 1
      funext z w; push_cast; ring
  let G : Scalar := fun z w => ∑ x : T → A, ((c x/δ:ℝ):ℂ)*F z (fun i => V x i z w)
  have t : Simple D G := by
    apply Form.sum; intro x _
    simpa only [zero_add] using (Form.scalar (Deg.const (c x/δ))).mul (real_line a (V x) (l x))
  have eval (w : Unit → ℝ) : G () (fun i => w i) =
      ((∑ x, c x * ∑ z, spread (u (w ())) x z * f z)/δ:ℝ) := by
    have y (x : T → A) : F () (fun i => V x i () (fun i => w i)) =
        ((∑ z,spread (u (w ())) x z*f z:ℝ):ℂ) := by
      let q := fun i => 2*seeded (u (w ())) x i-1
      have k : (fun i => V x i () (fun i => w i))=fun i => (q i:ℂ) := by
        ext1 i; unfold V q seeded u; split <;> push_cast <;> ring
      have q' : prob q=spread (u (w ())) x := by
        funext z; apply prod_congr rfl; intro i _; unfold q coin sgn; split <;> ring
      rw [k,e,value,q']; congr 2; ext; simp
    unfold G; rw [sum_div,Complex.ofReal_sum]; apply sum_congr rfl; intro x _; rw [y]; push_cast; ring
  let z := -1-4*a₀
  have m := Ellipse.growth t () (by
    intro w h; rw [eval,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos v,div_le_one v]
    have x := abs_le.mp (h ()); apply b <;> unfold u <;> linarith) r hr (fun _ => (z:ℂ)) (fun _ => -1)
    (by simp) (by
      intro i; rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (by unfold z; linarith)]
      unfold z; linarith)
  rw [eval (fun _ => z),show u z=0 by unfold u z; ring,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos v] at m
  exact (div_le_iff₀ v).mp m

theorem extrapolate (d : 0<D) (s : A) {f : Row T A → ℝ}
    (h : Deg (ordinary _).coord D f) (v : 0<δ)
    (b : ∀ p,bias D≤p → p≤1 → |gap s p f|≤δ) : |gap s 0 f|≤2*δ := by
  have p : (1:ℝ)≤D := by exact_mod_cast d
  have hq : 0<bias D := by unfold bias; positivity
  have hm : bias D ≤ 1/2 := by unfold bias; field_simp; nlinarith
  let r := 1+1/(2*(D:ℝ))
  have hr : 1<r := by unfold r; simp [d]
  have reach : 4*bias D ≤ (r-1)^2/(2*r) := by unfold r bias; field_simp; nlinarith
  have e2 : r^D ≤ 2 := by
    calc
      _ ≤ (Real.exp (1/(2*D)))^D := by
        apply pow_le_pow_left₀ (by linarith); unfold r; rw [add_comm]; apply Real.add_one_le_exp
      _ = Real.exp (1/2) := by rw [← Real.exp_nat_mul]; congr 1; field_simp
      _ ≤ 2 := by
        have w := Real.add_one_le_exp (-(1/2)); rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)] at w; linarith
  exact (planted_extrapolate (fun x => uni (T → A)*diff s x) h v hq.le hm hr reach b).trans
    (mul_le_mul_of_nonneg_right e2 v.le)

def base (s : A) (x : Row T A) := ∑ a : T → A,uni (T → A)*forces s a*spread 0 a x

def common (x : Row T A) := ∑ a : T → A,uni (T → A)*spread 0 a x

theorem mass [Nonempty T] (s : A) : ∑ x : Row T A,base s x=1 := by
  unfold base; rw [sum_comm]; simp only [← mul_sum,spread_zero,sum_ite_eq',mem_univ,ite_true,mul_one]
  rw [mul_sum]; exact forces_total (T:=T) s

theorem base_pos (s : A) (x : Row T A) : 0≤base s x := by
  unfold base; apply sum_nonneg; intro a _; rw [spread_zero]; unfold forces uni; split_ifs <;> positivity

theorem good (s : A) (x : Row T A) (h : base s x≠0) : ∃ a : T → A,∑ i,a i=s ∧ x=single a := by
  by_contra! e; apply h; unfold base; apply sum_eq_zero; intro a _
  rw [spread_zero]; by_cases l : ∑ i,a i=s
  · simp [e a l]
  · simp [forces,l]

theorem evaluate (s : A) (f : Row T A → ℝ) :
    ∑ x,(base s x-common x)*f x=gap s 0 f := by
  unfold base common gap; simp only [← sum_sub_distrib,sum_mul,mul_sum]; rw [sum_comm]
  apply sum_congr rfl; intro a _; apply sum_congr rfl; intro x _; unfold diff; ring

theorem extend_small {Ω : Type} [Fintype Ω] (S : Submodule ℝ (Ω → ℝ)) (a : Ω → ℝ)
    (l : 0≤δ) (h : ∀ f ∈ S,(∀ x,|f x|≤1) → |∑ x,a x*f x|≤δ) :
    ∃ b : Ω → ℝ,∑ x,|b x|≤δ ∧ ∀ f ∈ S,∑ x,b x*f x=∑ x,a x*f x := by
  let L : S →ₗ[ℝ] ℝ := {
    toFun := fun f => ∑ x,a x*f.val x
    map_add' := by intros; simp [mul_add,sum_add_distrib]
    map_smul' := by intros; simp [mul_left_comm,mul_sum] }
  have v (f : S) : ‖L f‖≤δ*‖f‖ := by
    by_cases t : f=0
    · simp [t]
    have p := norm_pos_iff.mpr t
    have b : ‖‖f‖⁻¹ • f‖ ≤ 1 := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),inv_mul_cancel₀ p.ne']
    have q : ‖L (‖f‖⁻¹ • f)‖≤δ := by
      rw [Real.norm_eq_abs]; apply h _ (‖f‖⁻¹ • f).property
      intro x; rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm (‖f‖⁻¹ • f).val x).trans b
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),← div_eq_inv_mul,div_le_iff₀ p] at q
    exact q
  let L' := L.mkContinuous δ v
  obtain ⟨g,m,e⟩ := exists_extension_norm_eq S L'
  let b := fun x : Ω => g (Pi.single x 1)
  have y (f : Ω → ℝ) : ∑ x,b x*f x=g f := by
    have q : (∑ x,f x • Pi.single x (1:ℝ))=f := by ext t; simp [Finset.sum_apply,Pi.single_apply]
    conv_rhs => rw [← q]
    simp [b,map_sum,mul_comm]
  refine ⟨b,?_,fun f t => (y f).trans (m ⟨f,t⟩)⟩
  let w := fun x => if b x<0 then (-1:ℝ) else 1
  have j : ‖w‖≤1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun x => by unfold w; split <;> simp
  have u := (g.le_of_opNorm_le (e.le.trans (L'.opNorm_le_bound l v)) w).trans (mul_le_of_le_one_right l j)
  rw [← y,Real.norm_eq_abs] at u
  apply le_trans _ (le_trans (le_abs_self _) u); apply sum_le_sum; intro x _; unfold w
  split
  · rename_i h; rw [abs_of_neg h,mul_neg_one]
  · rename_i h; rw [abs_of_nonneg (not_lt.mp h),mul_one]

theorem correction (d : 0<D) (s : A) (v : 0<δ)
    (b : (Fintype.card A:ℝ)^2*((Fintype.card A:ℝ)*bias D)⁻¹^Fintype.card T ≤ δ^2) :
    ∃ u : Row T A → ℝ,∑ x,|u x|≤2*δ ∧ ∀ f,Deg (ordinary _).coord D f →
      ∑ x,(base s x+u x)*f x=∑ x,common x*f x := by
  obtain ⟨a,l,t⟩ := extend_small (space (ordinary (T × A)).coord D) (fun x => base s x-common x)
    (show 0≤2*δ by positivity) (by
      intro f h e; rw [evaluate]; apply extrapolate d s h v
      intro p k r
      have j : 0<bias D := by unfold bias; positivity
      apply le_of_sq_le_sq _ v.le; rw [sq_abs]
      have u : ((Fintype.card A:ℝ)*p)⁻¹≤((Fintype.card A:ℝ)*bias D)⁻¹ :=
        inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left k (Nat.cast_nonneg _))
      have q := j.trans_le k
      exact (mixing s q r f e).trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (by positivity) u (Fintype.card T)) (sq_nonneg _)).trans b))
  refine ⟨-a,by simpa using l,fun f h => ?_⟩
  have m := t f h
  simp only [Pi.neg_apply,sub_mul,add_mul,sum_sub_distrib,sum_add_distrib,neg_mul,sum_neg_distrib] at m ⊢; linarith

#check planted_extrapolate
#print axioms planted_extrapolate
#print axioms extrapolate
#print axioms correction
end
end PartialComposition.Secret
