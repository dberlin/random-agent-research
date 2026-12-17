module
public import TaylorCut
@[expose] public section
namespace PartialComposition.Ellipse
open Polynomial Complex
open scoped Classical ComplexConjugate
noncomputable section
variable {Ω ι J : Type} {x : J → Ω → ℝ} {F : Field Ω ι} {d c : ℕ}

def arc (u v : ℝ) (z : ℂ) := ((u+I*v)+(u-I*v)*z^2)/(2*z)

theorem edge (u v : ℝ) (h : u^2+v^2≤1) (z : ℂ) (q : ‖z‖=1) :
    ∃ t : ℝ,|t|≤1 ∧ arc u v z=t := by
  have a := Complex.sq_norm z
  rw [q,normSq_apply] at a
  have b : z*conj z=1 := by rw [mul_conj,normSq_eq_norm_sq,q]; norm_num
  refine ⟨u*z.re+v*z.im,?_,?_⟩
  · rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one,sq_abs]; nlinarith [sq_nonneg (u*z.im-v*z.re),
      congrArg (fun y => y*(u^2+v^2)) a]
  · have t : z≠0 := norm_ne_zero_iff.mp (by rw [q]; norm_num)
    have e : arc u v z=((u+I*v)*conj z+(u-I*v)*z)/2 := by
      rw [arc,div_eq_iff (by exact mul_ne_zero (by norm_num) t)]
      linear_combination -(↑u+I*↑v)*b
    rw [e]; apply Complex.ext <;> simp
    ring

theorem realize (r : ℝ) (hr : 1<r) (w : ℂ) (t : ℝ) (l : |t|≤1)
    (q : ‖w-t‖≤(r-1)^2/(2*r)) :
    ∃ u v : ℝ,u^2+v^2≤1 ∧ arc u v (r:ℂ)⁻¹=w := by
  let a := (r^2+1)/(2*r)
  let b := (r^2-1)/(2*r)
  have rp : 0<r := by linarith
  have ap : 0<a := by unfold a; positivity
  have bp : 0<b := div_pos (by nlinarith) (by positivity)
  have eq : a^2-1=b^2 := by unfold a b; field_simp; ring
  have f : ‖w+1‖+‖w-1‖ ≤ 2*a := by
    have g : ‖(t:ℂ)+1‖+‖(t:ℂ)-1‖=2 := by
      rw [← Complex.ofReal_one,← Complex.ofReal_add,← Complex.ofReal_sub,norm_real,norm_real,
        Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg,abs_of_nonpos] <;> rw [abs_le] at l <;> linarith
    have s := norm_add_le (w-t) ((t:ℂ)+1)
    have u := norm_add_le (w-t) ((t:ℂ)-1)
    rw [show w-t+((t:ℂ)+1)=w+1 by ring] at s
    rw [show w-t+((t:ℂ)-1)=w-1 by ring] at u
    have v : a=1+(r-1)^2/(2*r) := by unfold a; field_simp; ring
    linarith
  have p := ellipse (x:=w.re) (y:=w.im) (norm_nonneg _) (norm_nonneg _)
    (by rw [Complex.sq_norm,normSq_apply]; simp; ring) (by rw [Complex.sq_norm,normSq_apply]; simp; ring) f
  rw [eq] at p
  refine ⟨w.re/a,w.im/b,?_,?_⟩
  · field_simp; nlinarith
  · have rc : (r:ℂ)≠0 := by exact_mod_cast rp.ne'
    have ac : (a:ℂ)≠0 := by exact_mod_cast ap.ne'
    have bc : (b:ℂ)≠0 := by exact_mod_cast bp.ne'
    calc
      _ = (w.re/a:ℝ)*(a:ℂ)+(w.im/b:ℝ)*(b:ℂ)*I := by
        generalize w.re/a=u,w.im/b=v
        unfold arc a b; push_cast; field_simp; ring
      _ = w := by rw [ofReal_div w.re a,ofReal_div w.im b,div_mul_cancel₀ _ ac,div_mul_cancel₀ _ bc,re_add_im]

theorem clear (f : Form x d c F) (o : Ω) (u v : ι → ℝ) :
    ∃ P : ℂ[X],∀ z : ℂ,z≠0 → P.eval z=z^d*F o (fun i => arc (u i) (v i) z) := by
  induction f with
  | scalar => exact ⟨C _,fun z _ => by rw [eval_C,pow_zero,one_mul]⟩
  | add _ _ ih jh =>
    obtain ⟨p,a⟩ := ih; obtain ⟨q,b⟩ := jh
    exact ⟨p+q,fun z h => by rw [eval_add,a _ h,b _ h,mul_add]⟩
  | slot i _ ih =>
    obtain ⟨p,a⟩ := ih
    refine ⟨p*((C (u i+I*v i)+C (u i-I*v i)*X^2)*C ((2:ℂ)⁻¹)),fun z h => ?_⟩
    have q : ((u i:ℂ)+I*v i+((u i:ℂ)-I*v i)*z^2)*2⁻¹=z*arc (u i) (v i) z := by
      unfold arc; field_simp
    simp only [eval_mul,eval_C,eval_add,eval_pow,eval_X,a z h,q]; rw [pow_succ]; ring
  | @mono m _ d _ _ _ h _ ih =>
    obtain ⟨p,a⟩ := ih
    refine ⟨X^(d-m)*p,fun z hz => ?_⟩
    rw [eval_mul,eval_pow,eval_X,a _ hz,← mul_assoc,← pow_add,Nat.sub_add_cancel h]

theorem growth (f : Form x d c F) (o : Ω)
    (b : ∀ y : ι → ℝ,(∀ i, |y i|≤1) → ‖F o (fun i => y i)‖≤1)
    (r : ℝ) (hr : 1<r) (w : ι → ℂ) (t : ι → ℝ) (l : ∀ i, |t i|≤1)
    (q : ∀ i, ‖w i-t i‖≤(r-1)^2/(2*r)) : ‖F o w‖ ≤ r^d := by
  choose u v a e using fun i => realize r hr (w i) (t i) (l i) (q i)
  obtain ⟨p,h⟩ := clear f o u v
  have g : ∀ z : ℂ,‖z‖=1 → ‖p.eval z‖≤1 := by
    intro z hz
    choose y l j using fun i => edge _ _ (a i) z hz
    have nz : z≠0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
    rw [h z nz,norm_mul,norm_pow,hz,one_pow,one_mul,funext j]; exact b y l
  have rp : 0<r := by linarith
  have n : ‖(r:ℂ)⁻¹‖=r⁻¹ := by rw [norm_inv,norm_real,Real.norm_eq_abs,abs_of_pos rp]
  have k := Disk.inside zero_lt_one g (r:ℂ)⁻¹ (n.le.trans (inv_le_one_of_one_le₀ hr.le))
  rw [h _ (by exact inv_ne_zero (by exact_mod_cast rp.ne')),funext e,norm_mul,norm_pow,n,inv_pow,
     ← div_eq_inv_mul,div_le_one (by positivity)] at k; exact k

#print axioms growth
end
end PartialComposition.Ellipse
