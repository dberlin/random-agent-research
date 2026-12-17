module
public import LegalVectors
@[expose] public section
namespace PartialComposition.Spectral
open Finset Complex Polynomial
open scoped Classical ComplexConjugate
noncomputable section
variable {Ω ι : Type} [Fintype Ω] {x : ι → Ω → ℝ} {g : Promise Ω} {r k : ℕ}

/-- Clearing a pole of order at most `k` gives an ordinary polynomial. -/
def Order (k : ℕ) (f : ℂ → ℂ) := ∃ P : ℂ[X],∀ z : ℂ,z≠0 → P.eval z=z^k*f z
namespace Order

theorem add {f g : ℂ → ℂ} (a : Order k f) (b : Order k g) : Order k (fun z => f z+g z) := by
  obtain ⟨p,h⟩ := a; obtain ⟨q,t⟩ := b
  exact ⟨p+q,fun z n => by rw [eval_add,h z n,t z n,mul_add]⟩

theorem sum {J : Type} (s : Finset J) (f : J → ℂ → ℂ) (a : ∀ i ∈ s, Order k (f i)) :
    Order k (fun z => ∑ i ∈ s,f i z) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,fun _ _ => by simp⟩
  | @insert i s h ih =>
    simp only [sum_insert h]; exact (a _ (mem_insert_self ..)).add (ih fun j q => a _ (mem_insert_of_mem q))

theorem constant (c : ℂ) : Order k (fun _ => c) := ⟨X^k*C c,fun _ _ => by simp only [eval_mul,eval_pow,eval_X,eval_C]⟩

theorem mul {a b : ℕ} {f g : ℂ → ℂ} (l : Order a f) (h : Order b g) : Order (a+b) (fun z => f z*g z) := by
  obtain ⟨p,e⟩ := l; obtain ⟨q,t⟩ := h
  exact ⟨p*q,fun z n => by rw [eval_mul,e z n,t z n,pow_add]; ring⟩

theorem mono {f : ℂ → ℂ} (h : Order k f) (q : k≤r) : Order r f := by
  obtain ⟨p,e⟩ := h
  exact ⟨X^(r-k)*p,fun z n => by rw [eval_mul,eval_pow,eval_X,e z n,← mul_assoc,← pow_add,Nat.sub_add_cancel q]⟩

theorem term (a b : ℕ) (q : b≤k+a) (w c : ℂ) :
    Order k (fun z => (w*z)^a*((w*z)⁻¹)^b*c) := by
  refine ⟨X^(k+a-b)*C (w^a*(w⁻¹)^b*c),fun z n => ?_⟩
  dsimp only
  rw [eval_mul,eval_pow,eval_X,eval_C,mul_pow,mul_inv,mul_pow]
  have e : z^(k+a-b)*z^b=z^k*z^a := by rw [← pow_add,Nat.sub_add_cancel q,pow_add]
  rw [inv_pow z]; field_simp; linear_combination (w^a*(w⁻¹)^b*c)*e
end Order

namespace Pair
variable (P : Pair x g r)

def wave (p : V Ω) (z : ℂ) (i : Ω) := ∑ a ∈ range (r+1), z^(r-a)*(layer x P.v r a p i:ℂ)

def amp (z : ℂ) (i : Ω) := P.wave P.plus z i-I*P.wave P.minus z i

def partner (z : ℂ) (i : Ω) := P.wave P.plus z⁻¹ i+I*P.wave P.minus z⁻¹ i

def law (z : ℂ) (i : Ω) := P.amp z i*P.partner z i/2

def selected (s : Bool) (i : Ω) := if s then (P.plus i)^2 else (P.minus i)^2

def changeAt (i : Ω) : ℂ := -I*P.rate*((P.plus i:ℂ)^2-(P.minus i:ℂ)^2)

theorem wave_one (p : V Ω) (i : Ω) : P.wave p 1 i=(p i:ℂ) := by simp [wave,← ofReal_sum,resolve]

theorem wave_deriv (p : V Ω) (i : Ω) :
    HasDerivAt (fun z => P.wave p z i) (A x P.v r p i:ℂ) 1 := by
  have e := HasDerivAt.fun_sum (u:=range (r+1)) (fun a _ =>
    ((hasDerivAt_id' (1:ℂ)).fun_pow (r-a)).mul_const (layer x P.v r a p i:ℂ))
  simpa only [wave,A,LinearMap.sum_apply,Finset.sum_apply,LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,
    one_pow,mul_one,ofReal_sum,ofReal_mul,ofReal_natCast] using e

theorem wave_back (p : V Ω) (i : Ω) : HasDerivAt (fun z => P.wave p z⁻¹ i) (-(A x P.v r p i:ℂ)) 1 := by
  have e := hasDerivAt_inv (one_ne_zero : (1:ℂ)≠0)
  have d : HasDerivAt (fun z => P.wave p z i) (A x P.v r p i:ℂ) (1:ℂ)⁻¹ := by
    rw [inv_one]; exact P.wave_deriv p i
  have h := d.comp (1:ℂ) e
  simpa only [Function.comp_def,one_pow,inv_one,mul_neg,mul_one] using h

theorem regular (i : Ω) (z : ℂ) (h : z≠0) : DifferentiableAt ℂ (fun w => P.law w i) z := by
  unfold law amp partner wave; fun_prop (disch:=assumption)

theorem derivative (i : Ω) : HasDerivAt (fun z => P.law z i) (P.changeAt i) 1 := by
  have a := (P.wave_deriv P.plus i).sub (HasDerivAt.const_mul I (P.wave_deriv P.minus i))
  have b := (P.wave_back P.plus i).add (HasDerivAt.const_mul I (P.wave_back P.minus i))
  convert (a.fun_mul b).div_const 2 using 1
  · rfl
  simp only [Pi.sub_apply,Pi.add_apply,inv_one,wave_one,changeAt]
  have l := congrArg Complex.ofReal (P.eigenL i); have t := congrArg Complex.ofReal (P.eigenR i)
  push_cast at l t
  linear_combination I*l-I*t

theorem start (i : Ω) : P.law 1 i=((P.plus i:ℂ)^2+(P.minus i:ℂ)^2)/2 := by
  simp only [law,amp,partner,inv_one,wave_one]; rw [mul_comm,← sq_sub_sq,mul_pow,I_sq]; ring

theorem nonneg (i : Ω) (z : ℂ) (h : ‖z‖=1) : ‖P.law z i‖=(P.law z i).re := by
  have g : z⁻¹=conj z := inv_eq_of_mul_eq_one_right (by rw [mul_conj,normSq_eq_norm_sq,h]; norm_num)
  have e : P.partner z i=conj (P.amp z i) := by simp [partner,amp,wave,g]
  rw [law,e,mul_conj]; simp [norm_real,Real.norm_eq_abs,abs_of_nonneg (normSq_nonneg _)]

theorem affine (t : ℂ) (s : Bool) (i : Ω) (q : 0<r) :
    P.law 1 i+(t*sgn s*I/(2*P.rate))*P.changeAt i =
    ((1+t*sgn s)*(P.plus i:ℂ)^2+(1-t*sgn s)*(P.minus i:ℂ)^2)/2 := by
  have l : (P.rate:ℂ)≠0 := by
    have u : (0:ℝ)<r := by exact_mod_cast q
    exact_mod_cast (show 0<P.rate by linarith [P.bound]).ne'
  rw [start,changeAt]; field_simp; linear_combination -t*sgn s*((P.plus i:ℂ)^2-(P.minus i:ℂ)^2)*I_sq

theorem selected_total (s : Bool) : ∑ i,P.selected s i=1 := by
  cases s
  · simpa only [selected,Bool.false_eq_true,ite_false,dot,sq] using P.unitR
  · simpa only [selected,ite_true,dot,sq] using P.unitL

theorem selected_support (s : Bool) (i : Ω) (h : g i≠some s) : P.selected s i=0 := by
  cases s
  · simp [selected,P.right i h]
  · simp [selected,P.left i h]

def mode (a : ℕ) (i : Ω) : ℂ := layer x P.v r a P.plus i-I*layer x P.v r a P.minus i

def coeff (f : V Ω) (a b : ℕ) := ∑ i,P.mode a i*conj (P.mode b i)*f i/2

theorem cross {f : V Ω} (d : Deg x k f) {a b : ℕ} (l : a≤r) (h : b≤r)
    (n : a+k<b ∨ b+k<a) : P.coeff f a b=0 := by
  have e (p q : V Ω) :
      ∑ i,(layer x P.v r a p i:ℂ)*layer x P.v r b q i*f i=0 := by
    exact_mod_cast band x P.v r l h d n p q
  let u := P.plus
  let v := P.minus
  calc
    _ = ((∑ i,(layer x P.v r a u i:ℂ)*layer x P.v r b u i*f i)+
        I*(∑ i,(layer x P.v r a u i:ℂ)*layer x P.v r b v i*f i)-
        I*(∑ i,(layer x P.v r a v i:ℂ)*layer x P.v r b u i*f i)-
        I^2*(∑ i,(layer x P.v r a v i:ℂ)*layer x P.v r b v i*f i))/2 := by
      simp only [coeff,mode,map_sub,map_mul,conj_I,conj_ofReal,mul_sum,← sum_add_distrib,
        ← sum_sub_distrib,sum_div,u,v]
      apply sum_congr rfl; intros; ring
    _ = _ := by rw [e,e,e,e]; ring

theorem moments (z : ℂ) (f : V Ω) : ∑ i,P.law z i*f i=
    ∑ a ∈ range (r+1),∑ b ∈ range (r+1),z^(r-a)*(z⁻¹)^(r-b)*P.coeff f a b := by
  have h (i : Ω) : P.amp z i=∑ a ∈ range (r+1),z^(r-a)*P.mode a i := by
    unfold amp wave mode; rw [mul_sum,← sum_sub_distrib]; apply sum_congr rfl; intros; ring
  have t (i : Ω) : P.partner z i=∑ b ∈ range (r+1),(z⁻¹)^(r-b)*conj (P.mode b i) := by
    simp only [partner,wave,mode,map_sub,map_mul,conj_I,conj_ofReal,mul_sum,← sum_add_distrib]
    apply sum_congr rfl; intros; ring
  simp only [law,h,t,coeff,mul_sum,sum_mul,sum_div]
  rw [sum_comm (s:=univ),sum_comm (s:=range (r+1)) (t:=range (r+1))]
  apply sum_congr rfl; intro _ _; rw [sum_comm]
  apply sum_congr rfl; intro _ _; apply sum_congr rfl; intros; ring

theorem order {f : V Ω} (d : Deg x k f) (w : ℂ) (s : Bool) :
    Order k (fun z => ∑ i,P.law (w*(if s then z else z⁻¹)) i*f i) := by
  simp only [moments]
  apply Order.sum; intro a l; apply Order.sum; intro b h
  simp only [mem_range] at l h
  by_cases n : a+k<b ∨ b+k<a
  · simp only [P.cross d (by omega : a≤r) (by omega : b≤r) n,mul_zero]; exact Order.constant _
  cases s
  · simp only [Bool.false_eq_true,ite_false,mul_inv,inv_inv]
    convert Order.term (k:=k) (r-b) (r-a) (by omega) w⁻¹ (P.coeff f a b) using 1
    ext1 z; rw [mul_inv,inv_inv,mul_comm ((w⁻¹*z)^(r-b))]
  · exact Order.term _ _ (by omega) _ _

theorem total (z : ℂ) (nz : z≠0) : ∑ i,P.law z i=1 := by
  have e (w : ℂ) (h : w≠0) : ∑ i,P.law w i=
      ∑ a ∈ range (r+1),P.coeff (fun _ => 1) a a := by
    have t := P.moments w (fun _ => 1); simp only [ofReal_one,mul_one] at t; rw [t]
    apply sum_congr rfl; intro a l; rw [sum_eq_single a]
    · rw [inv_pow,mul_inv_cancel₀ (pow_ne_zero _ h),one_mul]
    · intro b j t
      simp only [mem_range] at l j
      rw [P.cross (Deg.const 1) (by omega : a≤r) (by omega : b≤r) (by omega),mul_zero]
    · exact fun g => (g l).elim
  rw [e z nz,← e 1 one_ne_zero]
  simp only [start,← sum_div,sum_add_distrib,sq,← ofReal_mul,← ofReal_sum]
  change ((dot P.plus P.plus:ℂ)+(dot P.minus P.minus:ℂ))/2=1
  rw [P.unitL,P.unitR]; norm_num

#print axioms order
#print axioms total
#print axioms derivative
#print axioms affine
end Pair
end
end PartialComposition.Spectral
