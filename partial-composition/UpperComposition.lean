module
public import WholeCube
@[expose] public section
namespace PartialComposition
open Finset
open scoped Classical
noncomputable section
variable {I Ω J : Type} {x : J → Ω → ℝ} {d m : ℕ}

/-- Linear combinations of monomials, appending one coordinate at a time. -/
theorem Deg.by_var {p : Ω → ℝ} (h : Deg x d p) (P : ℕ → (Ω → ℝ) → Prop)
    (const : ∀ a,P 0 (fun _ => a))
    (add : ∀ {c f g},P c f → P c g → P c (fun z => f z+g z))
    (step : ∀ {c f},P c f → ∀ i,P (c+1) (fun z => f z*x i z))
    (mono : ∀ {a b f},P a f → a≤b → P b f) : P d p := by
  let Q := fun d (p : Ω → ℝ) => ∀ c : ℝ,P d (fun z => c*p z)
  have e : ∀ {b q},Deg x b q → ∀ {a f},Q a f → Q (a+b) (fun z => f z*q z) := by
    intro b q l; induction l with
    | const c =>
      intro a f u k; rw [add_zero]; convert u (k*c) using 1; funext; ring
    | var i =>
      intro a f u k; simp only [← mul_assoc]; exact step (u k) i
    | add _ _ ih jh =>
      intro a f u k; simp only [mul_add]; exact add (ih u k) (jh u k)
    | mul _ _ ih jh =>
      intro a f u; rw [← Nat.add_assoc]; simp only [← mul_assoc]; exact jh (ih u)
    | mono _ l ih => exact fun u k => mono (ih u k) (Nat.add_le_add_left l _)
  simpa only [zero_add,one_mul] using e h (a:=0) (f:=fun _ => 1) (fun c => const (c*1)) 1

namespace Interpolate
variable [Fintype I]

def prob (y : I → ℝ) (z : Cube I) := ∏ i,(1+y i*sgn (z i))/2

def value (p : Cube I → ℝ) (y : I → ℝ) := ∑ z, prob y z*p z

theorem nonneg {y : I → ℝ} (h : ∀ i,|y i|≤1) (z : Cube I) : 0≤prob y z := by
  apply prod_nonneg; intro i _; have a := abs_le.mp (h i)
  cases z i <;> simp only [sgn,Bool.false_eq_true,ite_false,ite_true] <;> linarith

theorem total (y : I → ℝ) : ∑ z, prob y z=1 := by
  unfold prob; rw [← Fintype.prod_sum (κ:=fun _ => Bool) (fun i w => (1+y i*sgn w)/2)]
  apply prod_eq_one; intro i _; simp [sgn]; ring

theorem bounded {y : I → ℝ} (h : ∀ i,|y i|≤1) {p : Cube I → ℝ} (b : ∀ z,|p z|≤1) : |value p y|≤1 := by
  apply (abs_sum_le_sum_abs ..).trans; rw [← total y]; apply sum_le_sum
  intro z _; rw [abs_mul,abs_of_nonneg (nonneg h z)]; exact mul_le_of_le_one_right (nonneg h z) (b z)

def χ (s : Finset I) (z : Cube I) := ∏ i ∈ s,bit i z

theorem char_value (s : Finset I) (y : I → ℝ) : value (χ s) y=∏ i ∈ s,y i := by
  let f := fun i w => (1+y i*sgn w)/2 * (if i ∈ s then sgn w else 1)
  have q (z : Cube I) : prob y z*χ s z = ∏ i,f i (z i) := by
    simp only [f,prod_mul_distrib,prod_ite_mem,univ_inter,χ,bit,prob]
  rw [value]; simp only [q]; rw [← Fintype.prod_sum (κ:=fun _ => Bool) f]
  conv_rhs => rw [← univ_inter s,← prod_ite_mem]
  apply prod_congr rfl; intro i _; by_cases p : i ∈ s <;> simp [f,sgn,p] <;> ring

omit [Fintype I] in
theorem append (s : Finset I) (i : I) :
    ∃ t : Finset I,t.card ≤ s.card+1 ∧ ∀ z,χ s z*bit i z=χ t z := by
  by_cases b : i ∈ s
  · refine ⟨s.erase i,le_trans card_erase_le (by omega),fun z => ?_⟩
    unfold χ; rw [← prod_erase_mul s _ b,mul_assoc,← sq,bit,sgn_sq,mul_one]
  · exact ⟨insert i s,by simp [b],fun z => by rw [χ,χ,prod_insert b,mul_comm]⟩

theorem polynomial {p : Cube I → ℝ} (h : Deg (ordinary I).coord d p) (x : J → Ω → ℝ) :
    ∃ F : Field Ω I,Form x d 0 F ∧ ∀ z y,F z (fun i => (y i:ℂ))=(value p y:ℂ) := by
  let P := fun (d : ℕ) (p : Cube I → ℝ) => ∀ s : Finset I,∃ F : Field Ω I,Form x (d+s.card) 0 F ∧
    ∀ z (y : I → ℝ),F z (fun i => (y i:ℂ))=(value (fun u => p u*χ s u) y:ℂ)
  suffices e : P d p by
    obtain ⟨F,f,g⟩ := e ∅; exact ⟨F,by simpa using f,by simpa [χ] using g⟩
  apply h.by_var P
  · intro a s
    have t : Form x s.card 0 (fun _ w => (a:ℂ)*∏ i ∈ s,w i) := by
      induction s using Finset.induction_on with
      | empty => simp only [card_empty,prod_empty,mul_one]; exact .scalar (.const a)
      | @insert i s g ih =>
        rw [card_insert_of_notMem g]; convert ih.slot i using 1
        funext z w; rw [prod_insert g]; ring
    refine ⟨_,t.mono (by simp) le_rfl,fun z y => ?_⟩
    have e : value (fun u => a*χ s u) y=a*value (χ s) y := by
      unfold value; rw [mul_sum]; apply sum_congr rfl; intro; intros; ring
    rw [e,char_value]; push_cast; rfl
  · intro c f g a b s
    obtain ⟨F,l,q⟩ := a s; obtain ⟨G,r,t⟩ := b s
    refine ⟨_,l.add r,fun z y => ?_⟩
    simp only [q,t,value,add_mul,mul_add,sum_add_distrib,Complex.ofReal_add]
  · intro c f a i s
    obtain ⟨t,k,q⟩ := append s i
    obtain ⟨F,l,g⟩ := a t
    refine ⟨F,l.mono (by omega) le_rfl,fun z y => ?_⟩
    rw [g]; congr 2; funext u; rw [← q]; change f u*(χ s u*bit i u)=f u*bit i u*χ s u; ring
  · intro c e f a b s; obtain ⟨F,t,q⟩ := a s; exact ⟨F,t.mono (by omega) le_rfl,q⟩
end Interpolate

open Interpolate Round
variable [Fintype I] {J' : I → Type} [∀ i,Fintype (J' i)]

omit [∀ i,Fintype (J' i)] in
theorem combine_legal (f : Promise (Cube I)) (g : ∀ i,Promise (Cube (J' i)))
    (p : Cube I → ℝ) (l : ∀ z w,f z=some w → 1/3 ≤ sgn w*p z)
    (u : Blocks J') (y : I → ℝ) (h : ∀ i,|y i|≤1) (a : ∀ i w,g i (u i)=some w → y i=sgn w)
    (w : Bool) (e : wildcard f g u=some w) : 1/3 ≤ sgn w*value p y := by
  unfold wildcard at e; split at e
  · rename_i q; have v := Option.some.inj e; subst w
    unfold value; rw [mul_sum]
    calc
      _ = ∑ z,prob y z*(1/3) := by rw [← sum_mul,total,one_mul]
      _ ≤ _ := by
        apply sum_le_sum; intro z _; rw [mul_left_comm]
        by_cases b : agrees g u z
        · exact mul_le_mul_of_nonneg_left (l z _ (q.choose_spec z b)) (nonneg h z)
        unfold agrees at b; push Not at b; obtain ⟨i,k,r,t⟩ := b
        have p0 : prob y z=0 := by
          apply prod_eq_zero (mem_univ i); rw [a i k r]; cases k <;> cases d : z i <;>
            simp [d] at t <;> norm_num [sgn]
        rw [p0,zero_mul,zero_mul]
  · contradiction

theorem amplify_quarter {x : ℝ} (t : 1/4≤x) (b : x≤1) : 1/3 ≤ cubic x := by
  unfold cubic
  nlinarith [mul_nonneg (show 0≤x-1/4 by linarith) (show 0≤3-x^2-x/4-1/16 by nlinarith)]

theorem deg_upper (B : ℕ) (hB : ∀ j t,|t|≤1 → |approx (B+j) t-H t|≤Smooth.err j)
    (f : Promise (Cube I)) (g : ∀ i,Promise (Cube (J' i))) (h : ∀ i,bdeg (g i)≤m) :
    degree (blocks J') (wildcard f g) ≤ 27*1458*4^B*bdeg f*m := by
  obtain ⟨p,e,b,l⟩ := optimal (ordinary I) f
  obtain ⟨F,t,q⟩ := polynomial e (blocks J').coord
  choose P d using fun i => optimal (ordinary _) (g i)
  let r := fun i (u : Blocks J') => P i (u i)
  have D (i : I) : Deg (blocks J').coord m (r i) := by
    have a := (d i).1.subst (y:=(blocks J').coord) (fun u => u i) (a:=1)
      (fun j => Deg.var (x:=(blocks J').coord) (Sigma.mk i j))
    rw [mul_one] at a; exact a.mono (h i)
  let y := fun i u => H (r i u)
  let A := fun j i u => approx (B+j) (r i u)
  have unit (z : Blocks J') (a : I → ℝ) (g : ∀ i,|a i|≤1) : ‖F z (fun i => a i)‖≤1 := by
    rw [q,Complex.norm_real,Real.norm_eq_abs]; exact bounded g b
  have AD (j : ℕ) (i : I) : Deg (blocks J').coord (1458*4^B*m*4^j) (A j i) := by
    apply (approx_deg (D i) (B+j)).mono; rw [pow_add]; exact le_of_eq (by ring)
  obtain ⟨Q,L,U⟩ := Smooth.smooth t unit A AD y (fun _ _ => range_H _) (fun j i z => hB j _ ((d i).2.1 _))
  have v (u : Blocks J') : |value p (fun i => y i u)-Q u|≤1/32 := by
    have a := U u; rw [q,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at a; exact a
  let Z := fun u => Q u/(33/32)
  have z0 (u : Blocks J') : |Z u|≤1 := by
    have a := abs_le.mp (v u)
    have c := abs_le.mp (bounded (y:=fun i => y i u) (fun _ => range_H _) b)
    unfold Z; rw [abs_le]; constructor <;> linarith
  apply minimum (p:=fun u => cubic (Z u))
  refine ⟨(iter_deg (L.div (33/32)) 1).mono (by rw [pow_one]; exact le_of_eq (by unfold bdeg; ring)),
    fun u => preserves (z0 u) 1,?_⟩
  intro u w r'
  have o : ∀ i k,g i (u i)=some k → y i u=sgn k := by
    intro i k g; have a := (d i).2.2 _ _ g
    change _ ≤ sgn k*r i u at a; unfold y; cases k <;> simp only [sgn,Bool.false_eq_true,ite_true,ite_false,one_mul,neg_one_mul] at a ⊢
    · rw [← neg_eq_iff_eq_neg,← Hodd]; apply outside; linarith
    · exact outside a
  have G := combine_legal f g p l u (fun i => y i u) (fun _ => range_H _) o w r'
  have a := abs_le.mp (v u); have c := abs_le.mp (z0 u)
  cases w <;> simp only [sgn,Bool.false_eq_true,ite_true,ite_false,one_mul,neg_one_mul] at G ⊢
  · rw [← show cubic (-Z u) = -cubic (Z u) from odd 1 _]; apply amplify_quarter _ (by linarith); unfold Z; linarith
  · apply amplify_quarter _ c.2; unfold Z; linarith

theorem upper : ∃ C : ℕ,0<C ∧ ∀ (I : Type) [Fintype I] (J : I → Type) [∀ i,Fintype (J i)]
    (f : Promise (Cube I)) (g : ∀ i,Promise (Cube (J i))),
    degree (blocks J) (composition f g) ≤ C*bdeg f*(univ.sup fun i => bdeg (g i)) ∧
    degree (blocks J) (wildcard f g) ≤ C*bdeg f*(univ.sup fun i => bdeg (g i)) := by
  obtain ⟨B,h⟩ := Round.sequence
  refine ⟨27*1458*4^B,by positivity,fun I _ J _ f g => ?_⟩
  have b := deg_upper B h f g (fun i => le_sup (f:=fun i => bdeg (g i)) (mem_univ i))
  exact ⟨(degree_mono (blocks J) (composition_le_wildcard f g)).trans b,b⟩

#print axioms upper
end
end PartialComposition
