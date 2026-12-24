module
public import Colored
@[expose] public section
namespace PartialComposition.Secret
open Finset Round
open scoped Classical
noncomputable section
variable {I K T R A L W Ω : Type} [Fintype I] [Fintype K] [Fintype T] [Fintype R] [Fintype A]
  [Fintype L] [Fintype Ω] [AddCommGroup A]
  {d D θ n : ℕ} {δ : ℝ}

def Margin (U : Bool → Prop) (a v : ℝ) := |v|≤1+a ∧ ∀ b,U b → 1/3-a ≤ sgn b*v

theorem average_margin {U : Bool → Prop} {a : ℝ} (w f : Ω → ℝ) (l : ∀ x,0≤w x)
    (m : ∑ x,w x=1) (e : ∀ x,w x≠0 → Margin U a (f x)) : Margin U a (∑ x,f x*w x) := by
  constructor
  · apply (abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ x,(1+a)*w x := by
        apply sum_le_sum; intro x _; by_cases t : w x=0
        · simp [t]
        rw [abs_mul,abs_of_nonneg (l x)]; exact mul_le_mul_of_nonneg_right (e x t).1 (l x)
      _ = _ := by rw [← mul_sum,m,mul_one]
  · intro b h; rw [mul_sum]
    calc
      _ = ∑ x,(1/3-a)*w x := by rw [← mul_sum,m,mul_one]
      _ ≤ _ := by
        apply sum_le_sum; intro x _; by_cases t : w x=0
        · simp [t]
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ((e x t).2 b h) (l x)

theorem perturb {U : Bool → Prop} {u v : ℝ} (e : Margin U 0 u) (b : |v-u|≤1/32) :
    Margin U (1/32) v := by
  have l := abs_le.mp b
  refine ⟨by rw [abs_le]; have := abs_le.mp e.1; constructor <;> linarith,?_⟩
  intro a t; have k := e.2 a t
  cases a <;> simp [sgn] at k ⊢ <;> linarith

theorem accumulation (l : 0<δ) (v : 128*n*δ≤1) : (1+2*δ)^n-1≤1/32 := by
  have t : (1+2*δ)^n≤Real.exp (n*(2*δ)) := by
    rw [Real.exp_nat_mul]; apply pow_le_pow_left₀ (by positivity); rw [add_comm]; exact Real.add_one_le_exp _
  have e := Real.add_one_le_exp (-(n*(2*δ))); rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)] at e
  nlinarith [mul_le_mul_of_nonneg_right v (Real.exp_pos (n*(2*δ))).le]

omit [AddCommGroup A] in
theorem weight_one (a : T → A) : weight (single a)=Fintype.card T := by
  classical
  unfold weight; rw [Fintype.sum_prod_type]; simp [single]

omit [AddCommGroup A] in
theorem common_one [Nonempty A] : ∑ x : Row T A,common x=1 := by
  unfold common; rw [sum_comm]; simp only [← mul_sum,spread_zero,sum_ite_eq',mem_univ,ite_true,mul_one]
  exact uniform

theorem product_margin {U : Bool → Prop} {a : ℝ} (μ : I → Ω → ℝ) (p : (I → Ω) → ℝ)
    (l : ∀ i x,0≤μ i x) (m : ∀ i,∑ x,μ i x=1)
    (e : ∀ x,(∀ i,μ i (x i)≠0) → Margin U a (p x)) : Margin U a (mean μ p) := by
  apply average_margin _ _ (fun z => prod_nonneg (fun i _ => l _ _))
  · rw [← Fintype.prod_sum μ]; exact prod_eq_one fun i _ => m _
  · exact fun z k => e z (fun i => prod_ne_zero_iff.mp k i (mem_univ _))

variable (F : Family I L W) [Nonempty T]

set_option maxHeartbeats 900000 in
omit [AddCommGroup A] [Nonempty T] in
/-- Amplify using any symbol decoder, paying for a full slot only after `r`
degrees have been spent there. The decoder need not be additive. -/
theorem Family.amplify_slots {S : Type} [DecidableEq S] {r : ℕ}
    (decode : (T → A) → S) (w : Option I → K → S) (inj : Function.Injective w)
    (q : F.Hard (Fintype.card R) d (1/3)) (l : 0<n) (hr : 0<r)
    (base u : S → Cube (T × A) → ℝ)
    (pos : ∀ s z,0≤base s z) (mass : ∀ s,∑ z,base s z=1)
    (good : ∀ s z,base s z≠0 → ∃ a,decode a=s ∧ z=single a)
    (low : ∀ s,Vanishes (u s) r) (norm : ∀ s,∑ z,|u s z|≤δ)
    (equal : ∀ s t f,Deg (ordinary _).coord (3*n) f →
      ∑ x,(base s x+u s x)*f x=∑ x,(base t x+u t x)*f x)
    (e : 0≤δ) (v : (1+δ)^Fintype.card (R × K)-1≤1/32)
    (budget : Fintype.card (R × K)*Fintype.card T+d*n/r*Fintype.card (T × A)≤θ) :
    (F.expand R decode w).Hard θ (d*n) (1/3) := by
  intro D p h a b; by_contra! m
  have eq : @univ (Row T A) (inferInstance : Fintype (Row T A)) =
      @univ (Cube (T × A)) (by letI : DecidableEq (T × A) := Classical.typeDecidableEq _; infer_instance) := by
    ext; simp
  simp only [eq] at mass norm equal
  let μ := fun s x => base s x+u s x
  obtain ⟨P,deg,j⟩ := shuffle_degree w μ (D:=3*n) equal p h (by omega)
  have B : Fintype.card (R × K)*Fintype.card T+D/r*Fintype.card (T × A)≤θ :=
    le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.div_le_div_right m.le)) _) budget
  have t (x : Cube I) (kx : weight x≤Fintype.card R) : Margin (F.Unique x) (1/32) (P x) := by
    obtain ⟨y,c⟩ := pack x kx
    rw [j x y c,shuffled]; simp only [mul_comm (uni (Equiv.Perm R))]
    apply average_margin _ _ (fun _ => by unfold uni; positivity) uniform; intro σ _
    let s := fun i : R × K => w (y (σ i.1)) i.2
    let W := fun i => base (s i)
    have v' := sparse_bound W (fun i => u (s i)) e hr
      (fun i => pos _) (fun i => mass _) (k:=Fintype.card T) (by
        intro i z k; obtain ⟨a,_,rfl⟩ := good (s i) z k; exact (weight_one a).le)
      (fun i => low _) (fun i => norm _) p h (fun z l => a z (l.trans B))
    apply perturb _ (v'.trans v)
    let _ : Fintype (Row T A) := by letI : DecidableEq (T × A) := Classical.typeDecidableEq _; infer_instance
    apply product_margin W _ (fun i => pos _) (fun i => mass _)
    intro z k
    choose α sum eq using fun i => good (s i) (z i) (k i)
    rw [show z=(fun i => single (α i)) from funext eq]
    have sz : weight (joint fun i => single (α i))≤θ := by
      unfold weight; rw [Fintype.sum_prod_type]
      change ∑ i,weight (single (α i))≤θ
      simp only [weight_one,sum_const,smul_eq_mul,card_univ]; omega
    refine ⟨by rw [add_zero]; exact a _ sz,?_⟩
    intro j l; rw [sub_zero]; exact b _ sz j (F.expand_unique decode inj (c.permute σ) l α sum)
  let Z := fun x => P x/(33/32)
  have y (x) (l : weight x≤Fintype.card R) : |Z x|≤1 := by
    have k := abs_le.mp (t x l).1; unfold Z; rw [abs_le]; constructor <;> linarith
  have a' : d≤3*(D/(3*n)) := by
    apply q _ (fun x => cubic (Z x)) ((iter_deg (deg.div (33/32)) 1).mono (by rw [pow_one]))
    · exact fun x e => preserves (y x e) 1
    intro x e b g
    have k := (t x e).2 b g; have j := abs_le.mp (y x e)
    cases b <;> simp only [sgn,Bool.false_eq_true,ite_true,ite_false,one_mul,neg_one_mul] at k ⊢
    · rw [← show cubic (-Z x) = -cubic (Z x) from odd 1 _]; apply amplify_quarter _ (by linarith); unfold Z; linarith
    · apply amplify_quarter _ j.2; unfold Z; linarith
  apply m.not_ge
  calc
    _ ≤ 3*(D/(3*n))*n := Nat.mul_le_mul_right _ a'
    _ = D/(3*n)*(3*n) := by ring
    _ ≤ _ := Nat.div_mul_le_self _ _

theorem Family.amplify (w : Option I → K → A) (inj : Function.Injective w)
    (q : F.Hard (Fintype.card R) d (1/3)) (l : 0<n) (e : 0<δ)
    (v : 128*Fintype.card (R × K)*δ≤1)
    (mix : (Fintype.card A:ℝ)^2*((Fintype.card A:ℝ)*bias (3*n))⁻¹^Fintype.card T ≤ δ^2)
    (budget : Fintype.card (R × K)*Fintype.card T+d*n*Fintype.card (T × A)≤θ) :
    (F.expand R (fun a : T → A => ∑ i,a i) w).Hard θ (d*n) (1/3) := by
  choose u norm corr using fun s : A => correction (T:=T) (show 0<3*n by omega) s e mix
  have eq : @univ (Row T A) (inferInstance : Fintype (Row T A)) =
      @univ (Cube (T × A)) (by letI : DecidableEq (T × A) := Classical.typeDecidableEq _; infer_instance) := by
    ext; simp
  refine F.amplify_slots (fun a : T → A => ∑ i,a i) w inj q l (r:=1) (by decide) base u base_pos mass good ?_ norm ?_
    (by positivity) (accumulation e v) (by simpa using budget)
  · intro s; apply vanishes_one
    have k := corr s _ (Deg.constant 1)
    simp only [mul_one,sum_add_distrib,mass,common_one] at k
    have zero : ∑ x,u s x=0 := by linarith
    rw [eq] at zero; exact zero
  · exact fun s t f g => (corr s f g).trans (corr t f g).symm

#check Family.amplify_slots
#print axioms Family.amplify_slots
#print axioms Family.amplify
end
end PartialComposition.Secret
