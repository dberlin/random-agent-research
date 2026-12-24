module
public import DigitCorrection
@[expose] public section
namespace PartialComposition.Secret
open Finset
open scoped Classical
noncomputable section
variable {I B Ω : Type} [Fintype I] [Fintype B] [Fintype Ω] {d : ℕ}

def weight (x : Cube I) : ℕ := ∑ i,if x i then 1 else 0

def joint (x : I → Cube B) : Cube (I × B) := fun t => x t.1 t.2

def mean (μ : I → Ω → ℝ) (p : (I → Ω) → ℝ) := ∑ x,p x*∏ i,μ i (x i)

omit [Fintype B] in
theorem factor (p : Cube (I × B) → ℝ) (d' : Deg (ordinary _).coord d p)
    (H : ((I → Cube B) → ℝ) → Prop)
    (a : ∀ u v,H u → H v → H (fun x => u x+v x))
    (b : ∀ c : ℝ,∀ (n : I → ℕ) (f : I → Cube B → ℝ), (∑ i,n i)≤d →
      (∀ i,Deg (ordinary B).coord (n i) (f i)) → H (fun x => c*∏ i,f i (x i))) :
    H (fun x => p (joint x)) := by
  let P := fun e (p : Cube (I × B) → ℝ) => ∀ (n : I → ℕ) (f : I → Cube B → ℝ),
    e+∑ i,n i ≤ d → (∀ i,Deg (ordinary B).coord (n i) (f i)) →
      H (fun x => p (joint x)*∏ i,f i (x i))
  have h : P d p := by
    apply d'.by_var P
    · intro c n f e t; exact b c n f (by omega) t
    · intro j u v l r n f e t; simp only [add_mul]; exact a _ _ (l n f e t) (r n f e t)
    · intro j u l i n f e t
      let m := fun y => n y+if y=i.1 then 1 else 0
      let g := fun y z => f y z*(if y=i.1 then bit i.2 z else 1)
      have k : ∑ y,m y=(∑ y,n y)+1 := by simp [m,sum_add_distrib]
      have v := l m g (by rw [k]; omega) (by
        intro y; by_cases q : y=i.1
        · simp only [m,g,ite_eq_left q]; exact (t _).mul (Deg.var _)
        · simpa [m,g,q] using t y)
      convert v using 1; ext1 x; simp only [g,prod_mul_distrib,prod_ite_eq',mem_univ,ite_true]
      change u (joint x)*bit i.2 (x i.1)*_=u (joint x)*(_*bit i.2 (x i.1)); ring
    · intro j k u l r n f e t; exact l n f (by omega) t
  simpa using h (fun _ => 0) (fun _ _ => 1) (by simp) (fun _ => Deg.const 1)

theorem disjoint_mean (μ : I → Ω → ℝ) (c : ℝ) (f : I → Ω → ℝ) :
    mean μ (fun x => c*∏ i,f i (x i))=c*∏ i,∑ z,μ i z*f i z := by
  unfold mean; rw [Fintype.prod_sum (κ:=fun _ => Ω),mul_sum]; apply sum_congr rfl; intro x _
  rw [prod_mul_distrib]; ring

theorem mean_add (μ : I → Ω → ℝ) (p q : (I → Ω) → ℝ) :
    mean μ (fun x => p x+q x)=mean μ p+mean μ q := by simp [mean,add_mul,sum_add_distrib]

def chooseRows (μ ν : I → Ω → ℝ) (S : Finset I) (i : I) := if i ∈ S then ν i else μ i

theorem expansion (μ ν : I → Ω → ℝ) (p : (I → Ω) → ℝ) :
    mean (fun i z => μ i z+ν i z) p-mean μ p=
      ∑ S ∈ univ.powerset.erase ∅,mean (chooseRows μ ν S) p := by
  have e (x : I → Ω) (S : Finset I) : ∏ i,chooseRows μ ν S i (x i)=
      (∏ i ∈ S,ν i (x i))*∏ i ∈ univ \ S,μ i (x i) := by
    simp only [chooseRows,ite_apply,prod_ite,filter_mem_eq_inter,univ_inter,filter_notMem_eq_sdiff]
  rw [sum_erase_eq_sub (by simp)]
  have t : chooseRows μ ν ∅=μ := by ext; simp [chooseRows]
  rw [t]; congr 1; unfold mean; rw [sum_comm (s:=univ.powerset)]
  apply sum_congr rfl; intro x _; rw [← mul_sum]; congr 1
  simp only [e]; rw [← prod_add (fun i => ν i (x i)) (fun i => μ i (x i))]; simp [add_comm]

/-- A signed correction must spend at least `r` degrees in its own slot. -/
def Vanishes (ν : Cube B → ℝ) (r : ℕ) :=
  ∀ n, n < r → ∀ f, Deg (ordinary B).coord n f → ∑ z, ν z * f z = 0

theorem vanishes_one (ν : Cube B → ℝ) (v : ∑ z,ν z=0) : Vanishes ν 1 := by
  intro n l f h
  have w : ∃ b,∀ z,f z=b := by
    apply h.by_var (fun j q => j<1 → ∃ b,∀ z,q z=b) _ _ _ _ l
    · exact fun a _ => ⟨a,by simp⟩
    · intro j a b u v e; obtain ⟨c,m⟩ := u e; obtain ⟨d,n⟩ := v e; exact ⟨c+d,by simp [m,n]⟩
    · intro j a u i e; omega
    · intro j k a u e l; exact u (by omega)
  obtain ⟨b,a⟩ := w
  simp only [a,← sum_mul,v,zero_mul]

theorem cancels {r : ℕ} (μ ν : I → Cube B → ℝ) (S : Finset I) (l : d<S.card*r)
    (v : ∀ i,Vanishes (ν i) r) (p : Cube (I × B) → ℝ) (h : Deg (ordinary _).coord d p) :
    mean (chooseRows μ ν S) (fun x => p (joint x))=0 := by
  apply factor p h (fun f => mean (chooseRows μ ν S) f=0)
  · intro u v a b; rw [mean_add,a,b,zero_add]
  intro c n f e t; rw [disjoint_mean]
  obtain ⟨i,hi,g⟩ : ∃ i ∈ S,n i<r := by
    by_contra! a
    have k : ∑ _i ∈ S,r≤∑ i ∈ S,n i := sum_le_sum a
    simp only [sum_const,smul_eq_mul] at k
    exact (not_le_of_gt l) (k.trans ((sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)).trans e))
  rw [prod_eq_zero (mem_univ i) (by simp only [chooseRows,ite_eq_left hi,v i _ g _ (t i)]),mul_zero]

theorem sparse_bound (μ ν : I → Cube B → ℝ) {δ : ℝ} {k r : ℕ} (l : 0≤δ) (hr : 0<r)
    (a : ∀ i x,0≤μ i x) (b : ∀ i,∑ x,μ i x=1) (c : ∀ i x,μ i x≠0 → weight x≤k)
    (v : ∀ i,Vanishes (ν i) r) (e : ∀ i,∑ z,|ν i z|≤δ)
    (p : Cube (I × B) → ℝ) (h : Deg (ordinary _).coord d p)
    (u : ∀ x,weight x ≤ Fintype.card I*k+d/r*Fintype.card B → |p x|≤1) :
    |mean (fun i z => μ i z+ν i z) (fun x => p (joint x))-mean μ (fun x => p (joint x))|≤
      (1+δ)^Fintype.card I-1 := by
  rw [expansion]; apply (abs_sum_le_sum_abs ..).trans
  have y : (1+δ)^Fintype.card I-1=∑ S ∈ (univ : Finset I).powerset.erase ∅,∏ _ ∈ S,δ := by
    rw [sum_erase_eq_sub (by simp),← prod_one_add]; simp
  rw [y]; apply sum_le_sum; intro S _
  by_cases t : d<S.card*r
  · rw [cancels μ ν S t v p h,abs_zero]; positivity
  have paid := (Nat.le_div_iff_mul_le hr).mpr (not_lt.mp t)
  let W := chooseRows μ ν S
  have g (x : I → Cube B) (q : ∏ i,W i (x i)≠0) : weight (joint x) ≤ Fintype.card I*k+d/r*Fintype.card B := by
    have r : weight (joint x)=∑ i,weight (x i) := by
      unfold weight; rw [Fintype.sum_prod_type]; apply sum_congr rfl; intro i _
      apply sum_congr rfl; intro j _; unfold joint; rfl
    rw [r]; calc
      _ ≤ ∑ i,(k+(if i ∈ S then Fintype.card B else 0)) := by
        apply sum_le_sum; intro i _; by_cases h : i ∈ S
        · rw [ite_eq_left h]; apply le_add_left
          simpa [weight] using sum_le_card_nsmul univ (fun j => if x i j then (1:ℕ) else 0) 1 (by intros; split <;> omega)
        · rw [ite_eq_right h,add_zero]; apply c i; simpa [W,chooseRows,h] using prod_ne_zero_iff.mp q i (mem_univ _)
      _ ≤ _ := by
        rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter]
        simp only [sum_const,smul_eq_mul,card_univ]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ paid) _
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ x : I → Cube B,∏ i,|W i (x i)| := by
      apply sum_le_sum; intro x _; rw [abs_mul,← abs_prod]
      by_cases q : ∏ i,W i (x i)=0
      · change _*|∏ i,W i (x i)|≤_; rw [q,abs_zero,mul_zero]
      · exact mul_le_of_le_one_left (abs_nonneg _) (u _ (g x q))
    _ ≤ _ := by
      rw [← Fintype.prod_sum (fun i z => |W i z|),← univ_inter S,← prod_ite_mem]
      apply prod_le_prod₀ (fun i _ => by positivity); intro i _
      by_cases h : i ∈ S
      · simpa only [W,chooseRows,ite_eq_left h] using e i
      · simp only [W,chooseRows,ite_eq_right h,abs_of_nonneg (a i _),b,le_refl]

#check sparse_bound
#print axioms cancels
#print axioms sparse_bound
end
end PartialComposition.Secret
