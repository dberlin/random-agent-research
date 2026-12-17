module
public import Filling
@[expose] public section
namespace MissingWord.Xor
open Finset Polynomial Filling
open scoped Classical
noncomputable section
variable {a n : ℕ} {W s : ℝ}

abbrev Word (a : ℕ) := Fin a → Bool
abbrev Rows (n a : ℕ) := Table (Word a) n

def plus (x y : Rows n a) : Rows n a := fun i j => Bool.xor (x i j) (y i j)

def valid (x y : Rows n a) := univ.filter fun z => ∀ i, z ≠ plus x y i

def factor {X : Type} (M : X → X → ℝ) (W : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (A B : X → I → ℝ),
    (∀ x y,M x y = ∑ i,A x i*B y i) ∧ (∀ x,∑ i,(A x i)^2 ≤ W) ∧ (∀ y,∑ i,(B y i)^2 ≤ W)

structure Answers (n a : ℕ) (s W : ℝ) where
  val : Word a → Rows n a → Rows n a → ℝ
  nonneg : ∀ z x y, 0 ≤ val z x y
  total : ∀ x y, ∑ z,val z x y ≤ 1
  solves : ∀ x y,s ≤ ∑ z ∈ valid x y,val z x y
  cost : ∀ z, factor (val z) W

def bit (i x : Bool) : ℝ := if i && x then -1 else 1

def chi (i x : Word a) := ∏ j,bit (i j) (x j)

theorem orthogonal (x y : Word a) : ∑ i,chi i x*chi i y = if x=y then (Fintype.card (Word a):ℝ) else 0 := by
  have h (b c : Bool) : ∑ i,bit i b*bit i c = if b=c then 2 else 0 := by
    cases b <;> cases c <;> norm_num [bit,Fintype.sum_bool]
  simp only [chi,← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ => Bool) (fun j i => bit i (x j)*bit i (y j))]
  simp only [h,Fintype.prod_ite_zero,funext_iff,prod_const,card_univ]
  simp [Word]

def row (i : Word a) : Test (Word a) where
  val := chi i
  onRow := decide (i ≠ fun _ => false)
  off := by
    intro h x; simp at h; simp [h,chi,bit]
  mean := by
    intro h; simp at h
    have l := orthogonal i (fun _ => false)
    rw [ite_eq_right h] at l
    have he (x : Word a) : chi x i = chi i x := by
      unfold chi; exact prod_congr rfl fun j _ => by simp [bit,Bool.and_comm]
    simpa only [he,show ∀ x : Word a, chi x (fun _ => false) = 1 from fun x => by simp [chi,bit],mul_one] using l
  size := by
    intro x; unfold chi; rw [Finset.abs_prod]
    have l (j : Fin a) : |bit (i j) (x j)| = 1 := by unfold bit; split <;> norm_num
    simp [l]

def tests (i : Rows n a) : Tests (Word a) n := fun j => row (i j)

def character (i g : Rows n a) : ℝ := ∏ j,chi (i j) (g j)

theorem character_add (i x g : Rows n a) : character i x * character i g = character i (plus x g) := by
  rw [character,character,character,← prod_mul_distrib]
  apply prod_congr rfl; intro j _; rw [chi,chi,chi,← prod_mul_distrib]
  apply prod_congr rfl; intro k _; unfold plus
  cases i j k <;> cases x j k <;> cases g j k <;> norm_num [bit]

def unitWeight (n a : ℕ) := (Fintype.card (Rows n a):ℝ)⁻¹

theorem unit_mass : ∑ _x : Rows n a,unitWeight n a = 1 := by
  simp [unitWeight]

def walsh (i g : Rows n a) := unitWeight n a * character i g

theorem walsh_ortho : Ortho (walsh (n:=n) (a:=a)) (fun _ => unitWeight n a) := by
  intro x y
  have e : ∑ i, character i x*character i y = if x=y then (Fintype.card (Rows n a):ℝ) else 0 := by
    simp only [character,← prod_mul_distrib]
    rw [← Fintype.prod_sum (κ := fun _ => Word a) (fun j i => chi i (x j)*chi i (y j))]
    simp only [orthogonal,Fintype.prod_ite_zero,prod_const,card_univ,funext_iff]
    simp [Rows,Table]
  simp only [walsh,mul_mul_mul_comm (unitWeight n a) _ (unitWeight n a),← mul_sum,e]
  split <;> simp [unitWeight]

theorem point (x y g : Rows n a) : kernel walsh (fun i => character i g) x y =
    if plus x g = y then unitWeight n a else 0 := by
  rw [← walsh_ortho (plus x g) y]
  refine sum_congr rfl fun i _ => ?_
  unfold walsh; rw [← character_add]; ring

variable (P : Answers n a s W)

def score (z : Word a) (g : Rows n a) := ∑ x,unitWeight n a*P.val z x (plus x g)

theorem expansion (z : Word a) : ∃ f : Rows n a → ℝ, (∑ i,|f i|) ≤ W ∧
    ∀ g, score P z g = ∑ i,f i * character i g := by
  obtain ⟨I,inst,A,B,eq,p,q⟩ := P.cost z
  have e (A : Rows n a → I → ℝ) (p : ∀ x,∑ i,(A x i)^2 ≤ W) :
      ∑ i,∑ x,unitWeight n a * (A x i * A x i) ≤ W := by
    rw [sum_comm]
    simp only [← mul_sum,← sq]; rw [mul_sum]
    apply (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (p x) (show 0 ≤ unitWeight n a by unfold unitWeight; positivity)).trans
    rw [← sum_mul,unit_mass,one_mul]
  refine ⟨coeff walsh (fun i x => A x i) (fun i x => B x i),
    spectral_budget walsh _ walsh_ortho _ _ (e A p) (e B q),?_⟩
  intro g; rw [← diagonalize]
  simp only [score,eq,point,ite_mul,zero_mul,pair,sum_ite_eq,mem_univ,ite_true]

theorem valid_sum (g : Rows n a) (S : Finset (Word a))
    (h : ∀ z, (∀ i,z ≠ g i) → z ∈ S) : s ≤ ∑ z ∈ S,score P z g := by
  have p (x : Rows n a) : s ≤ ∑ z ∈ S,P.val z x (plus x g) := by
    apply (P.solves ..).trans
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => P.nonneg ..)
    intro z hz; apply h z
    have eq : plus x (plus x g) = g := by funext i j; simp [plus]
    have u := (mem_filter.mp hz).2; rwa [eq] at u
  unfold score; rw [sum_comm]; simp only [← mul_sum]; rw [mul_sum]
  apply le_trans _ (sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (p x)
    (show 0 ≤ unitWeight n a by unfold unitWeight; positivity)))
  rw [← sum_mul,unit_mass,one_mul]

theorem score_pos (z : Word a) (g : Rows n a) : 0 ≤ score P z g :=
  sum_nonneg fun _ _ => mul_nonneg (by unfold unitWeight; positivity) (P.nonneg ..)

theorem total (g : Rows n a) : ∑ z,score P z g ≤ 1 := by
  unfold score; rw [sum_comm]; simp only [← mul_sum]; rw [mul_sum]
  exact (sum_le_sum fun x _ => mul_le_of_le_one_right (show 0 ≤ unitWeight n a by unfold unitWeight; positivity)
    (P.total x (plus x g))).trans_eq unit_mass

def response (c : Word a → ℝ) (z : Word a) := draw n c (score P z)

theorem response_bounds {c : Word a → ℝ} (ok : Good c n) :
    (∀ z,0 ≤ response P c z) ∧ ∑ z,response P c z ≤ 1 ∧
    s ≤ ∑ z,if c z = 0 then response P c z else 0 := by
  have p (z : Word a) : 0 ≤ response P c z := (sandwich ok _ (u := 1) fun g _ =>
    ⟨score_pos P z g,(single_le_sum (f := fun x => score P x g) (fun _ _ => score_pos P _ _) (mem_univ z)).trans (total P g)⟩).1
  refine ⟨p,?_,?_⟩
  · unfold response; rw [← linear]
    exact (sandwich ok _ (l := 0) fun g _ => ⟨sum_nonneg fun _ _ => score_pos P _ _,total P g⟩).2
  · let f := fun z g => if c z = 0 then score P z g else 0
    have q (z : Word a) : (if c z = 0 then response P c z else 0) = draw n c (f z) := by
      by_cases h : c z = 0
      · simp [f,h,response]
      · have z₀ := scale n c 0 (score P z)
        simp only [zero_mul] at z₀; simp [f,h,z₀]
    simp only [q,← linear]
    refine (sandwich ok _ (u := 1) fun g hg => ?_).1
    unfold f; rw [← sum_filter]
    constructor
    · apply valid_sum; intro z hz; rw [mem_filter]; refine ⟨mem_univ _,?_⟩
      by_contra h; obtain ⟨i,e⟩ := hg z h; exact hz i e.symm
    · exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => score_pos P _ _).trans (total P g)

theorem distribution (z : Word a) : ∃ f : Rows n a → ℝ, (∑ i,|f i|) ≤ W ∧
    ∀ c,response P c z = ∑ i, f i * moment (tests i) c := by
  obtain ⟨f,b,h⟩ := expansion P z
  refine ⟨f,b,fun c => ?_⟩
  simp only [response,show score P z = _ from funext h,linear,scale]
  exact sum_congr rfl fun i _ => congrArg (f i * ·) (moment_draw (tests i) c)

#print axioms walsh_ortho
#print axioms expansion
#print axioms response_bounds
#print axioms distribution
end
end MissingWord.Xor
