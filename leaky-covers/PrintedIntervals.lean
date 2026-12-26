module

public import FacetErosion

@[expose] public section
noncomputable section
namespace LeakyCovers.PrintedIntervals
open Finset FacetErosion
open scoped Classical

/-! A printed column contains either one certified label or an ambiguity flag.
Only the labels in the supplied sheet are considered, even for infinite alphabets. -/

structure Sheet (I G : Type*) where
  terms : ℕ
  facets : ℕ
  label : Fin terms → G
  weight : Fin terms → ℝ
  test : Fin terms → Fin facets → Facet I
  support : Fin terms → Finset (Fin facets)

variable {I G Z Ω : Type*} [Fintype I] [DecidableEq I]
  {K q H h : ℕ} {δ : ℝ}

def Sheet.hits (A : Sheet I G) (t : Fin A.terms) := hit (A.test t) (A.support t)

/-- A missing sheet claims nothing about the column, and is charged one. -/
def Valid (K : ℕ) (f : (I → Bool) → G) : Option (Sheet I G) → Prop
  | none => True
  | some A => (∀ t, (A.support t).card ≤ K) ∧ Votes A.hits A.label A.weight f

def price (b : ℝ) : Option (Sheet I G) → ℝ
  | none => 1
  | some A => min 1 (2 * ((∑ t, A.weight t) * b))

abbrev Exterior (D : Finset I) := ↥(Dᶜ) → Bool

def project (D : Finset I) (x : I → Bool) : Exterior D := fun i => x i

def base (D : Finset I) (y : Exterior D) (i : I) :=
  if hi : i ∈ Dᶜ then y ⟨i,hi⟩ else false

/-- Restrict each facet separately by its signed minimum, then aggregate by label. -/
def tally (A : Sheet I G) (D : Finset I) (y : Exterior D) (g : G) : ℝ :=
  mass (fun t => hit (fun r => restrict (A.test t r) D) (A.support t))
    A.label A.weight (base D y) g

def passing (A : Sheet I G) (D : Finset I) (y : Exterior D) :=
  univ.filter fun t => 1/2 < tally A D y (A.label t)

def printCell (D : Finset I) (y : Exterior D) : Option (Sheet I G) → Option G
  | none => none
  | some A => if h : (passing A D y).Nonempty then
      some (A.label ((passing A D y).min' h)) else none

def flag : Option G → ℕ
  | none => 1
  | some _ => 0

/-- Singleton indicators for all label queries; the fallback is [0,1]. -/
def interval (g : G) : Option G → ℝ × ℝ
  | none => (0,1)
  | some d => (ind (d = g), ind (d = g))

theorem width (g : G) (p : Option G) :
    (interval g p).2 - (interval g p).1 = (flag p : ℝ) := by
  cases p <;> simp [interval,flag]

private theorem robust_tally (A : Sheet I G) (D : Finset I) (x : I → Bool) (g : G) :
    tally A D (project D x) g = mass (fun t => robust (A.hits t) D) A.label A.weight x g := by
  have eq (t : Fin A.terms) :
      hit (fun r => restrict (A.test t r) D) (A.support t) (base D (project D x)) ↔
        robust (A.hits t) D x := by
    rw [← robust_iff]
    have agree (i : I) (hi : i ∉ D) : base D (project D x) i = x i := by
      simp [base,project,hi]
    exact ⟨fun u y hy => u y fun i hi => (agree i hi).trans (hy i hi),
      fun u y hy => u y fun i hi => (agree i hi).symm.trans (hy i hi)⟩
  simp only [tally,mass,eq]

private theorem winner_correct {A : Sheet I G} {f : (I → Bool) → G}
    (v : Votes A.hits A.label A.weight f) (D : Finset I) (x : I → Bool) (g : G)
    (pass : 1/2 < tally A D (project D x) g) : g = f x := by
  by_contra ne
  rw [robust_tally] at pass
  apply (not_lt.mpr (v.wrong x g ne)) (pass.trans_le _)
  apply sum_le_sum; intro t _
  apply mul_le_mul_of_nonneg_left _ (v.nonneg t)
  have imp : robust (A.hits t) D x → A.hits t x := fun u => u x fun _ _ => rfl
  unfold ind; split_ifs <;> norm_num; grind

/-- All completions of every printed exterior are covered, not only the default. -/
theorem sound {f : (I → Bool) → G} {A : Option (Sheet I G)} (valid : Valid K f A)
    (D : Finset I) (x : I → Bool) (g : G) :
    let p := interval g (printCell D (project D x) A)
    p.1 ≤ ind (f x = g) ∧ ind (f x = g) ≤ p.2 := by
  cases A with
  | none => simp only [printCell,interval,ind]; split <;> norm_num
  | some A =>
    simp only [printCell]
    split_ifs with hp
    · have ht := min'_mem (passing A D (project D x)) hp
      have e := winner_correct valid.2 D x _ (mem_filter.mp ht).2
      simp [interval,e]
    · simp only [interval,ind]; split <;> norm_num

private theorem missed {A : Sheet I G} {f : (I → Bool) → G}
    (v : Votes A.hits A.label A.weight f) (D : Finset I) (x : I → Bool)
    (miss : ¬ (passing A D (project D x)).Nonempty) :
    tally A D (project D x) (f x) ≤ 1/2 := by
  have lab : ∃ t, A.label t = f x := by
    by_contra! bad
    have u := v.correct x
    norm_num [mass,ind,bad] at u
  obtain ⟨t,ht⟩ := lab
  exact le_of_not_gt fun h => miss ⟨t, mem_filter.mpr ⟨mem_univ _,ht.symm ▸ h⟩⟩

private theorem charge {A : Sheet I G} {f : (I → Bool) → G}
    (v : Votes A.hits A.label A.weight f) (D : Finset I) (x : I → Bool) :
    (flag (printCell D (project D x) (some A)) : ℝ) ≤
      2 * ∑ t, A.weight t * ind (A.hits t x ∧ ¬ robust (A.hits t) D x) := by
  simp only [printCell]
  split_ifs with hp
  · simp only [flag,Nat.cast_zero]
    apply mul_nonneg (by norm_num); apply sum_nonneg; intro t _
    apply mul_nonneg (v.nonneg t); unfold ind; split <;> norm_num
  have small := missed v D x hp
  rw [robust_tally] at small
  have drop : mass A.hits A.label A.weight x (f x) -
      mass (fun t => robust (A.hits t) D) A.label A.weight x (f x) ≤
      ∑ t, A.weight t * ind (A.hits t x ∧ ¬ robust (A.hits t) D x) := by
    rw [mass,mass,← sum_sub_distrib]
    apply sum_le_sum; intro t _
    rw [← mul_sub]; apply mul_le_mul_of_nonneg_left _ (v.nonneg t)
    unfold ind; split_ifs <;> norm_num; grind
  simp only [flag,Nat.cast_one]
  linarith only [drop,v.correct x,small]

private def splitBits (D : Finset I) : (I → Bool) ≃ Exterior D × (↥D → Bool) where
  toFun x := (project D x,fun i => x i)
  invFun p i := if hi : i ∈ D then p.2 ⟨i,hi⟩ else p.1 ⟨i,mem_compl.mpr hi⟩
  left_inv x := by funext i; by_cases hi : i ∈ D <;> simp [hi,project]
  right_inv := by
    rintro ⟨y,z⟩
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simp [project,mem_compl.mp i.property]
    · simp [i.property]

private theorem lift_avg (D : Finset I) (r : Exterior D → ℝ) :
    avg r = avg (fun x => r (project D x)) := by
  rw [avg,avg,← Equiv.sum_comp (splitBits D).symm,Fintype.card_congr (splitBits D),
    Fintype.card_prod,Fintype.sum_prod_type]
  have p (y : Exterior D) (z : ↥D → Bool) : project D ((splitBits D).symm (y,z)) = y :=
    congrArg Prod.fst ((splitBits D).apply_symm_apply (y,z))
  simp only [p,sum_const,card_univ,nsmul_eq_mul,← mul_sum,Nat.cast_mul]
  rw [mul_comm (Fintype.card (Exterior D) : ℝ),mul_div_mul_left _ _ (by positivity)]

private theorem mono {X : Type*} [Fintype X] {u v : X → ℝ} (h : ∀ x, u x ≤ v x) :
    avg u ≤ avg v := div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (by positivity)

private theorem constAvg {X : Type*} [Fintype X] [Nonempty X] (a : ℝ) :
    avg (fun _ : X => a) = a := by
  simp only [avg,sum_const,card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by positivity)

def columnWidth (A : Option (Sheet I G)) (D : Finset I) :=
  avg fun y => (flag (printCell D y A) : ℝ)

theorem fixed_bound {A : Sheet I G} {f : (I → Bool) → G}
    (v : Votes A.hits A.label A.weight f) (D : Finset I) :
    columnWidth (some A) D ≤ 2 * ∑ t, A.weight t * erosion (A.hits t) D := by
  rw [columnWidth,lift_avg]
  apply (mono (charge v D)).trans_eq
  simp only [erosion,prob_eq,avg,← mul_sum,div_eq_mul_inv]
  rw [sum_comm]
  simp only [mul_assoc,← mul_sum]
  rw [sum_mul]
  simp only [mul_assoc]

variable [Fintype Ω] [Nonempty Ω] {D : Ω → Finset I}

theorem column_bound (menu : Menu D q H h δ) (hd : 0 ≤ δ)
    (hp : 0 < H) (hm : H ≤ Fintype.card I) (hk : 1 ≤ K)
    {f : (I → Bool) → G} {A : Option (Sheet I G)} (valid : Valid K f A) :
    avg (fun i => columnWidth A (D i)) ≤ price (menuPrice (Fintype.card I) K q H h δ) A := by
  cases A with
  | none => simp only [price,columnWidth,printCell,flag,Nat.cast_one,constAvg,le_refl]
  | some A =>
    apply le_min
    · apply (mono fun i => ?_).trans_eq (constAvg 1)
      apply (mono fun y => ?_).trans_eq (constAvg 1)
      cases printCell (D i) y (some A) <;> simp [flag]
    apply (mono fun i => fixed_bound valid.2 (D i)).trans
    have er := weighted_erosion menu hd hp hm hk A.test A.support valid.1 valid.2.nonneg
    apply le_trans _ (mul_le_mul_of_nonneg_left er (by norm_num : (0:ℝ) ≤ 2))
    simp only [avg, Sheet.hits, ← mul_sum,mul_div_assoc,le_refl]

variable [Fintype Z]

def flags (A : Z → Option (Sheet I G)) (E : Finset I) : ℕ :=
  ∑ z, ∑ y : Exterior E, flag (printCell E y (A z))

def meanWidth (A : Z → Option (Sheet I G)) (E : Finset I) := avg fun z => columnWidth (A z) E

theorem normalized (A : Z → Option (Sheet I G)) (E : Finset I) (he : E.card = q) :
    meanWidth A E = (flags A E : ℝ) / ((Fintype.card Z : ℝ) * 2 ^ (Fintype.card I - q)) := by
  simp only [meanWidth,columnWidth,avg,flags,Nat.cast_sum,div_eq_mul_inv,← sum_mul]
  have sz : Fintype.card (Exterior E) = 2 ^ (Fintype.card I - q) := by simp [Exterior,he]
  rw [sz,Nat.cast_pow,Nat.cast_ofNat,mul_inv_rev, mul_assoc]

theorem minimizers (c : Ω → ℕ) : (univ.filter fun i => ∀ j, c i ≤ c j).Nonempty := by
  obtain ⟨i,hi,best⟩ := exists_min_image univ c univ_nonempty
  exact ⟨i,mem_filter.mpr ⟨hi,fun j => best j (mem_univ _)⟩⟩

variable [LinearOrder Ω]
/-- Minimize the observed integer count, not the analytical price. -/
def firstBest (c : Ω → ℕ) := (univ.filter fun i => ∀ j, c i ≤ c j).min' (minimizers c)

def chosen (A : Z → Option (Sheet I G)) (D : Ω → Finset I) := firstBest fun i => flags A (D i)

theorem optimal (A : Z → Option (Sheet I G)) (D : Ω → Finset I) :
    let i := chosen A D
    (∀ j, flags A (D i) ≤ flags A (D j)) ∧ (∀ j, flags A (D j) = flags A (D i) → i ≤ j) := by
  let c := fun i => flags A (D i)
  have best : ∀ j, c (firstBest c) ≤ c j := (mem_filter.mp (min'_mem _ (minimizers c))).2
  refine ⟨best, fun j tie => min'_le _ _ (mem_filter.mpr ⟨mem_univ _,fun k => ?_⟩)⟩
  exact tie.le.trans (best k)

/-- One cut for all columns; missing sheets are allowed. The right side
requires no computation by the selector. -/
theorem selected (menu : Menu D q H h δ) (hd : 0 ≤ δ)
    (hp : 0 < H) (hm : H ≤ Fintype.card I) (hk : 1 ≤ K)
    {f : Z → (I → Bool) → G} (A : Z → Option (Sheet I G)) (valid : ∀ z, Valid K (f z) (A z)) :
    meanWidth A (D (chosen A D)) ≤
      avg (fun z => price (menuPrice (Fintype.card I) K q H h δ) (A z)) := by
  have best (j : Ω) : meanWidth A (D (chosen A D)) ≤ meanWidth A (D j) := by
    rw [normalized A _ (menu.size _),normalized A _ (menu.size _)]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr ((optimal A D).1 j)) (by positivity)
  apply ((constAvg _).symm.trans_le (mono best)).trans
  have swap : avg (fun i => meanWidth A (D i)) = avg (fun z => avg fun i => columnWidth (A z) (D i)) := by
    simp only [meanWidth,avg,div_eq_mul_inv,← sum_mul]
    rw [sum_comm,mul_right_comm]
  rw [swap]
  exact mono fun z => column_bound menu hd hp hm hk (valid z)

/-- Averaging the two printed endpoints bounds the true label frequency.
No completion of erased bits enters this computation. -/
def aggregate (A : Z → Option (Sheet I G)) (E : Finset I) (g : G) : ℝ × ℝ :=
  (avg fun z => avg fun y => (interval g (printCell E y (A z))).1,
   avg fun z => avg fun y => (interval g (printCell E y (A z))).2)

omit [Nonempty Ω] [LinearOrder Ω] in
theorem aggregate_sound {f : Z → (I → Bool) → G} (A : Z → Option (Sheet I G))
    (valid : ∀ z, Valid K (f z) (A z)) (E : Finset I) (g : G) :
    let p := aggregate A E g
    let r := avg fun z => avg fun x => ind (f z x = g)
    p.1 ≤ r ∧ r ≤ p.2 ∧ p.2 - p.1 = meanWidth A E := by
  simp only [aggregate]
  refine ⟨mono fun z => ?_,mono fun z => ?_,?_⟩
  · rw [lift_avg]; exact mono fun x => (sound (valid z) E x g).1
  · rw [lift_avg]; exact mono fun x => (sound (valid z) E x g).2
  · simp only [meanWidth,columnWidth,avg,← sub_div,← sum_sub_distrib,width]

#check aggregate_sound
#print axioms aggregate_sound
#check sound
#print axioms sound
#check width
#print axioms width
#check fixed_bound
#print axioms fixed_bound
#check column_bound
#print axioms column_bound
#check normalized
#print axioms normalized
#check optimal
#print axioms optimal
#check selected
#print axioms selected
end LeakyCovers.PrintedIntervals
