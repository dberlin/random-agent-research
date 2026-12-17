import RegularTree
import Mathlib.Analysis.Real.Sqrt

/-! A product-channel proof of the score merge bound. At a noisy word y,
Cauchy pairs the two child codes with a reverse channel for reconstructing
the original word given the parent label. At fixed x the same sum factors
coordinate by coordinate. No independence assumption on the word is made. -/
noncomputable section
namespace GrowingBudget.Law
open Finset Real
open scoped Classical
variable {m r w : ℕ} {L : Lists m r w} (μ : Law L)
  {x z : Input m} {I J : Finset (Fin r)}

lemma in_cell (hx : x ∈ μ.X) (I : Finset (Fin r)) : x ∈ μ.cell x I :=
  mem_filter.mpr ⟨hx, fun _ _ => rfl⟩

lemma cell_pos (hx : x ∈ μ.X) (I : Finset (Fin r)) : 0 < ((μ.cell x I).card:ℝ) :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨x, μ.in_cell hx I⟩)

lemma cell_same (hz : z ∈ μ.cell x I) : μ.cell x I = μ.cell z I := by
  ext y
  simp only [cell,mem_filter] at hz ⊢
  exact and_congr_right fun _ => ⟨fun h i hi => (hz.2 i hi).symm.trans (h i hi),
    fun h i hi => (hz.2 i hi).trans (h i hi)⟩

lemma cell_rev (hx : x ∈ μ.X) (hz : z ∈ μ.X) : z ∈ μ.cell x I ↔ x ∈ μ.cell z I := by
  simp only [cell,mem_filter,hx,hz,true_and]
  exact ⟨fun h i hi => (h i hi).symm, fun h i hi => (h i hi).symm⟩

/-- Uniform conditional probability given the observed label. -/
def freq (I : Finset (Fin r)) (x : Input m) (j : Fin m) (b : Bool) : ℝ :=
  (((μ.cell x I).filter fun y => y j = b).card:ℝ) / (μ.cell x I).card

lemma freq_nn (I : Finset (Fin r)) (x : Input m) (j : Fin m) (b : Bool) :
    0 ≤ μ.freq I x j b := by unfold freq; positivity

lemma freq_pos (hx : x ∈ μ.X) (I : Finset (Fin r)) (j : Fin m) :
    0 < μ.freq I x j (x j) := by
  apply div_pos _ (μ.cell_pos hx I)
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨x,mem_filter.mpr ⟨μ.in_cell hx I,rfl⟩⟩)

lemma freq_sum (hx : x ∈ μ.X) (I : Finset (Fin r)) (j : Fin m) :
    μ.freq I x j false + μ.freq I x j true = 1 := by
  have e := card_filter_add_card_filter_not (s := μ.cell x I) (fun y => y j = false)
  simp only [Bool.not_eq_false] at e
  unfold freq
  rw [← add_div, ← Nat.cast_add,e,div_self (μ.cell_pos hx I).ne']

lemma freq_le (hx : x ∈ μ.X) (I : Finset (Fin r)) (j : Fin m) (b : Bool) :
    μ.freq I x j b ≤ 1 := by
  rw [← μ.freq_sum hx I j]
  cases b
  · exact le_add_of_nonneg_right (μ.freq_nn ..)
  · exact le_add_of_nonneg_left (μ.freq_nn ..)

lemma freq_fixed (hx : x ∈ μ.X) (I : Finset (Fin r)) {j : Fin m} (hj : j ∉ μ.live) :
    μ.freq I x j (x j) = 1 := by
  unfold freq
  rw [filter_true_of_mem (by intro y hy; exact μ.fixed y (mem_filter.mp hy).1 x hx j hj),
    div_self (μ.cell_pos hx I).ne']

lemma minority_freq (I : Finset (Fin r)) (x : Input m) (j : Fin m) :
    μ.minority (x,j) I = min (μ.freq I x j true) (μ.freq I x j false) := by
  unfold minority freq
  simp only [Nat.cast_min]
  exact (show Monotone (fun a : ℝ => a / ((μ.cell x I).card:ℝ)) from
    fun _ _ h => div_le_div_of_nonneg_right h (by positivity)).map_min

/-- Sum a function by uniformly redistributing each atom inside its cell. -/
lemma redistribute (I : Finset (Fin r)) (f : Input m → ℝ) :
    (∑ x ∈ μ.X, f x) = ∑ z ∈ μ.X, (∑ x ∈ μ.cell z I, f x) / (μ.cell z I).card := by
  conv_rhs =>
    arg 2; ext z
    rw [show μ.cell z I = μ.X.filter (fun x => x ∈ μ.cell z I) by ext; simp [cell]]
  have eq (z : Input m) : μ.X.filter (fun x => x ∈ μ.cell z I) = μ.cell z I := by
    ext; simp [cell]
  simp only [div_eq_mul_inv,sum_mul,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  simp only [eq, ite_mul, zero_mul]
  have e (z) (hz : z ∈ μ.X) :
      (if x ∈ μ.cell z I then f x * ((μ.cell z I).card:ℝ)⁻¹ else 0) =
      if z ∈ μ.cell x I then f x * ((μ.cell x I).card:ℝ)⁻¹ else 0 := by
    simp only [μ.cell_rev hz hx]
    split
    · rename_i h; rw [μ.cell_same h]
    · rfl
  rw [sum_congr rfl e, ← sum_filter, eq, sum_const, nsmul_eq_mul]
  have := μ.cell_pos hx I
  field_simp

namespace Noise

/-- Unnormalized product noise; only the live coordinates can flip. -/
def step (δ : ℝ) (j : Fin m) (a b : Bool) : ℝ :=
  if a = b then 1 else if j ∈ μ.live then δ else 0

lemma step_nn {δ : ℝ} (hd : 0 ≤ δ) (j : Fin m) (a b : Bool) : 0 ≤ step μ δ j a b := by
  unfold step; split_ifs <;> positivity

lemma step_mass (δ : ℝ) (y : Input m) :
    ∑ x : Input m, ∏ j, step μ δ j (x j) (y j) = (1+δ)^μ.live.card := by
  rw [← Fintype.prod_sum (fun j (a : Bool) => step μ δ j a (y j))]
  have eq (j : Fin m) : (∑ a, step μ δ j a (y j)) = if j ∈ μ.live then 1+δ else 1 := by
    cases h : y j <;> by_cases hj : j ∈ μ.live <;> simp [step,hj,add_comm]
  simp_rw [eq]
  rw [← prod_filter, show univ.filter (fun j => j ∈ μ.live) = μ.live by ext; simp, prod_const]

/-- At an unusual received symbol, send the original bit. Otherwise the
reverse channel copies the received symbol. This is a probability kernel. -/
def back (P : Finset (Fin r)) (δ : ℝ) (z : Input m) (j : Fin m) (b a : Bool) : ℝ :=
  if μ.freq P z j b ≤ δ then 1/2 else if a = b then 1 else 0

lemma back_nn (P : Finset (Fin r)) (δ : ℝ) (z : Input m) (j : Fin m) (b a : Bool) :
    0 ≤ back μ P δ z j b a := by unfold back; split_ifs <;> norm_num

def reverse (P : Finset (Fin r)) (δ : ℝ) (z y x : Input m) :=
  ∏ j, back μ P δ z j (y j) (x j)

lemma reverse_nn (P : Finset (Fin r)) (δ : ℝ) (z y x : Input m) :
    0 ≤ reverse μ P δ z y x := prod_nonneg fun _ _ => back_nn ..

lemma reverse_sum (P : Finset (Fin r)) (δ : ℝ) (z y : Input m) :
    ∑ x, reverse μ P δ z y x = 1 := by
  unfold reverse
  rw [← Fintype.prod_sum (fun j (a : Bool) => back μ P δ z j (y j) a)]
  apply prod_eq_one
  intro j _
  unfold back
  by_cases e : μ.freq P z j (y j) ≤ δ
  · norm_num [e, Fintype.sum_bool]
  · simp [e]

lemma reverse_sub (I J : Finset (Fin r)) (δ : ℝ) (a b y : Input m) :
    ∑ x ∈ μ.cell a I ∩ μ.cell b J, reverse μ (I ∪ J) δ x y x ≤ 1 := by
  by_cases he : (μ.cell a I ∩ μ.cell b J).Nonempty
  · obtain ⟨z,hz⟩ := he
    have eq (x) (hx : x ∈ μ.cell a I ∩ μ.cell b J) :
        reverse μ (I ∪ J) δ x y x = reverse μ (I ∪ J) δ z y x := by
      have he : x ∈ μ.cell z (I ∪ J) := by
        simp only [cell,mem_inter,mem_filter] at hz hx ⊢
        refine ⟨hx.1.1, fun i hi => ?_⟩
        rcases mem_union.mp hi with h|h
        · exact (hz.1.2 i h).symm.trans (hx.1.2 i h)
        · exact (hz.2.2 i h).symm.trans (hx.2.2 i h)
      simp only [reverse,back,freq,μ.cell_same he]
      rfl
    rw [sum_congr rfl eq]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => reverse_nn ..)).trans_eq
      (reverse_sum μ _ _ _ _)
  · simp [not_nonempty_iff_eq_empty.mp he]

/-- Child product law at an arbitrary received word. -/
def q (I : Finset (Fin r)) (x y : Input m) := ∏ j, μ.freq I x j (y j)

def ref (I : Finset (Fin r)) (x y : Input m) := (μ.cell x I).card * q μ I x y

lemma q_nn (I : Finset (Fin r)) (x y : Input m) : 0 ≤ q μ I x y :=
  prod_nonneg fun _ _ => μ.freq_nn ..

lemma q_mass (I : Finset (Fin r)) (hx : x ∈ μ.X) : ∑ y, q μ I x y = 1 := by
  unfold q
  rw [← Fintype.prod_sum (fun j (b : Bool) => μ.freq I x j b)]
  exact prod_eq_one fun j _ => by rw [Fintype.sum_bool,add_comm,μ.freq_sum hx]

lemma ref_self (I : Finset (Fin r)) (hx : x ∈ μ.X) :
    ref μ I x x = μ.reference (univ \ I) x := by
  unfold ref q reference
  rw [show univ \ (univ \ I) = I by ext; simp]
  congr 1
  exact (prod_subset (subset_univ μ.live) (fun j _ hj => μ.freq_fixed hx I hj)).symm

lemma ref_split (I : Finset (Fin r)) (hx : x ∈ μ.X) (y : Input m) :
    ref μ I x y = ∑ z ∈ μ.X, if x ∈ μ.cell z I then q μ I z y else 0 := by
  have eq (z) (hz : z ∈ μ.X) :
      (if x ∈ μ.cell z I then q μ I z y else 0) =
      if z ∈ μ.cell x I then q μ I x y else 0 := by
    simp only [μ.cell_rev hz hx]
    split
    · rename_i h; simp only [q,freq,μ.cell_same h]
    · rfl
  rw [sum_congr rfl eq, ← sum_filter,
    show μ.X.filter (fun z => z ∈ μ.cell x I) = μ.cell x I by ext; simp [cell],
    sum_const,nsmul_eq_mul]
  rfl

lemma collision (I J : Finset (Fin r)) (δ : ℝ) (y : Input m) :
    ∑ x ∈ μ.X, ref μ I x y * ref μ J x y * reverse μ (I ∪ J) δ x y x ≤
      (∑ a ∈ μ.X, q μ I a y) * (∑ b ∈ μ.X, q μ J b y) := by
  have expand (x) (hx : x ∈ μ.X) : ref μ I x y * ref μ J x y * reverse μ (I ∪ J) δ x y x =
      ∑ a ∈ μ.X, ∑ b ∈ μ.X, if x ∈ μ.cell a I ∩ μ.cell b J then
        q μ I a y * q μ J b y * reverse μ (I ∪ J) δ x y x else 0 := by
    rw [ref_split μ I hx,ref_split μ J hx]
    rw [sum_mul, sum_mul]
    apply sum_congr rfl; intro a _
    rw [mul_sum, sum_mul]
    apply sum_congr rfl; intro b _
    by_cases ha : x ∈ μ.cell a I <;> by_cases hb : x ∈ μ.cell b J <;> simp [ha,hb]
  rw [sum_congr rfl expand, sum_comm, sum_mul]
  apply sum_le_sum
  intro a _
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro b _
  rw [← sum_filter, show μ.X.filter (fun x => x ∈ μ.cell a I ∩ μ.cell b J) =
    μ.cell a I ∩ μ.cell b J by ext; simp [cell]; tauto, ← mul_sum]
  exact mul_le_of_le_one_right (mul_nonneg (q_nn ..) (q_nn ..)) (reverse_sub μ I J δ a b y)

def weight (I J : Finset (Fin r)) (δ : ℝ) (x : Input m) (j : Fin m) (b : Bool) :=
  √(μ.freq I x j b * μ.freq J x j b * back μ (I ∪ J) δ x j b (x j) * step μ δ j (x j) b)

def code (I J : Finset (Fin r)) (δ : ℝ) (x : Input m) :=
  √(((μ.cell x I).card:ℝ) * (μ.cell x J).card) * ∏ j, ∑ b, weight μ I J δ x j b

lemma code_mass (I J : Finset (Fin r)) {δ : ℝ} (hd : 0 ≤ δ) :
    ∑ x ∈ μ.X, code μ I J δ x ≤ (μ.X.card:ℝ) * exp (μ.live.card * δ) := by
  let f := fun (x y : Input m) => √(((μ.cell x I).card:ℝ) * (μ.cell x J).card) *
    ∏ j, weight μ I J δ x j (y j)
  let R := fun K y => ∑ a ∈ μ.X, q μ K a y
  have Rnn (K y) : 0 ≤ R K y := sum_nonneg fun _ _ => q_nn ..
  have hsum (K) : ∑ y, R K y = (μ.X.card:ℝ) := by
    unfold R; rw [sum_comm,sum_congr rfl (fun x hx => q_mass μ K hx)]; simp
  have point (y : Input m) : (∑ x ∈ μ.X, f x y) ≤ (1+δ)^μ.live.card * ((R I y + R J y)/2) := by
    have sqr (x : Input m) : (f x y)^2 =
        (ref μ I x y * ref μ J x y * reverse μ (I ∪ J) δ x y x) * ∏ j, step μ δ j (x j) (y j) := by
      have unit (j : Fin m) : weight μ I J δ x j (y j)^2 =
          μ.freq I x j (y j) * μ.freq J x j (y j) * back μ (I ∪ J) δ x j (y j) (x j) *
            step μ δ j (x j) (y j) := sq_sqrt (mul_nonneg (mul_nonneg (mul_nonneg
                (μ.freq_nn ..) (μ.freq_nn ..)) (back_nn ..)) (step_nn μ hd ..))
      unfold f ref q reverse
      rw [mul_pow,sq_sqrt (by positivity),← prod_pow]
      simp only [unit,prod_mul_distrib]
      ring
    have c := sum_sq_le_sum_mul_sum_of_sq_le_mul μ.X
      (f := fun x => ref μ I x y * ref μ J x y * reverse μ (I ∪ J) δ x y x)
      (g := fun x => ∏ j, step μ δ j (x j) (y j)) (r := fun x => f x y)
      (fun x _ => mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (q_nn ..))
        (mul_nonneg (by positivity) (q_nn ..))) (reverse_nn ..))
      (fun x _ => prod_nonneg fun _ _ => step_nn μ hd ..) (fun x _ => (sqr x).le)
    have hθ : (∑ x ∈ μ.X, ∏ j, step μ δ j (x j) (y j)) ≤ (1+δ)^μ.live.card :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => prod_nonneg
        fun _ _ => step_nn μ hd ..)).trans_eq (step_mass μ δ y)
    have h₁ : R I y * R J y ≤ ((R I y + R J y)/2)^2 := by nlinarith [sq_nonneg (R I y - R J y)]
    have h₂ := one_le_pow₀ (show 1 ≤ 1+δ by linarith) (n := μ.live.card)
    have h₃ : 0 ≤ R I y + R J y := add_nonneg (Rnn ..) (Rnn ..)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_comm]
    exact c.trans (mul_le_mul ((collision μ I J δ y).trans h₁) (hθ.trans (by nlinarith))
      (sum_nonneg fun _ _ => prod_nonneg fun _ _ => step_nn μ hd ..) (sq_nonneg _))
  have e (x : Input m) : code μ I J δ x = ∑ y : Input m, f x y := by
    unfold code f
    rw [Fintype.prod_sum, mul_sum]
  rw [sum_congr rfl (fun x _ => e x), sum_comm]
  refine (sum_le_sum (fun y _ => point y)).trans ?_
  simp only [div_eq_mul_inv, ← sum_mul, ← mul_sum, sum_add_distrib, hsum]
  rw [← div_eq_mul_inv, mul_comm]
  rw [show ((μ.X.card:ℝ)+μ.X.card)/2 = μ.X.card by ring, exp_nat_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by rw [add_comm]; exact add_one_le_exp _) _) (by positivity)

#print axioms code_mass
end Noise
end GrowingBudget.Law
