import WireRank
import WireRead

/-! Simultaneous restrictions. The hard fan-in is charged separately at each
live coordinate, by applying the rank estimate to its two children. -/
noncomputable section
namespace Wire
open Finset Real
open scoped Classical BigOperators
variable {I J : Type} [Fintype I] [Fintype J]

structure Gate (I : Type) where
  w : I → ℝ
  θ : ℝ

def sign (z : ℝ) : Bool := decide (0 ≤ z)
def Gate.eval (g : Gate I) (x : Cube I) := sign (lin g.w x - g.θ)
def Gate.inputs (g : Gate I) := univ.filter fun i => g.w i ≠ 0
def Gate.fixed (g : Gate I) (S : Finset I) (x : Cube I) := lin (part g.w Sᶜ) x - g.θ
def Gate.child (g : Gate I) (i : I) (a : Bool) : Gate I :=
  ⟨fun k => if k = i then 0 else g.w k, g.θ - g.w i * bit a⟩
def Gate.flex (g : Gate I) (t : ℝ) (S : Finset I) (x : Cube I) : Prop :=
  0 < mass (part g.w S) ∧ |g.fixed S x| ≤ t * √(mass (part g.w S))
def Gate.outlier (g : Gate I) (t : ℝ) (S : Finset I) (x : Cube I) : Prop :=
  t * √(mass (part g.w S)) < |lin (part g.w S) x|
def Gate.hard (g : Gate I) (t : ℝ) (S : Finset I) (x : Cube I) : Prop :=
  ∀ i ∈ g.inputs ∩ S, ∃ a, (g.child i a).flex t S x

def Gate.error (g : Gate I) (t : ℝ) (S : Finset I) (x : Cube I) : Prop :=
  g.outlier t S x ∨ ∃ i, (g.child i false).outlier t S x

lemma Gate.split (g : Gate I) (S : Finset I) (x : Cube I) :
    lin g.w x - g.θ = g.fixed S x + lin (part g.w S) x := by
  unfold fixed lin
  rw [sub_add_eq_add_sub, ← sum_add_distrib]
  congr 1; apply sum_congr rfl; intro i _; by_cases h : i ∈ S <;> simp [part,h]

lemma Gate.predict (g : Gate I) (t : ℝ) (S : Finset I) (x : Cube I)
    (h : ¬g.flex t S x) (h' : ¬g.outlier t S x) : g.eval x = sign (g.fixed S x) := by
  unfold eval sign; rw [g.split S x]; congr 1
  unfold flex at h; unfold outlier at h'
  by_cases hm : 0 < mass (part g.w S)
  · have h1 := lt_abs.mp (not_le.mp fun he => h ⟨hm, he⟩)
    have h2 := abs_le.mp (not_lt.mp h')
    grind
  · have h0 : mass (part g.w S) = 0 := le_antisymm (not_lt.mp hm) (mass_nn _)
    simp [h0] at h'; rw [h', add_zero]

lemma Gate.child_eval (g : Gate I) (i : I) (x : Cube I) : (g.child i (x i)).eval x = g.eval x := by
  have e : lin (g.child i (x i)).w x = lin g.w x - g.w i * bit (x i) := by
    unfold lin
    rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (fun j => g.w j * bit (x j)) (mem_univ i)]
    simp only [child, ↓reduceIte, zero_mul, zero_add, add_sub_cancel_left]
    apply sum_congr rfl; intro j hj; simp [(mem_erase.mp hj).1]
  rw [eval, e, eval]; simp [child]

lemma Gate.flex_cost (g : Gate I) (t : ℝ) (ht : 1 ≤ t) (φ : I → J) :
    (∑ j, 𝔼 x, ind (g.flex t (bin φ j) x)) ≤
      24*t * √(Fintype.card J:ℝ) + Fintype.card J * (2 * exp (-(t^2)/2)) := by
  have h (S : Finset I) (x : Cube I) : ind (g.flex t S x) ≤
      ind (near g.w g.θ (2*t) S x) + ind (g.outlier t S x) := by
    by_cases a : g.flex t S x
    · by_cases b : g.outlier t S x
      · simp only [ind, a, b, ↓reduceIte]; split <;> norm_num
      have n : near g.w g.θ (2*t) S x := by
        refine ⟨a.1, ?_⟩; rw [g.split S x]
        exact (abs_add_le _ _).trans (by unfold outlier at b; linarith [a.2])
      simp [ind, a,b,n]
    · simpa [ind, a] using add_nonneg (ind_nonneg (near g.w g.θ (2*t) S x)) (ind_nonneg (g.outlier t S x))
  have a := sum_le_sum (s := univ) (fun j _ => expect_le_expect (s := univ) (fun x _ => h (bin φ j) x))
  simp_rw [expect_add_distrib, sum_add_distrib] at a
  refine a.trans (add_le_add ?_ ?_)
  · simpa only [show 12*(2*t) = 24*t by ring] using rank_bound g.w g.θ (2*t) (by linarith) φ
  · rw [← card_univ, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun j _ => lin_tail _ _ (by linarith)

lemma Gate.error_cost (g : Gate I) (t : ℝ) (ht : 1 ≤ t) (S : Finset I) :
    (𝔼 x, ind (g.error t S x)) ≤ ((Fintype.card I:ℝ)+1) * (2 * exp (-(t^2)/2)) := by
  have h (x : Cube I) : ind (g.error t S x) ≤ ind (g.outlier t S x) +
      ∑ i, ind ((g.child i false).outlier t S x) := by
    have a := sum_nonneg (s := univ) (fun i _ => ind_nonneg ((g.child i false).outlier t S x))
    by_cases he : g.error t S x
    · rw [ind, ite_eq_left he]
      rcases he with hh | ⟨i,hi⟩
      · simp [ind, hh] at a ⊢
      · have u := single_le_sum (s := univ) (fun j _ => ind_nonneg ((g.child j false).outlier t S x)) (mem_univ i)
        exact le_add_of_nonneg_of_le (ind_nonneg _) (by simpa [ind, hi] using u)
    · exact (show ind (g.error t S x) = 0 by simp [ind,he]).le.trans (add_nonneg (ind_nonneg _) a)
  apply (expect_le_expect (s := univ) fun x _ => h x).trans
  rw [expect_add_distrib, expect_sum_comm, add_mul, one_mul, add_comm (_ * _), ← card_univ,
    ← nsmul_eq_mul, ← sum_const]
  exact add_le_add (lin_tail _ _ (by linarith)) (sum_le_sum fun _ _ => lin_tail _ _ (by linarith))

lemma Gate.hard_cost (g : Gate I) (t : ℝ) (ht : 1 ≤ t) (J : Type) [Fintype J] [Nonempty J] :
    (𝔼 φ : I → J, ∑ j, 𝔼 x, ((g.inputs ∩ bin φ j).card : ℝ) * ind (g.hard t (bin φ j) x)) ≤
      (g.inputs.card : ℝ) * (2 * (24*t * √(Fintype.card J:ℝ) + Fintype.card J * (2 * exp (-(t^2)/2))) / Fintype.card J) := by
  let F := fun i a (S : Finset I) => 𝔼 x, ind ((g.child i a).flex t S x)
  let P := fun i (S : Finset I) => if i ∈ S then F i true S + F i false S else 0
  have point (S : Finset I) : (𝔼 x, ((g.inputs ∩ S).card : ℝ) * ind (g.hard t S x)) ≤
      ∑ i ∈ g.inputs, P i S := by
    rw [← mul_expect, ← nsmul_eq_mul, ← sum_const, ← filter_mem_eq_inter, sum_filter]
    apply sum_le_sum; intro i hi; unfold P; split
    · rename_i h
      unfold F; rw [← expect_add_distrib]
      apply expect_le_expect; intro x _
      by_cases he : g.hard t S x
      · obtain ⟨a,ha⟩ := he i (mem_inter.mpr ⟨hi,h⟩)
        cases a <;> simp [ind, he, ha] <;> split <;> norm_num
      · rw [ind, ite_eq_right he]; exact add_nonneg (ind_nonneg _) (ind_nonneg _)
    · exact le_rfl
  have indep (i : I) (φ : I → J) (j a : J) (b : Bool) :
      F i b (bin (Function.update φ i a) j) = F i b (bin φ j) := by
    have e (c : Bool) : part (g.child i b).w (if c then bin (Function.update φ i a) j else (bin (Function.update φ i a) j)ᶜ) =
        part (g.child i b).w (if c then bin φ j else (bin φ j)ᶜ) := by
      funext k; by_cases h : k = i
      · subst k; simp [part, child]
      · cases c <;> simp [part, bin, Function.update_of_ne h]
    have e1 := e true; have e2 := e false
    simp only [Bool.false_eq_true, ↓reduceIte] at e1 e2
    simp only [F, flex, fixed, e1, e2]
  have per (i : I) (j : J) : (𝔼 φ : I → J, P i (bin φ j)) =
      𝔼 φ : I → J, (F i true (bin φ j) + F i false (bin φ j)) / (Fintype.card J : ℝ) := by
    rw [← avg_coord i (fun φ => P i (bin φ j))]
    apply expect_congr rfl; intro φ _
    rw [Fintype.expect_eq_sum_div_card]
    simp only [P, bin, mem_filter, mem_univ, true_and, Function.update_self]
    rw [sum_ite_eq', ite_eq_left (mem_univ j)]
    exact congrArg (fun v : ℝ => v / (Fintype.card J : ℝ))
      (congrArg₂ (· + ·) (indep i φ j j true) (indep i φ j j false))
  apply (expect_le_expect (s := univ) fun φ _ => sum_le_sum (s := univ) fun j _ => point (bin φ j)).trans
  simp_rw [sum_comm (s := (univ : Finset J)) (t := g.inputs), expect_sum_comm, per]
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum; intro i _
  rw [← expect_sum_comm]; apply expect_le univ_nonempty; intro φ _
  simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [two_mul]
  exact add_le_add ((g.child i true).flex_cost t ht φ) ((g.child i false).flex_cost t ht φ)

#print axioms Gate.hard_cost
end Wire
