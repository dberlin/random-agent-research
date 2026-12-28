module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Tactic

@[expose] public section

noncomputable section

open Finset Function

namespace MarySensitivity

/-- Signed copies indexed by two cyclic rows of length `qᵢ = mᵢ - 1`. -/
abbrev Copies {ι : Type} (q : ι → ℕ) := ∀ i, Bool × ZMod (q i)

def mark (b : Bool) : ℝ := if b then 1 else -1

def frequency {n : ℕ} (b : Bool) (k : ZMod n) : ZMod n := if b then k else -k

lemma fourier_pair {n : ℕ} [NeZero n] (b : Bool) (k : ZMod n) (p : ZMod n → ℂ) :
    ZMod.dft (fun r => ZMod.dft p (frequency (!b) r)) (frequency b k) = n * p k := by
  cases b
  · simp only [frequency, Bool.not_false, ite_true, Bool.false_eq_true, ite_false,
      ZMod.dft_dft, neg_neg, smul_eq_mul]
  · simp only [frequency, Bool.not_true, ite_true, Bool.false_eq_true, ite_false,
      ZMod.dft_comp_neg, ZMod.dft_dft, neg_neg, smul_eq_mul]

variable {ι : Type} {q : ι → ℕ}

def grade (S : Finset ι) (v : Copies q) : ℝ := ∏ i ∈ S, mark (v i).1

lemma grade_sign (S : Finset ι) (v : Copies q) : grade S v = 1 ∨ grade S v = -1 := by
  apply sq_eq_one_iff.mp
  rw [grade, ← prod_pow]
  apply prod_eq_one
  intro i _
  unfold mark
  split <;> norm_num

variable [LinearOrder ι]

def move (v : Copies q) (i : ι) (r : ZMod (q i)) : Copies q :=
  update v i (!(v i).1, r)

lemma move_self (v : Copies q) (i : ι) (r : ZMod (q i)) :
    move v i r i = (!(v i).1, r) := update_self ..

lemma move_other (v : Copies q) {i j : ι} (h : j ≠ i) (r : ZMod (q i)) :
    move v i r j = v j := update_of_ne h _ _

lemma move_comm (v : Copies q) {i j : ι} (h : i ≠ j) (r : ZMod (q i)) (s : ZMod (q j)) :
    move (move v i r) j s = move (move v j s) i r := by
  simp only [move, update_of_ne h, update_of_ne h.symm]
  exact update_comm h _ _ _

lemma grade_same (S : Finset ι) (v : Copies q) {i : ι} (hi : i ∉ S) (r : ZMod (q i)) :
    grade S (move v i r) = grade S v := by
  apply prod_congr rfl
  intro j hj
  rw [move_other v (show j ≠ i from fun he => hi (he ▸ hj))]

lemma grade_flip (S : Finset ι) (v : Copies q) {i : ι} (hi : i ∈ S) (r : ZMod (q i)) :
    grade S (move v i r) = -grade S v := by
  have hs : ∀ w : Copies q, grade S w = mark (w i).1 * grade (S.erase i) w :=
    fun w => (mul_prod_erase _ (fun j => mark (w j).1) hi).symm
  rw [hs, hs v, grade_same _ _ (notMem_erase _ _), move_self]
  cases h : (v i).1 <;> simp [mark]

variable [Fintype ι] [∀ i, NeZero (q i)]

def factor (c : ι → ℝ) (i : ι) (v : Copies q) : ℂ :=
  (c i : ℂ) * (grade (univ.filter (· < i)) v : ℂ)

def phase (v : Copies q) (i : ι) (r : ZMod (q i)) : ℂ :=
  ZMod.stdAddChar (-(r * frequency (v i).1 (v i).2))

omit [Fintype ι] [LinearOrder ι] in
lemma phase_norm (v : Copies q) (i : ι) (r : ZMod (q i)) : ‖phase v i r‖ = 1 :=
  Circle.norm_coe _

omit [∀ i, NeZero (q i)] in
lemma factor_norm (c : ι → ℝ) (i : ι) (v : Copies q) : ‖factor c i v‖ = |c i| := by
  unfold factor
  rcases grade_sign (univ.filter (· < i)) v with h | h <;> simp [h]

/-- The signed transform in one direction, including its weight. -/
def step (c : ι → ℝ) (i : ι) : (Copies q → ℂ) →ₗ[ℂ] (Copies q → ℂ) where
  toFun u v := factor c i v * ZMod.dft (fun r => u (move v i r)) (frequency (v i).1 (v i).2)
  map_add' u w := by
    funext v
    simp only [Pi.add_apply, ZMod.dft_apply, smul_add, sum_add_distrib, mul_add]
  map_smul' a u := by
    funext v
    simp only [Pi.smul_apply, RingHom.id_apply, ZMod.dft_apply, smul_eq_mul, mul_sum]
    apply sum_congr rfl
    intros
    ring

lemma step_apply (c : ι → ℝ) (i : ι) (u : Copies q → ℂ) (v : Copies q) :
    step c i u v = ∑ r, factor c i v * (phase v i r * u (move v i r)) := by
  rw [← mul_sum]
  rfl

lemma step_sq (c : ι → ℝ) (i : ι) (u : Copies q → ℂ) (v : Copies q) :
    step c i (step c i u) v = ((c i : ℂ) ^ 2 * q i) * u v := by
  let p (r : ZMod (q i)) := u (update v i ((v i).1, r))
  have hf (r : ZMod (q i)) : factor c i (move v i r) = factor c i v := by
    unfold factor
    rw [grade_same _ _ (by simp)]
  have hi (r : ZMod (q i)) : step c i u (move v i r) =
      factor c i v * ZMod.dft p (frequency (!(v i).1) r) := by
    change factor c i (move v i r) * ZMod.dft (fun s => u (move (move v i r) i s))
      (frequency (move v i r i).1 (move v i r i).2) = _
    rw [hf, move_self]
    simp only [move, update_self, Bool.not_not, update_idem, p]
  change factor c i v * ZMod.dft (fun r => step c i u (move v i r))
    (frequency (v i).1 (v i).2) = _
  simp_rw [hi]
  simp only [ZMod.dft_const_mul, fourier_pair]
  have hp : p (v i).2 = u v := by simp [p]
  rw [hp]
  unfold factor
  rcases grade_sign (univ.filter (· < i)) v with h | h <;> rw [h] <;> push_cast <;> ring

lemma step_anti (c : ι → ℝ) {i j : ι} (h : i < j) (u : Copies q → ℂ) (v : Copies q) :
    step c i (step c j u) v = -step c j (step c i u) v := by
  have hf (r : ZMod (q i)) : factor c j (move v i r) = -factor c j v := by
    unfold factor
    rw [grade_flip _ _ (by simp [h]), Complex.ofReal_neg, mul_neg]
  have hg (s : ZMod (q j)) : factor c i (move v j s) = factor c i v := by
    unfold factor
    rw [grade_same _ _ (by simp [h.not_gt])]
  simp only [step_apply, mul_sum, ← sum_neg_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro r _
  rw [hf, hg, move_comm v h.ne]
  simp only [phase, move_other v h.ne, move_other v h.ne']
  ring

/-- Jordan–Wigner sum over exactly the support directions. -/
def dirac (c : ι → ℝ) (S : Finset ι) : (Copies q → ℂ) →ₗ[ℂ] (Copies q → ℂ) :=
  ∑ i ∈ S, step c i

lemma dirac_apply (c : ι → ℝ) (S : Finset ι) (u : Copies q → ℂ) (v : Copies q) :
    dirac c S u v = ∑ i ∈ S, step c i u v := by
  simp only [dirac, LinearMap.sum_apply, Finset.sum_apply]

lemma dirac_odd (c : ι → ℝ) (S : Finset ι) (u : Copies q → ℂ) (v : Copies q)
    (h : ∀ w, grade S w = -grade S v → u w = 0) : dirac c S u v = 0 := by
  rw [dirac_apply]
  apply sum_eq_zero
  intro i hi
  rw [step_apply]
  exact sum_eq_zero fun r _ => by rw [h _ (grade_flip S v hi r), mul_zero, mul_zero]

lemma dirac_sq (c : ι → ℝ) (S : Finset ι) (u : Copies q → ℂ) (v : Copies q) :
    dirac c S (dirac c S u) v = ((∑ i ∈ S, c i ^ 2 * q i : ℝ) : ℂ) * u v := by
  let a (i j : ι) := step c i (step c j u) v
  have hm : dirac c S (dirac c S u) v = ∑ i ∈ S, ∑ j ∈ S, a i j := by
    rw [dirac_apply]
    simp only [dirac, LinearMap.sum_apply, map_sum, Finset.sum_apply, a]
  have hx (i j : ι) (h : j ≠ i) : a i j + a j i = 0 := by
    rcases lt_or_gt_of_ne h with hj | hj
    · exact add_eq_zero_iff_neg_eq.mpr (step_anti c hj u v).symm
    · exact add_eq_zero_iff_eq_neg.mpr (step_anti c hj u v)
  apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
  rw [hm, two_mul, two_mul]
  conv_lhs => rhs; rw [sum_comm]
  push_cast
  rw [sum_mul, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [← sum_add_distrib, sum_eq_single_of_mem i hi (fun j _ hj => hx i j hj)]
  simp only [a, step_sq]

end MarySensitivity
