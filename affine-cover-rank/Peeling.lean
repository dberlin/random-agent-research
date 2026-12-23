import Interp

/-!
# Greedy peeling by parity tests

A single sequence of positive-weight tests works at every stopping time. The next test
maximizes the squared mass removed from the current residual. For the sparsity estimate
we charge only the complements of earlier tests: the new test is paired with the original
label before applying the convolution bound.
-/

namespace AffineCoverRank.Peeling

open Finset

noncomputable section

variable {d w M : ℕ} {ι : Type*}

/-- Arbitrary Boolean predicates of `w` affine bits. Padding by constants is allowed. -/
def HasWidth (w : ℕ) (V : Cube d → ℝ) : Prop :=
  ∃ (a : Fin w → Cube d) (b : Cube w) (φ : Cube w → Bool),
    ∀ x, V x = if φ (fun j => dot (a j) x + b j) then 1 else 0

lemma HasWidth.boolean {V : Cube d → ℝ} (hv : HasWidth w V) (x : Cube d) :
    V x = 0 ∨ V x = 1 := by
  obtain ⟨a, b, φ, e⟩ := hv
  rw [e]; split <;> simp

/-- Pulling back a label on `w` bits costs at most `2^w` frequencies, even for dependent bits. -/
theorem sp_pullback (a : Fin w → Cube d) (g : Cube w → ℝ) :
    sp (fun x => g (fun j => dot (a j) x)) ≤ 2 ^ w := by
  let u : Cube w → Cube d := fun v k => ∑ j, v j * a j k
  have pull (v : Cube w) (x : Cube d) : chi v (fun j => dot (a j) x) = chi (u v) x := by
    unfold chi
    congr 1
    simp only [dot, u, mul_sum, sum_mul, mul_assoc]
    rw [sum_comm]
  let f : Cube w → Cube d → ℝ := fun v x => (2 ^ w : ℝ)⁻¹ * walsh g v * chi (u v) x
  have expand : (fun x => g (fun j => dot (a j) x)) = ∑ v, f v := by
    funext x
    rw [Finset.sum_apply]
    simp only [f, ← pull, mul_assoc, ← mul_sum, walsh_inversion]
    field_simp
  have single (v : Cube w) : sp (f v) ≤ 1 := by
    suffices wsupp (f v) ⊆ {u v} from (card_le_card this).trans (by simp)
    intro s hs
    rw [mem_singleton]
    by_contra h
    apply (mem_filter.mp hs).2
    simp only [walsh, f, mul_assoc, ← chi_add_left, ← mul_sum, sum_chi,
      add_eq_zero_iff_eq', Ne.symm h, ite_false, mul_zero]
  rw [expand]
  calc
    _ ≤ ∑ v, sp (f v) := sp_sum_le _ _
    _ ≤ ∑ _v : Cube w, 1 := sum_le_sum fun v _ => single v
    _ = 2 ^ w := by simp [ZMod.card]

theorem HasWidth.sp_compl {V : Cube d → ℝ} (hv : HasWidth w V) : sp (1 - V) ≤ 2 ^ w := by
  obtain ⟨a, b, φ, e⟩ := hv
  let g : Cube w → ℝ := fun y => 1 - if φ (y + b) then 1 else 0
  have eq : 1 - V = fun x => g (fun j => dot (a j) x) := by
    funext x
    rw [Pi.sub_apply, Pi.one_apply, e]
    rfl
  rw [eq]
  exact sp_pullback a g

/-- Unnormalized squared norm. -/
def energy (h : Cube d → ℝ) : ℝ := ∑ x, h x ^ 2

/-- A maximizer among the positive-weight tests removes at least the covered fraction
of the energy. No positivity of the energy is required. -/
theorem weighted_choice [Fintype ι] (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (mass : ∑ i, p i = 1) (V : ι → Cube d → ℝ) (hv : ∀ i x, V i x = 0 ∨ V i x = 1)
    {γ : ℝ} (cover : ∀ x, γ ≤ ∑ i, p i * V i x) (r : Cube d → ℝ) :
    ∃ i, 0 < p i ∧ (∀ j, 0 < p j → energy (r * V j) ≤ energy (r * V i)) ∧
      γ * energy r ≤ energy (r * V i) := by
  classical
  let I := univ.filter fun i => 0 < p i
  have ne : I.Nonempty := by
    obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero (mass ▸ one_ne_zero : ∑ i, p i ≠ 0)
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, (hp i).lt_of_ne hi.symm⟩⟩
  obtain ⟨i, hi, hmax⟩ := exists_max_image I (fun j => energy (r * V j)) ne
  have best (j : ι) (hj : 0 < p j) : energy (r * V j) ≤ energy (r * V i) :=
    hmax j (mem_filter.mpr ⟨mem_univ _, hj⟩)
  refine ⟨i, (mem_filter.mp hi).2, best, ?_⟩
  calc
    γ * energy r = ∑ x, γ * r x ^ 2 := mul_sum _ _ _
    _ ≤ ∑ x, (∑ j, p j * V j x) * r x ^ 2 :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (cover x) (sq_nonneg _)
    _ = ∑ j, p j * energy (r * V j) := by
      simp only [energy, sum_mul, mul_sum, Pi.mul_apply]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => sum_congr rfl fun x _ => ?_
      rcases hv j x with e | e <;> simp [e]
    _ ≤ ∑ j, p j * energy (r * V i) := by
      refine sum_le_sum fun j _ => ?_
      rcases (hp j).eq_or_lt with hj | hj
      · simp [← hj]
      exact mul_le_mul_of_nonneg_left (best j hj) hj.le
    _ = _ := by rw [← sum_mul, mass, one_mul]

/-- The part not yet removed after the first `t` choices. -/
def residual (h : Cube d → ℝ) (V : ι → Cube d → ℝ) (s : ℕ → ι) (t : ℕ) : Cube d → ℝ :=
  h * ∏ j ∈ range t, (1 - V (s j))

variable (h : Cube d → ℝ) (V : ι → Cube d → ℝ) (s : ℕ → ι)

lemma residual_succ (t : ℕ) :
    residual h V s (t + 1) = residual h V s t * (1 - V (s t)) := by
  rw [residual, prod_range_succ, ← mul_assoc, residual]

/-- The peeled pieces telescope exactly; no approximation is made on covered points. -/
theorem removed_sum (t : ℕ) :
    ∑ j ∈ range t, residual h V s j * V (s j) = h - residual h V s t := by
  induction t with
  | zero => simp [residual]
  | succ t ih => rw [sum_range_succ, ih, residual_succ]; ring

theorem residual_energy {γ : ℝ} (hγ : γ ≤ 1) (hv : ∀ i x, V i x = 0 ∨ V i x = 1)
    (step : ∀ j, γ * energy (residual h V s j) ≤ energy (residual h V s j * V (s j)))
    (t : ℕ) : energy (residual h V s t) ≤ (1 - γ) ^ t * energy h := by
  induction t with
  | zero => simp [residual]
  | succ t ih =>
    have split : energy (residual h V s (t + 1)) + energy (residual h V s t * V (s t)) =
        energy (residual h V s t) := by
      rw [residual_succ, energy, energy, energy, ← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      rcases hv (s t) x with e | e <;> simp [e]
    calc
      _ ≤ (1 - γ) * energy (residual h V s t) := by linarith [step t]
      _ ≤ (1 - γ) * ((1 - γ) ^ t * energy h) :=
        mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hγ)
      _ = _ := by rw [pow_succ']; ring

/-- Each earlier complement costs at most `2^w` by Walsh convolution. -/
theorem residual_sp (hc : ∀ j, sp (1 - V (s j)) ≤ 2 ^ w) (t : ℕ) :
    sp (residual h V s t) ≤ sp h * 2 ^ (w * t) := by
  induction t with
  | zero => simp [residual]
  | succ t ih =>
    rw [residual_succ, Nat.mul_succ, pow_add, ← mul_assoc]
    exact (sp_mul_le _ _).trans (Nat.mul_le_mul ih (hc t))

/-- Charge the current test against `M`, not against the full sparsity of `h`. -/
theorem removed_sp (hc : ∀ j, sp (1 - V (s j)) ≤ 2 ^ w)
    (hm : ∀ j, sp (h * V (s j)) ≤ M) (t : ℕ) :
    sp (∑ j ∈ range t, residual h V s j * V (s j)) ≤ M * ∑ j ∈ range t, 2 ^ (w * j) := by
  rw [mul_sum]
  refine (sp_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [show residual h V s j * V (s j) = residual (h * V (s j)) V s j by
    unfold residual; ring]
  exact (residual_sp _ V s hc j).trans (Nat.mul_le_mul_right _ (hm j))

/-- **Greedy peeling.** The same greedy sequence attains both bounds simultaneously for
all `t`, including `t = 0`. Sparsity is required only on positive-weight masks. -/
theorem greedy_peeling [Fintype ι] (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (mass : ∑ i, p i = 1)
    (hv : ∀ i, HasWidth w (V i)) {γ : ℝ} (cover : ∀ x, γ ≤ ∑ i, p i * V i x)
    (hm : ∀ i, 0 < p i → sp (h * V i) ≤ M) :
    ∃ s : ℕ → ι, ∀ t : ℕ, 0 < p (s t) ∧
      (∀ i, 0 < p i → energy (residual h V s t * V i) ≤ energy (residual h V s t * V (s t))) ∧
      γ * energy (residual h V s t) ≤ energy (residual h V s t * V (s t)) ∧
      energy (residual h V s t) ≤ (1 - γ) ^ t * energy h ∧
      sp (h - residual h V s t) ≤ M * ∑ j ∈ range t, 2 ^ (w * j) := by
  have hb := fun i => (hv i).boolean
  have hγ : γ ≤ 1 := by
    refine (cover 0).trans ?_
    calc
      _ ≤ ∑ i, p i := sum_le_sum fun i _ => by
        rcases hb i 0 with e | e <;> simp [e, hp i]
      _ = 1 := mass
  choose pick hpos hbest hstep using weighted_choice p hp mass V hb cover
  let r : ℕ → Cube d → ℝ := Nat.rec h (fun _ f => f * (1 - V (pick f)))
  let seq : ℕ → ι := fun t => pick (r t)
  have eq (t : ℕ) : residual h V seq t = r t := by
    induction t with
    | zero => simp [residual, r]
    | succ t ih => rw [residual_succ, ih]
  have pos (t : ℕ) : 0 < p (seq t) := hpos (r t)
  have step (t : ℕ) : γ * energy (residual h V seq t) ≤ energy (residual h V seq t * V (seq t)) := by
    rw [eq]; exact hstep (r t)
  refine ⟨seq, fun t => ⟨pos t, ?_, step t, residual_energy h V seq hγ hb step t, ?_⟩⟩
  · rw [eq]; exact hbest (r t)
  · rw [← removed_sum]
    exact removed_sp h V seq (fun j => (hv (seq j)).sp_compl) (fun j => hm _ (pos j)) t

end

end AffineCoverRank.Peeling
