import Walsh

/-! A width-three obstruction to flattening, even for a common allowed set.
The digits 0,...,7 are triples in binary order. We work on Walsh coefficients;
the local multiplication matrix is scaled by 8, immaterial for zero tests. -/
namespace AffineCoverRank.CommonMask
open Finset Function
open scoped Classical
noncomputable section

abbrev Digit := Fin 8
abbrev Word (k : ℕ) := Fin k → Digit

private def points : Fin 6 → List Digit :=
  ![[0,1,3,6], [0,1,5,6], [0,2,3,6], [0,4,6,7], [0,3,4,5], [0,3,5,7]]

def mask (r : Fin 6) (b : Bool) (t : Digit) : ℤ :=
  if decide (t ∈ points r) = b then 1 else 0

def character (a t : Digit) : ℤ :=
  if (a.val &&& t.val) ∈ [1, 2, 4, 7] then -1 else 1

private def entry (r : Fin 6) (b : Bool) (s a : Digit) : ℤ :=
  ∑ t, mask r b t * character a t * character s t

/-- Each local test is balanced; each complementary pair covers exactly once. -/
theorem balanced : (∀ r b, ∑ t, mask r b t = 4) ∧
    (∀ r t, mask r true t + mask r false t = 1) := by
  constructor
  · intro r b
    fin_cases r <;> cases b <;> decide
  · intro r t
    unfold mask
    cases decide (t ∈ points r) <;> decide

private def rows : Fin 6 → Digit → ℤ :=
  ![![4,0,0,0,2,-2,2,2], ![4,0,2,-2,0,0,2,2], ![4,2,-2,0,2,0,0,2],
    ![4,2,0,2,-2,0,2,0], ![4,0,2,2,0,0,-2,2], ![4,-2,0,2,0,2,0,2]]

set_option maxHeartbeats 1600000 in
private lemma dc (r : Fin 6) (b : Bool) (a : Digit) :
    entry r b 0 a = if b then rows r a else (if a = 0 then 8 else 0) - rows r a := by
  fin_cases r <;> cases b <;> fin_cases a <;> decide

/-- The local spectrum with its coefficient at 1 normalized to one. -/
def weight : Digit → ℝ := ![0,1,2,1,3,2,1,-2]

private def kills (g : Digit → ℝ) : Prop :=
  ∀ r b, ∑ a, (entry r b 0 a : ℝ) * g a = 0

private lemma local_line (g : Digit → ℝ) (h : kills g) (a : Digit) :
    g a = weight a * g 1 := by
  have h₀ := h 0 true
  have h₁ := h 1 true
  have h₂ := h 2 true
  have h₃ := h 3 true
  have h₄ := h 4 true
  have h₅ := h 5 true
  have hc := h 0 false
  norm_num [dc, rows, Fin.sum_univ_succ] at h₀ h₁ h₂ h₃ h₄ h₅ hc
  fin_cases a <;> norm_num [weight] <;> linarith only [h₀,h₁,h₂,h₃,h₄,h₅,hc]

private lemma weight_kills : kills weight := by
  intro r b
  fin_cases r <;> cases b <;> norm_num [dc, rows, weight, Fin.sum_univ_succ]

variable {k : ℕ}

def allowed (x : Word k) : Prop := ∀ i, x i ≠ 0

def tensor (x : Word k) : ℝ := ∏ i, weight (x i)

/-- Transform of the masked label, scaled by the block size. -/
def masked (f : Word k → ℝ) (i : Fin k) (r : Fin 6) (b : Bool) (x : Word k) : ℝ :=
  ∑ a, (entry r b (x i) a : ℝ) * f (update x i a)

def Compatible (f : Word k → ℝ) : Prop :=
  ∀ i r b x, ¬allowed x → masked f i r b x = 0

lemma product_update (weight : Digit → ℝ) (x : Word k) (i : Fin k) (a : Digit) :
    (∏ j, weight (update x i a j)) = weight a * ∏ j ∈ univ.erase i, weight (x j) := by
  rw [← mul_prod_erase _ _ (mem_univ i), update_self]
  congr 1
  exact prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]

private lemma factor (f : Word k → ℝ) (h : Compatible f) (x : Word k) (i : Fin k) :
    f x = weight (x i) * f (update x i 1) := by
  have hz : ¬allowed (update x i 0) := fun h' => h' i (update_self ..)
  have e : kills (fun a => f (update x i a)) := by
    intro r b
    simpa only [masked, update_self, update_idem] using h i r b (update x i 0) hz
  simpa using local_line _ e (x i)

lemma expand (weight : Digit → ℝ) (f : Word k → ℝ)
    (h : ∀ x i, f x = weight (x i) * f (update x i 1)) (x : Word k) (s : Finset (Fin k))
    (hx : ∀ i, i ∉ s → x i = 1) : f x = (∏ i ∈ s, weight (x i)) * f (fun _ => 1) := by
  induction s using Finset.induction_on generalizing x with
  | empty =>
    have e : x = fun _ => 1 := funext fun i => hx i (notMem_empty _)
    simp [e]
  | @insert i s hi ih =>
    have rest : ∀ j, j ∉ s → update x i 1 j = 1 := by
      intro j hj
      by_cases hji : j = i
      · simp [hji]
      · rw [update_of_ne hji, hx j (by simp [hji,hj])]
    have eq : ∏ j ∈ s, weight (update x i 1 j) = ∏ j ∈ s, weight (x j) := by
      exact prod_congr rfl fun j hj => by rw [update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
    rw [h x i, ih _ rest, eq, prod_insert hi, mul_assoc]

/-- The same allowed spectrum for all 12k masks forces exactly one line. -/
theorem rigidity (f : Word k → ℝ) : Compatible f ↔ ∃ c : ℝ, ∀ x, f x = tensor x * c := by
  constructor
  · intro h
    exact ⟨f (fun _ => 1), fun x => expand weight f (factor f h) x univ (by simp)⟩
  · rintro ⟨c, hc⟩ i r b x hx
    unfold masked
    simp_rw [hc, tensor, product_update, ← mul_assoc]
    rw [← sum_mul, ← sum_mul]
    by_cases hi : x i = 0
    · rw [hi, weight_kills r b, zero_mul, zero_mul]
    · unfold allowed at hx
      push Not at hx
      obtain ⟨j,hj⟩ := hx
      have hji : j ≠ i := by rintro rfl; contradiction
      have hp : ∏ t ∈ univ.erase i, weight (x t) = 0 :=
        prod_eq_zero (mem_erase.mpr ⟨hji, mem_univ _⟩) (by rw [hj]; rfl)
      rw [hp, mul_zero, zero_mul]

private lemma digit_bounds (a : Digit) : |weight a| ≤ 3 ∧
    (a ≠ 0 → 1 ≤ |weight a|) ∧ (weight a ≠ 0 ↔ a ≠ 0) := by
  fin_cases a <;> norm_num [weight]

theorem support (x : Word k) : tensor x ≠ 0 ↔ allowed x := by
  simp [tensor, prod_ne_zero_iff, fun a => (digit_bounds a).2.2, allowed]

theorem size (k : ℕ) : Fintype.card {x : Word k // allowed x} = 7 ^ k := by
  let e : {x : Word k // allowed x} ≃ (Fin k → {a : Digit // a ≠ 0}) :=
    { toFun := fun x i => ⟨x.val i, x.property i⟩
      invFun := fun x => ⟨fun i => (x i).val, fun i => (x i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin,
    show Fintype.card {a : Digit // a ≠ 0} = 7 by decide]

/-- Sharp peak, minimum on the allowed set, and squared mass, for every compatible vector. -/
theorem range_energy (f : Word k → ℝ) (h : Compatible f) :
    (∀ x, |f x| ≤ |f (fun _ => 4)|) ∧
    (∀ x, allowed x → |f (fun _ => 1)| ≤ |f x|) ∧
    |f (fun _ => 4)| = 3 ^ k * |f (fun _ => 1)| ∧
    ∑ x, f x ^ 2 = (8 / 3 : ℝ) ^ k * |f (fun _ => 4)| ^ 2 := by
  obtain ⟨c, hc⟩ := (rigidity f).mp h
  have lo : f (fun _ => 1) = c := by rw [hc]; simp [tensor, weight]
  have hi : f (fun _ => 4) = 3 ^ k * c := by rw [hc]; simp [tensor, weight]
  have peak : |f (fun _ => 4)| = 3 ^ k * |c| := by rw [hi, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 3^k)]
  refine ⟨?_, ?_, by rw [lo,peak], ?_⟩
  · intro x
    rw [peak, hc, abs_mul, tensor, abs_prod]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    calc
      _ ≤ ∏ _ : Fin k, (3 : ℝ) := prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => (digit_bounds (x i)).1)
      _ = _ := by simp
  · intro x hx
    rw [lo, hc x, abs_mul, tensor, abs_prod]
    exact le_mul_of_one_le_left (abs_nonneg _) (one_le_prod₀ fun i _ => (digit_bounds (x i)).2.1 (hx i))
  · have single : ∑ a, weight a ^ 2 = 24 := by norm_num [Fin.sum_univ_succ,weight]
    have mass := Fintype.prod_sum (ι := Fin k) (κ := fun _ => Digit) (fun _ a => weight a ^ 2)
    simp only [single, prod_const, card_univ, Fintype.card_fin] at mass
    rw [hi, sq_abs, mul_pow]
    simp_rw [hc, mul_pow, tensor, ← prod_pow]
    rw [← sum_mul, ← mass, ← pow_mul, mul_comm k 2, pow_mul, ← mul_assoc, ← mul_pow]
    norm_num

end
end AffineCoverRank.CommonMask
