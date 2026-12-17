import RepairCoordinates

/-! Finite counting for the derivative argument. Only the final separation
step needs linear structure on the codomain. Counts are unnormalized. -/
namespace Repair
open Finset Module
noncomputable section
open scoped Classical

variable {V U : Type}

def Heavy [Fintype V] (F : V → U) (b : ℕ) (u : U) : Prop :=
  vol V ≤ (2:ℝ)^b * mass (fun x => F x = u)

theorem heavy_card [Fintype V] [Nonempty V] [Fintype U] (F : V → U) (b : ℕ) :
    (univ.filter (Heavy F b)).card ≤ 2^b := by
  let T := univ.filter (Heavy F b)
  have bound : ∑ u ∈ T, mass (fun x => F x = u) ≤ vol V := by
    unfold mass
    rw [sum_comm]
    calc
      _ ≤ ∑ _x : V, (1:ℝ) := by
        refine sum_le_sum fun x _ => ?_
        unfold wt
        rw [sum_ite_eq]
        split <;> norm_num
      _ = vol V := by simp [vol]
  have h : (T.card : ℝ) * vol V ≤ (2:ℝ)^b * vol V := by
    calc
      _ = ∑ _ ∈ T, vol V := by simp
      _ ≤ ∑ u ∈ T, (2:ℝ)^b * mass (fun x => F x = u) := by
        exact sum_le_sum fun u hu => (mem_filter.mp hu).2
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left bound (by positivity)
  have h' := le_of_mul_le_mul_right h (show 0 < vol V by unfold vol; positivity)
  exact_mod_cast h'

private theorem shift_sum [AddCommGroup V] [Fintype V] (S : V → Prop) :
    ∑ h, mass (fun x => S x ∧ S (x+h)) = mass S * mass S := by
  unfold mass
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : S x
  · simp only [hx, true_and, show wt True = 1 by simp [wt], one_mul]
    exact Equiv.sum_comp (Equiv.addLeft x) (fun y => wt (S y))
  · simp [wt,hx]

private theorem light_sum [AddCommGroup V] [Fintype V] (F : V → U) (b : ℕ) :
    (2:ℝ)^b * ∑ h, mass (fun x => F (x+h) = F x ∧ ¬ Heavy F b (F x)) ≤
      vol V * vol V := by
  unfold mass
  rw [sum_comm, mul_sum]
  calc
    _ ≤ ∑ _x : V, vol V := by
      refine sum_le_sum fun x _ => ?_
      by_cases hx : Heavy F b (F x)
      · simp [hx,wt,vol]
      · have he := Equiv.sum_comp (Equiv.addLeft x) (fun y => wt (F y = F x))
        simp only [hx,not_false_eq_true,and_true]
        change (2:ℝ)^b * (∑ h, wt (F (x+h) = F x)) ≤ _
        rw [show ∑ h, wt (F (x+h) = F x) = mass (fun y => F y = F x) from he]
        exact le_of_not_ge hx
    _ = vol V * vol V := by simp [vol]

/-- One shift has both a large intersection with the target and few
collisions at inputs whose output has small global fiber. -/
theorem good_shift [AddCommGroup V] [Fintype V] (F : V → U) (S : V → Prop) (a b : ℕ)
    (hS : vol V ≤ (2:ℝ)^a * mass S) :
    ∃ h, vol V ≤ (2:ℝ)^(2*a+1) * mass (fun x => S x ∧ S (x+h)) ∧
      (2:ℝ)^b * mass (fun x => F (x+h) = F x ∧ ¬ Heavy F b (F x)) ≤
        (2:ℝ)^(2*a+2) * vol V := by
  let I := fun h => mass (fun x => S x ∧ S (x+h))
  let E := fun h => mass (fun x => F (x+h) = F x ∧ ¬ Heavy F b (F x))
  have hp : 0 < vol V := by unfold vol; positivity
  have h₁ : vol V * vol V ≤ (2:ℝ)^(2*a) * ∑ h, I h := by
    rw [show ∑ h, I h = mass S * mass S from shift_sum S, mul_comm 2 a, pow_mul,
      sq, mul_mul_mul_comm]
    exact mul_self_le_mul_self hp.le hS
  have h₂ : (2:ℝ)^b * ∑ h, E h ≤ vol V * vol V := light_sum F b
  have hsum : ∑ h, (2 * vol V + (2:ℝ)^b * E h) ≤ ∑ h, (2:ℝ)^(2*a+2) * I h := by
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, ← mul_sum, pow_add]
    change vol V * _ + _ ≤ _
    linarith [mul_self_nonneg (vol V)]
  obtain ⟨h,_,hh⟩ := exists_le_of_sum_le univ_nonempty hsum
  have hi : I h ≤ vol V := by
    calc
      I h ≤ ∑ _x : V, (1:ℝ) := by
        refine sum_le_sum fun _ _ => ?_
        unfold wt; split <;> norm_num
      _ = _ := by simp [vol]
  have he : 0 ≤ E h := by
    refine sum_nonneg fun _ _ => ?_
    unfold wt; split <;> norm_num
  refine ⟨h, ?_, ?_⟩
  · change vol V ≤ (2:ℝ)^(2*a+1) * I h
    rw [pow_add] at hh ⊢
    linarith [mul_nonneg (show (0:ℝ) ≤ 2^b by positivity) he]
  · change (2:ℝ)^b * E h ≤ _
    exact le_trans (by linarith : (2:ℝ)^b * E h ≤ (2:ℝ)^(2*a+2) * I h)
      (mul_le_mul_of_nonneg_left hi (by positivity))

variable [AddCommGroup U] [Module 𝔽 U] [Fintype U]

private theorem halve (T : Finset U) (ht : (0 : U) ∉ T) :
    ∃ f : D U, 2 * (T.filter (fun u => f u = 0)).card ≤ T.card := by
  let _ : Fintype (D U) := Fintype.ofInjective (fun f : D U => (f : U → 𝔽))
    (fun _ _ h => LinearMap.ext (congrFun h))
  have rows (u : U) (hu : u ∈ T) :
      ∑ f : D U, 2 * (if f u = 0 then 1 else 0 : ℕ) = Fintype.card (D U) := by
    have hn : ¬ ∀ f : D U, f u = 0 :=
      fun h => ht (((Module.forall_dual_apply_eq_zero_iff 𝔽 u).mp h) ▸ hu)
    obtain ⟨g,hg⟩ := not_forall.mp hn
    let w := fun f : D U => (if f u = 0 then 1 else 0 : ℕ)
    have hs : ∑ f : D U, w (f+g) = ∑ f : D U, w f := Equiv.sum_comp (Equiv.addRight g) w
    have ha (f : D U) : w f + w (f+g) = 1 := by
      simp only [w, LinearMap.add_apply]
      exact (show ∀ a b : 𝔽, b ≠ 0 → (if a = 0 then 1 else 0 : ℕ) +
        (if a+b = 0 then 1 else 0) = 1 by decide) _ _ hg
    change ∑ f : D U, 2 * w f = _
    rw [← mul_sum, two_mul]
    have hadd : ∑ f : D U, (w f + w (f+g)) = ∑ _f : D U, 1 :=
      sum_congr rfl fun f _ => ha f
    simpa only [sum_add_distrib, hs, sum_const, card_univ, smul_eq_mul, mul_one] using hadd
  have total : ∑ f : D U, 2 * (T.filter (fun u => f u = 0)).card ≤ ∑ _f : D U, T.card := by
    have hc (f : D U) : (T.filter (fun u => f u = 0)).card =
        ∑ u ∈ T, (if f u = 0 then 1 else 0 : ℕ) := by rw [sum_boole, Nat.cast_id]
    simp only [hc, mul_sum]
    rw [sum_comm, sum_congr (s₁ := T) rfl rows]
    simp [mul_comm]
  obtain ⟨f,_,hf⟩ := exists_le_of_sum_le univ_nonempty total
  exact ⟨f,hf⟩

/-- Successively halve the list of nonzero outputs with a linear test.
No assumption on the map outside the specified output list is needed. -/
theorem separate_outputs [AddCommGroup V] {d t : ℕ} {F : V → U} (hf : Deg d F)
    (T : Finset U) (ht : T.card < 2^t) :
    ∃ p : V → 𝔽, Deg (t*d) p ∧ ∀ x, F x ∈ T → (p x ≠ 0 ↔ F x = 0) := by
  suffices ∀ R : Finset U, (0 : U) ∉ R → R.card < 2^t →
      ∃ p : V → 𝔽, Deg (t*d) p ∧ ∀ x, (F x ∈ R ∨ F x = 0) → (p x ≠ 0 ↔ F x = 0) by
    obtain ⟨p,hp,hs⟩ := this (T.erase 0) (notMem_erase _ _) (card_erase_le.trans_lt ht)
    exact ⟨p,hp, fun x h => hs x (or_iff_not_imp_right.mpr (fun ne => mem_erase.mpr ⟨ne,h⟩))⟩
  clear T ht
  induction t with
  | zero =>
    intro R _ hr
    have he : R = ∅ := card_eq_zero.mp (by simpa using hr)
    exact ⟨_,deg_const _ (1:𝔽),by simp [he]⟩
  | succ t ih =>
    intro R h0 hr
    obtain ⟨f,hfilt⟩ := halve R h0
    rw [pow_succ] at hr
    obtain ⟨p,hp,hs⟩ := ih (R.filter fun u => f u = 0)
      (fun h => h0 (mem_filter.mp h).1) (by omega)
    rw [Nat.succ_mul, add_comm]
    refine ⟨_, ((deg_const d (1:𝔽)).sub (hf.post f)).mul hp, ?_⟩
    intro x hx
    by_cases h : f (F x) = 0
    · have hm := hs x (hx.imp_left (fun hu => mem_filter.mpr ⟨hu,h⟩))
      simpa [h] using hm
    · have ne : F x ≠ 0 := fun e => h (by rw [e,map_zero])
      have he := (show ∀ z : 𝔽, z ≠ 0 → 1-z = 0 by decide) _ h
      simp [ne,he]

#print axioms heavy_card
#print axioms good_shift
#print axioms separate_outputs
end
end Repair
