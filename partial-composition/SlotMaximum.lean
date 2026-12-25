module
public import SlotOscillation

@[expose] public section
namespace PartialComposition.Secret.Linear.Slot.Triangle
open Finset Polynomial
open scoped Classical
noncomputable section
variable {S : Type} [DecidableEq S] [Fintype S] {a : ℝ} {x : S → ℝ}
  {Q : (S → ℝ) → ℝ}

private def faceMass (a : ℝ) (Q : (S → ℝ) → ℝ) (x : S → ℝ) : ℝ :=
  ∑ T ∈ (univ : Finset S).powerset, 8^T.card * Q (pin a x T)

private theorem faceMass_continuous (hc : Continuous Q) (a : ℝ) :
    Continuous (faceMass a Q) := by
  apply continuous_finsetSum
  intro T _
  refine continuous_const.mul (hc.comp (show Continuous (fun y => pin a y T) from ?_))
  apply continuous_pi
  intro i
  by_cases h : i ∈ T
  · simp only [pin, h, ↓reduceIte]; exact continuous_const
  · simp only [pin, h, ↓reduceIte]; exact continuous_apply i

omit [Fintype S] in
private theorem pin_inside (top : a ≤ 1) (hx : ∀ j, a ≤ x j ∧ x j ≤ 1)
    (T : Finset S) : ∀ j, a ≤ pin a x T j ∧ pin a x T j ≤ 1 := by
  intro j
  unfold pin
  split
  · exact ⟨le_rfl, top⟩
  · exact hx j

omit [Fintype S] in
private theorem pin_more (a : ℝ) (x : S → ℝ) (i : S) (T : Finset S) :
    pin a x (insert i T) = Function.update (pin a x T) i a := by
  funext j
  by_cases h : j = i
  · subst j; simp [pin]
  · simp [pin, h]

/-- At cost below twice the dimension each product has a constant factor,
    so the two faces differing only in that factor cancel. -/
private theorem face_alternating {d : ℕ} (w : Weighted S d Q) (low : d < 2 * Fintype.card S)
    (a : ℝ) (x : S → ℝ) :
    (∑ T ∈ (univ : Finset S).powerset, alt T * Q (pin a x T)) = 0 := by
  induction w with
  | add _ _ hu hv => simp only [mul_add, sum_add_distrib, hu, hv, zero_add]
  | term c n H size bound =>
    obtain ⟨i,hi⟩ : ∃ i, n i < 2 := by
      by_contra! ge
      have h := (sum_le_sum (s := univ) fun i _ => ge i).trans size
      exact low.not_ge (by simpa [mul_comm] using h)
    have deg : (H i).natDegree = 0 := by have := bound i; omega
    let f (T : Finset S) := alt T * (c * ∏ j, (H j).eval (pin a x T j))
    have flip (T : Finset S) (hT : T ∈ (univ.erase i).powerset) : f (insert i T) = -f T := by
      unfold f
      rw [alt_insert (notMem_mono (mem_powerset.mp hT) (notMem_erase _ _)), neg_mul]
      congr 3
      apply prod_congr rfl
      intro j _
      by_cases h : j = i
      · subst j; rw [eq_C_of_natDegree_eq_zero deg, eval_C, eval_C]
      · simp [pin, h]
    change ∑ T ∈ (univ : Finset S).powerset, f T = 0
    rw [← insert_erase (mem_univ i), sum_powerset_insert (notMem_erase _ _),
      sum_congr rfl flip, sum_neg_distrib, add_neg_cancel]

/-- Adding eight copies of the zero alternating sum leaves nonnegative
    coefficients, and changes the empty-face coefficient to nine. -/
private theorem face_gap {d : ℕ} (w : Weighted S d Q) (low : d < 2 * Fintype.card S)
    (pos : ∀ T, 0 < Q (pin a x T)) : 9 * Q x ≤ faceMass a Q x := by
  let f (T : Finset S) := (8^T.card + 8 * alt T) * Q (pin a x T)
  have nn (T : Finset S) (_ : T ∈ (univ : Finset S).powerset) : 0 ≤ f T := by
    refine mul_nonneg ?_ (pos T).le
    by_cases h : T = ∅
    · subst T; norm_num [alt]
    have hp : (8:ℝ)^1 ≤ 8^T.card :=
      pow_le_pow_right₀ (by norm_num) (card_pos.mpr (nonempty_iff_ne_empty.mpr h))
    have lo := (neg_le_abs (alt T)).trans_eq (abs_alt T)
    linarith
  have start : f ∅ = 9 * Q x := by
    have e : pin a x ∅ = x := by ext; simp [pin]
    norm_num [f, alt, e]
  rw [← start]
  refine (single_le_sum nn (by simp : ∅ ∈ (univ : Finset S).powerset)).trans_eq ?_
  simp only [f, add_mul, mul_assoc, sum_add_distrib, ← mul_sum,
    face_alternating w low a x, mul_zero, add_zero, faceMass]

/-- Count a face once for every coordinate pinned in it. Dividing the
    contribution by its cardinality recovers the terminal projection. -/
private theorem face_count (a : ℝ) (x : S → ℝ) (Q : (S → ℝ) → ℝ) :
    faceMass a Q x - Q x =
      8 * ∑ i, project a x i Q (Fintype.card S - 1) a := by
  let share (T : Finset S) := (8:ℝ)^T.card / T.card * Q (pin a x T)
  have slices (i : S) : (∑ T ∈ (univ : Finset S).powerset, if i ∈ T then share T else 0) =
      8 * project a x i Q (Fintype.card S - 1) a := by
    rw [← insert_erase (mem_univ i), sum_powerset_insert (notMem_erase _ _)]
    have none (T : Finset S) (hT : T ∈ (univ.erase i).powerset) :
        (if i ∈ T then share T else 0) = 0 :=
      ite_eq_right (notMem_mono (mem_powerset.mp hT) (notMem_erase _ _))
    rw [sum_eq_zero none, zero_add, project, mul_sum]
    apply sum_congr rfl
    intro T hT
    have ne := notMem_mono (mem_powerset.mp hT) (notMem_erase i univ)
    rw [ite_eq_left (mem_insert_self _ _), coeff, ite_eq_left (by simp), weight]
    unfold share
    rw [card_insert_of_notMem ne, Nat.cast_add, Nat.cast_one, pow_succ, pin_more]
    ring
  rw [mul_sum, ← sum_congr rfl (fun i _ => slices i), sum_comm]
  have e : pin a x ∅ = x := by ext; simp [pin]
  unfold faceMass
  rw [← sum_erase_add _ _ (by simp : ∅ ∈ (univ : Finset S).powerset),
    card_empty, pow_zero, one_mul, e, add_sub_cancel_right]
  symm
  rw [← sum_erase_add _ (fun T => ∑ i, if i ∈ T then share T else 0)
    (by simp : ∅ ∈ (univ : Finset S).powerset)]
  simp only [notMem_empty, ↓reduceIte, sum_const_zero, add_zero]
  apply sum_congr rfl
  intro T hT
  have hp : 0 < (T.card : ℝ) := by
    exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr (mem_erase.mp hT).1)
  rw [sum_ite_mem univ T (fun _ => share T), univ_inter, sum_const, nsmul_eq_mul]
  unfold share
  field_simp

/-- On each line, the two halves of the face sum pay for the absolute
    oscillations simultaneously. -/
private theorem face_oscillation (top : a ≤ 1)
    (positive : ∀ y, (∀ j, a ≤ y j ∧ y j ≤ 1) → 0 < Q y)
    (hx : ∀ j, a ≤ x j ∧ x j ≤ 1)
    (hmax : ∀ y, (∀ j, a ≤ y j ∧ y j ≤ 1) → faceMass a Q y ≤ faceMass a Q x)
    (i : S) (u : ℝ) (au : a ≤ u) (u1 : u ≤ 1) :
    (∑ T ∈ (univ.erase i).powerset, 8^T.card *
      |Q (Function.update (pin a x T) i u) - Q (Function.update (pin a x T) i a)|) ≤
      faceMass a Q x := by
  let y := Function.update x i u
  have hy : ∀ j, a ≤ y j ∧ y j ≤ 1 := by
    intro j
    by_cases h : j = i
    · subst j; simpa [y] using And.intro au u1
    · simpa [y, h] using hx j
  refine le_trans ?_ (hmax y hy)
  unfold faceMass
  conv_rhs =>
    rw [← insert_erase (mem_univ i), sum_powerset_insert (notMem_erase _ _), ← sum_add_distrib]
  apply sum_le_sum
  intro T hT
  have ne := notMem_mono (mem_powerset.mp hT) (notMem_erase i univ)
  have first : pin a y T = Function.update (pin a x T) i u := by
    funext j
    by_cases h : j = i
    · subst j; simp [pin, y, ne]
    · simp [pin, y, h]
  have second : pin a y (insert i T) = Function.update (pin a x T) i a := by
    rw [pin_more, first, Function.update_idem]
  have p := positive _ (pin_inside top hy T)
  have q := positive _ (pin_inside top hy (insert i T))
  rw [← first, ← second, card_insert_of_notMem ne, pow_succ, mul_assoc, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [abs_le]
  constructor <;> linarith

/-- Below twice the slot count no weighted polynomial separates the box
    from the single-zero faces under the quadratic width conditions. -/
theorem weighted_impossible {d : ℕ} (w : Weighted S d Q) (low : d < 2 * Fintype.card S)
    (hc : Continuous Q)
    (positive : ∀ x, (∀ i, a ≤ x i ∧ x i ≤ 1) → 0 < Q x)
    (negative : ∀ x, (∀ i, a ≤ x i ∧ x i ≤ 1) → ∀ i, Q (Function.update x i 0) < 0)
    (ha : 0 < a) (top : a ≤ 1)
    (small : a * (2 * ((Fintype.card S : ℝ) - 1))^2 ≤ 1/16)
    (budget : 2048 * a * Fintype.card S * ((Fintype.card S : ℝ) - 1) ≤ 8/9) :
    False := by
  have dim : 0 < Fintype.card S := by omega
  have : Nonempty S := Fintype.card_pos_iff.mp dim
  let N := Fintype.card S - 1
  have castN : (N : ℝ) = (Fintype.card S : ℝ) - 1 := by
    unfold N; rw [Nat.cast_sub dim, Nat.cast_one]
  let box := Set.pi Set.univ (fun _ : S => Set.Icc a 1)
  have compact : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  have inhabit : box.Nonempty := ⟨fun _ => a, fun _ _ => ⟨le_rfl, top⟩⟩
  obtain ⟨x, hx, hmax⟩ := compact.exists_isMaxOn inhabit (faceMass_continuous hc a).continuousOn
  have inside : ∀ j, a ≤ x j ∧ x j ≤ 1 := fun j => hx j (Set.mem_univ j)
  have gap := face_gap w low (fun T => positive _ (pin_inside top inside T))
  let M := faceMass a Q x
  have mp : 0 < M := (mul_pos (by norm_num) (positive x inside)).trans_le gap
  have osc := face_oscillation top positive inside (fun y hy => hmax (show y ∈ box from
    fun j _ => hy j))
  have line (i : S) : project a x i Q N a < 256*a*N*M := by
    have zero : project a x i Q N 0 < 0 := by
      unfold project
      apply sum_neg _ ⟨∅, by simp⟩
      intro T _
      rw [coeff, ite_eq_left (by simp [N])]
      exact mul_neg_of_pos_of_neg (weight_pos _) (negative _ (pin_inside top inside T) i)
    have bound := project_bound w low ha mp (osc i) N (by rw [castN]; exact small)
    linarith only [zero, (abs_le.mp bound).1]
  have total := sum_lt_sum_of_nonempty (s := univ) univ_nonempty (fun i _ => line i)
  rw [sum_const, card_univ, nsmul_eq_mul] at total
  have upper : M - Q x < 8/9 * M := by
    calc
      _ = 8 * ∑ i, project a x i Q N a := face_count a x Q
      _ < 8 * (Fintype.card S * (256*a*N*M)) := mul_lt_mul_of_pos_left total (by norm_num)
      _ = 2048 * a * Fintype.card S * ((Fintype.card S : ℝ) - 1) * M := by rw [castN]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right budget mp.le
  change 9 * Q x ≤ M at gap
  linarith only [gap, upper]

#check weighted_impossible
#print axioms weighted_impossible
end
end PartialComposition.Secret.Linear.Slot.Triangle
