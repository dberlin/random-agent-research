module
public import RecordSuffix
public import MaskSplit

@[expose] public section
namespace CriticalOverlap.CriticalSource
noncomputable section
open Finset Real
open scoped Classical

variable (s : CriticalSource) {n : ℕ} (k : Time n)

/-- Both constraints include the switching time. -/
def twoStage (m : Mask n) (h c : ℝ) (x : Bits n) : Prop :=
  (∀ t ≤ k, score (s.law n) m x t ≤ h) ∧ (∀ t ≥ k, score (s.law n) m x t ≤ c)

/-- Only score differences after the switching time enter the fresh-path test. -/
def suffixBelow (m : Mask n) (B : ℝ) (x : Bits n) : Prop :=
  ∀ t ≥ k, score (s.law n) m x t - score (s.law n) m x k ≤ B

def suffixChance (B : ℝ) (m : Mask n) := prob (s.law n) (s.suffixBelow k m B)

lemma suffixBelow_congr (m : Mask n) (B : ℝ) (x y : Bits n)
    (h : ∀ i : Fin n, ¬i.val < k.val → x i = y i) :
    s.suffixBelow k m B x ↔ s.suffixBelow k m B y := by
  unfold suffixBelow
  refine forall_congr' fun t => forall_congr' fun ht => ?_
  have he : score (s.law n) m x t - score (s.law n) m x k =
      score (s.law n) m y t - score (s.law n) m y k := by
    rw [← neg_sub_neg (score (s.law n) m x k), ← neg_sub_neg (score (s.law n) m y k)]
    simp only [← prefix_steps]
    simp only [sum_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i.val < k.val
    · have hi' : i.val < t.val := lt_of_lt_of_le hi ht
      simp [hi, hi']
    · simp [letters, h i hi]
  rw [he]

/-- The fresh-path chance is exactly a survival probability on the suffix mask. -/
theorem suffixChance_split (a b : ℕ) (B : ℝ) (m : Mask (a+b)) :
    s.suffixChance (n := a+b) ⟨a, by omega⟩ B m = prob (s.law b) (fun y =>
      peak (s.law b) (m.preimage (Fin.natAdd a) (Fin.natAdd_injective b a).injOn) y ≤ B) := by
  let d := m.preimage (Fin.natAdd a) (Fin.natAdd_injective b a).injOn
  have iff' (x : Bits a) (y : Bits b) :
      s.suffixBelow ⟨a, by omega⟩ m B (Fin.append x y) ↔ peak (s.law b) d y ≤ B := by
    constructor
    · intro h
      unfold peak
      rw [← suffix_score]
      exact h _ (by simp [Fin.le_def])
    · intro h u hu
      have ha : a ≤ u.val := hu
      let t : Time b := ⟨u.val - a, by omega⟩
      have he : u = Fin.natAdd a t := Fin.ext (Nat.add_sub_of_le ha).symm
      rw [he, suffix_score]
      exact (score_le_peak (s.law b) d y t).trans h
  rw [suffixChance, prob, ← Equiv.sum_comp (Fin.appendEquiv a b), Fintype.sum_prod_type]
  calc
    _ = ∑ x, mass (s.law a) x * prob (s.law b) (fun y => peak (s.law b) d y ≤ B) := by
      refine sum_congr rfl fun x _ => ?_
      rw [prob, mul_sum]
      refine sum_congr rfl fun y _ => ?_
      have hw : mass (s.law (a+b)) (Fin.append x y) = mass (s.law a) x * mass (s.law b) y := by
        rw [mass, Fin.prod_univ_add]; simp [law, mass]
      change (if s.suffixBelow ⟨a, by omega⟩ m B (Fin.append x y) then
        mass (s.law (a+b)) (Fin.append x y) else 0) = _
      simp [iff', hw]
    _ = _ := by rw [← sum_mul, mass_sum, one_mul]

theorem average_suffixChance (a b : ℕ) (B : ℝ) :
    average (s.mask (a+b)) (s.suffixChance ⟨a, by omega⟩ B) = s.walk.survive b B := by
  have he := s.mask_split a b (fun _ => 1) (fun d => prob (s.law b) (fun y =>
    peak (s.law b) d y ≤ B))
  have hone : average (s.mask a) (fun _ => 1) = 1 := by simp [average, mask_sum]
  rw [hone, one_mul, peak_survival] at he
  simpa only [one_mul, funext (s.suffixChance_split a b B)] using he

private lemma card_before (N j : ℕ) :
    ((univ : Finset (Fin N)).filter fun i => i.val < j).card ≤ j := by
  rw [← card_image_of_injective _ Fin.val_injective]
  refine le_trans ?_ (card_range j).le
  exact card_le_card (image_subset_iff.mpr fun i hi => mem_range.mpr (mem_filter.mp hi).2)

lemma score_floor (ha : 1/2 ≤ s.a) (m : Mask n) (x : Bits n) :
    -(k.val * |log (1-s.a)|) ≤ score (s.law n) m x k := by
  rw [score, prefixMass, log_prod (fun i _ => ((s.law n).pos i (x i)).ne')]
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) (log_nonneg (by norm_num)))
  calc
    _ ≤ -(((univ : Finset (Fin n)).filter fun i => i.val < k.val).card * |log (1-s.a)|) :=
      neg_le_neg (mul_le_mul_of_nonneg_right (by exact_mod_cast card_before n k.val) (abs_nonneg _))
    _ = ∑ i : Fin n with i.val < k.val, -|log (1-s.a)| := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      refine sum_le_sum fun i _ => (neg_abs_le _).trans (log_le_log (sub_pos.mpr s.ha') ?_)
      change 1-s.a ≤ s.bit (x i)
      cases x i <;> simp [bit]
      linarith

lemma suffixBelow_of_scores (ha : 1/2 ≤ s.a) (m : Mask n) (x : Bits n) {c A : ℝ}
    (hc : c ≤ A) (h : ∀ t ≥ k, score (s.law n) m x t ≤ c) :
    s.suffixBelow k m (A + k.val * |log (1-s.a)|) x := by
  intro t ht
  linarith only [h t ht, hc, s.score_floor k ha m x]

theorem peak_prob_le_suffixChance (ha : 1/2 ≤ s.a) (m : Mask n) (A : ℝ) :
    prob (s.law n) (fun x => peak (s.law n) m x ≤ A) ≤
      s.suffixChance k (A + k.val * |log (1-s.a)|) m := by
  refine sum_le_sum fun x _ => ?_
  by_cases h : peak (s.law n) m x ≤ A
  · have hu := s.suffixBelow_of_scores k ha m x (le_refl A)
      (fun t _ => (score_le_peak _ _ _ t).trans h)
    simp [h, hu]
  · simp only [h, ite_false]
    split <;> [exact (mass_pos _ _).le; exact le_rfl]

def twoStageBarrier (ha : 1/2 ≤ s.a) {l A : ℝ} (hc : -3*l ≤ A) (H : Mask n → ℝ)
    (m : Mask n) : Barrier n where
  keep x := 0 < H m ∧ s.twoStage k m (H m) (-3*l) x
  test t := if t < k then s.suffixBelow k m (A + k.val * |log (1-s.a)|) else fun _ => True
  covers x hx t := by
    split
    · exact s.suffixBelow_of_scores k ha m x hc hx.2.2
    · trivial
  suffix t x y h := by
    split
    · rename_i ht
      exact s.suffixBelow_congr k m _ x y fun i hi => h i fun h' => hi (lt_trans h' ht)
    · exact Iff.rfl

lemma twoStage_cost (ha : 1/2 ≤ s.a) {l A d : ℝ} (hc : -3*l ≤ A) (H : Mask n → ℝ)
    (m : Mask n) (hv : 0 < H m → exp (H m) * s.suffixChance k (A + k.val * |log (1-s.a)|) m ≤ exp (-d))
    (x : Bits n) (hx : 0 < H m ∧ s.twoStage k m (H m) (-3*l) x) :
    (s.twoStageBarrier k ha hc H m).cost (s.law n) m x ≤
      k.val * exp (-d) + (n+1:ℝ) * exp (-3*l) := by
  calc
    _ ≤ ∑ t : Time n, ((if t.val < k.val then exp (-d) else 0) + exp (-3*l)) := by
      refine sum_le_sum fun t _ => ?_
      by_cases ht : t < k
      · simp only [twoStageBarrier, ht, show t.val < k.val from ht, ite_true]
        refine le_add_of_le_of_nonneg (le_trans ?_ (hv hx.1)) (exp_pos _).le
        exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (hx.2.1 t ht.le))
          (sum_nonneg fun y _ => by split <;> [exact (mass_pos _ _).le; exact le_rfl])
      · simp only [show ¬t.val < k.val from ht, ite_false, zero_add]
        exact (mul_le_of_le_one_right (exp_pos _).le (prob_le_one _ _)).trans
          (exp_le_exp.mpr (hx.2.2 t (le_of_not_gt ht)))
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      exact add_le_add_left (mul_le_mul_of_nonneg_right
        (by exact_mod_cast card_before (n+1) k.val) (exp_pos _).le) _

theorem twoStage_lower (ha : 1/2 ≤ s.a) {l A d : ℝ} (hc : -3*l ≤ A) (H : Mask n → ℝ)
    (hv : ∀ m, 0 < H m → exp (H m) * s.suffixChance k (A + k.val * |log (1-s.a)|) m ≤ exp (-d)) :
    average (s.mask n) (fun m => prob (s.law n) (fun x =>
      0 < H m ∧ s.twoStage k m (H m) (-3*l) x)) *
      (1 - (k.val * exp (-d) + (n+1:ℝ) * exp (-3*l))) ≤ bestOverlap (s.law n) (s.mask n) :=
  (barrier_sandwich (s.law n) (s.mask n) (s.mask_nonneg n) (s.twoStageBarrier k ha hc H) H _
    (fun m => s.twoStage_cost k ha hc H m (hv m))).1

theorem twoStage_upper (l : ℝ) (H : Mask n → ℝ) (hh : ∀ m, H m ≤ l) :
    bestOverlap (s.law n) (s.mask n) ≤
      average (s.mask n) (fun m => prob (s.law n) (s.twoStage k m (H m) l) + exp (-H m)) := by
  unfold bestOverlap average
  refine sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ (s.mask_nonneg n m)
  refine (overlap_barrier (s.law n) m (attained (s.law n) (s.mask n)).choose_spec.1.causal
    (H m)).trans (add_le_add_left ?_ _)
  refine sum_le_sum fun x _ => ?_
  by_cases h : peak (s.law n) m x ≤ H m
  · have hu : s.twoStage k m (H m) l x := ⟨fun t _ => (score_le_peak _ _ _ t).trans h,
      fun t _ => (score_le_peak _ _ _ t).trans (h.trans (hh m))⟩
    simp [h, hu]
  · simp only [h, ite_false]
    split <;> [exact (mass_pos _ _).le; exact le_rfl]

end
end CriticalOverlap.CriticalSource
