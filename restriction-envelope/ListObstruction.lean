import BlockCharge
import Mathlib.Data.Fintype.Sigma

noncomputable section
namespace RestrictionEnvelope.Obstruction
open Finset
open scoped Classical

section Sampling
variable {ι B α : Type} [DecidableEq ι] {p : ℝ}

private theorem expect_mono (hp : 0 ≤ p) (hq : p ≤ 1) (l : List ι) (g h : Finset ι → ℝ)
    (le : ∀ s, g s ≤ h s) : sample p l g ≤ sample p l h := by
  induction l generalizing g h with
  | nil => exact le ∅
  | cons j l ih =>
    rw [sample, sample]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih g h le) (sub_nonneg.mpr hq))
      (mul_le_mul_of_nonneg_left (ih _ _ (fun s => le (insert j s))) hp)

private theorem expect_sub (l : List ι) (g h : Finset ι → ℝ) :
    sample p l (fun s => g s - h s) = sample p l g - sample p l h := by
  induction l generalizing g h with
  | nil => rfl
  | cons j l ih =>
    simp only [sample, ih g h, ih (fun s => g (insert j s)) (fun s => h (insert j s))]
    ring

private theorem expect_sum (l : List ι) (blocks : Finset B) (g : B → Finset ι → ℝ) :
    sample p l (fun s => ∑ b ∈ blocks, g b s) = ∑ b ∈ blocks, sample p l (g b) := by
  induction l generalizing g with
  | nil => rfl
  | cons j l ih =>
    simp only [sample, ih g, ih (fun b s => g b (insert j s)), mul_sum, sum_add_distrib]

private def miss (A s : Finset ι) : ℝ := if Disjoint s A then 1 else 0

private theorem expect_miss_aux (A : Finset ι) (l : List ι) (h : l.Nodup) :
    sample p l (miss A) = (1-p) ^ (l.toFinset ∩ A).card := by
  induction l with
  | nil => simp [sample, miss]
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp h
    rw [sample, ih hl, List.toFinset_cons]
    by_cases ha : i ∈ A
    · have none : (fun s => miss A (insert i s)) = fun _ => 0 := by
        funext s
        simp [miss, disjoint_insert_left, ha]
      have zero (t : List ι) : sample p t (fun _ => 0) = 0 := by
        induction t <;> simp_all only [sample, mul_zero, add_zero]
      rw [none, zero, insert_inter_of_mem ha, card_insert_of_notMem (by simp [hi]), pow_succ']
      ring
    · have same : (fun s => miss A (insert i s)) = miss A := by
        funext s
        simp [miss, disjoint_insert_left, ha]
      rw [same, ih hl, insert_inter_of_notMem ha]
      ring

private theorem expect_both (l : List ι) (f g h : Finset ι → ℝ) :
    sample p l (fun s => (1 - f s - g s + h s) / 2) =
      (1 - sample p l f - sample p l g + sample p l h) / 2 := by
  induction l generalizing f g h with
  | nil => rfl
  | cons j l ih =>
    simp only [sample, ih f g h, ih (fun s => f (insert j s)) (fun s => g (insert j s))
      (fun s => h (insert j s))]
    ring

/-- The elementary Bernoulli bound `(1-p)^n ≤ 1/(1+p*n)` suffices here. -/
private theorem miss_bound (hp : 0 ≤ p) (hq : p ≤ 1) {n : ℕ} (hn : 1/2 ≤ p*n) :
    (1-p)^n ≤ 2/3 := by
  have low := one_add_mul_le_pow (show -2 ≤ p by linarith) n
  have prod : (1-p)^n * (1+p)^n ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (sub_nonneg.mpr hq) (by linarith)) (by nlinarith [sq_nonneg p])
  have bound : (3:ℝ)/2 ≤ (1+p)^n := by linarith
  linarith only [prod, mul_le_mul_of_nonneg_left bound (pow_nonneg (sub_nonneg.mpr hq) n)]

variable [Fintype ι]

private theorem expect_miss (A : Finset ι) : sample p univ.toList (miss A) = (1-p)^A.card := by
  simpa using expect_miss_aux (p := p) A univ.toList univ.nodup_toList

/-- Evaluate inclusion-exclusion in the very same independent erasure sampler
used by `liveCorrelation`. One live bit in each half suffices. -/
private theorem sampled_block (tag : ι → B) (b : B) (A D : Finset ι)
    (ha : ∀ i ∈ A, tag i = b) (hd : ∀ i ∈ D, tag i = b) (disj : Disjoint A D)
    (eq : A.card = D.card) (hp : 0 ≤ p) (hq : p ≤ 1) (hn : 1/2 ≤ p*A.card) :
    1 / 18 ≤ sample p univ.toList (charge tag b) := by
  let f := fun s => (1 - miss A s - miss D s + miss (A ∪ D) s) / 2
  have le : ∀ s, f s ≤ charge tag b s := by
    intro s
    by_cases a : Disjoint s A
    · simp [f, miss, disjoint_union_right, a, charge]
      split <;> norm_num
    by_cases d : Disjoint s D
    · simp [f, miss, disjoint_union_right, a, d, charge]
      split <;> norm_num
    obtain ⟨i, hi, ia⟩ := not_disjoint_iff.mp a
    obtain ⟨j, hj, jd⟩ := not_disjoint_iff.mp d
    have ne : i ≠ j := by rintro rfl; exact disjoint_left.mp disj ia jd
    have live : twoLive tag b s := ⟨i, hi, j, hj, ne, ha i ia, hd j jd⟩
    simp [f, miss, disjoint_union_right, a, d, charge, live]
  refine le_trans ?_ (expect_mono hp hq _ _ _ le)
  unfold f
  rw [expect_both, expect_miss, expect_miss, expect_miss, card_union_of_disjoint disj, ← eq, pow_add]
  have lo : 1/3 ≤ 1 - (1-p)^A.card := by linarith [miss_bound hp hq hn]
  nlinarith only [mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 1/3) lo]

private theorem layer_bound [DecidableEq B] (tag : ι → B) (L : (ι → Bool) → α)
    (labels : ∀ x y, L x = L y ↔ pattern tag (fun _ => True) x = pattern tag (fun _ => True) y)
    (blocks : Finset B) (hp : 0 ≤ p) (hq : p ≤ 1)
    (pay : ∀ b ∈ blocks, 1/18 ≤ sample p univ.toList (charge tag b)) :
    blocks.card * (1/18 : ℝ) ≤ sample p univ.toList (liveMarginals uniform id L) -
      sample p univ.toList (residualEntropy uniform id L) := by
  rw [← expect_sub]
  refine le_trans ?_ (expect_mono hp hq _ _ _ (block_charge tag L labels blocks))
  rw [expect_sum]
  simpa only [sum_const, nsmul_eq_mul] using sum_le_sum pay
end Sampling

section Layers
variable {J r n m : ℕ}

/-- Use zero-based layer indices: at `j` the two halves each have `2^j` bits. -/
private def count (n : ℕ) (j : Fin J) := n * 2^(J - (j.val + 1))

private abbrev Grid (J n : ℕ) :=
  Σ j : Fin J, Fin (count n j) × Bool × Fin (2^j.val)

private abbrev Block (r J n : ℕ) := Fin r × (Σ j : Fin J, Fin (count n j))

private theorem layer_size (n : ℕ) (j : Fin J) :
    count n j * (2 * 2^j.val) = n * 2^J := by
  rw [count, mul_assoc, ← pow_succ', Nat.pow_sub_mul_pow 2 j.isLt]

private theorem grid_size (J n : ℕ) : Fintype.card (Grid J n) = J * 2^J * n := by
  unfold Grid
  rw [Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, layer_size, sum_const,
    card_univ, smul_eq_mul]
  ring

private def layout (size : m = r * J * 2^J * n) : Fin r × Grid J n ≃ Fin m :=
  Fintype.equivOfCardEq (by rw [Fintype.card_prod, Fintype.card_fin, grid_size,
    Fintype.card_fin, size]; ring)

variable (e : Fin r × Grid J n ≃ Fin m)

private def blockOf (i : Fin m) : Block r J n :=
  ((e.symm i).1, ⟨(e.symm i).2.1, (e.symm i).2.2.1⟩)

private def inCopy (c : Fin r) (b : Block r J n) := b.1 = c

private theorem copy_size (hr : 0 < r) (size : m = r * J * 2^J * n) (c : Fin r) :
    (univ.filter fun i => inCopy c (blockOf e i)).card ≤ m/r := by
  have eq : (univ.filter fun i => inCopy c (blockOf e i)) =
      univ.image (fun u : Grid J n => e (c, u)) := by
    ext i
    rw [mem_filter, mem_image]
    simp only [mem_univ, true_and, inCopy, blockOf]
    constructor
    · intro h
      exact ⟨(e.symm i).2, by rw [← h]; simp⟩
    · rintro ⟨u, rfl⟩
      simp
  rw [eq, card_image_of_injective _ (by intro a b h; simpa using e.injective h),
    card_univ, grid_size, size, mul_assoc r, mul_assoc r, Nat.mul_div_cancel_left _ hr]

private def layer (j : Fin J) : Finset (Block r J n) :=
  univ.image (fun z : Fin r × Fin (count n j) => (z.1, ⟨j, z.2⟩))

private theorem layer_card (j : Fin J) :
    (layer (r := r) (n := n) j).card = r * count n j := by
  unfold layer
  rw [card_image_of_injective, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rintro ⟨c, a⟩ ⟨d, b⟩ h
  simpa using h

private def half (j : Fin J) (z : Fin r × Fin (count n j)) (d : Bool) :=
  univ.image fun k : Fin (2^j.val) => e (z.1, ⟨j, z.2, d, k⟩)

private theorem half_card (j : Fin J) (z : Fin r × Fin (count n j)) (d : Bool) :
    (half e j z d).card = 2^j.val := by
  unfold half
  rw [card_image_of_injective, card_univ, Fintype.card_fin]
  intro a b h
  simpa using e.injective h

private theorem half_tag (j : Fin J) (z : Fin r × Fin (count n j)) (d : Bool) :
    ∀ i ∈ half e j z d, blockOf e i = (z.1, ⟨j, z.2⟩) := by
  intro i hi
  obtain ⟨k, _, rfl⟩ := mem_image.mp hi
  unfold blockOf
  rw [e.symm_apply_apply]

private theorem halves_disjoint (j : Fin J) (z : Fin r × Fin (count n j)) :
    Disjoint (half e j z false) (half e j z true) := by
  apply disjoint_left.mpr
  intro i hi hi'
  obtain ⟨a, _, rfl⟩ := mem_image.mp hi
  obtain ⟨b, _, eq⟩ := mem_image.mp hi'
  simpa using e.injective eq

private theorem choose_layer (hJ : 0 < J) {p : ℝ} (lo : 1 / (2:ℝ)^J ≤ p) (hi : p ≤ 1) :
    ∃ j : Fin J, 1/2 ≤ p * 2^j.val ∧ p * 2^j.val ≤ 1 := by
  have last : 1/2 ≤ p * 2^(J-1) := by
    rw [div_le_iff₀ (by positivity), show J = (J-1)+1 by omega, pow_succ] at lo
    linarith
  have hex : ∃ k : ℕ, 1/2 ≤ p * 2^k := ⟨J-1, last⟩
  let k := Nat.find hex
  have hk : k ≤ J-1 := Nat.find_min' hex last
  refine ⟨⟨k, by omega⟩, Nat.find_spec hex, ?_⟩
  change p * 2^k ≤ 1
  by_cases zero : k = 0
  · simpa [zero] using hi
  have lower := lt_of_not_ge (Nat.find_min hex (show k-1 < k by omega))
  rw [show k = (k-1)+1 by omega, pow_succ]
  linarith

private theorem all_scales {α : Type} (L : (Fin m → Bool) → α)
    (labels : ∀ x y, L x = L y ↔
      pattern (blockOf e) (fun _ => True) x = pattern (blockOf e) (fun _ => True) y)
    (size : m = r * J * 2^J * n) (hm : 0 < m) (hJ : 0 < J)
    (p : ℝ) (lo : 1 / (2:ℝ)^J ≤ p) (hi : p ≤ 1) :
    (1/36 : ℝ) / J ≤ liveCorrelation uniform id L p := by
  have hp : 0 < p := lt_of_lt_of_le (by positivity) lo
  obtain ⟨j, lower, upper⟩ := choose_layer hJ lo hi
  let S := layer (r := r) (n := n) j
  have pay : ∀ b ∈ S, 1/18 ≤ sample p univ.toList (charge (blockOf e) b) := by
    intro b hb
    obtain ⟨z, _, rfl⟩ := mem_image.mp hb
    refine sampled_block _ _ _ _ (half_tag e j z false) (half_tag e j z true)
      (halves_disjoint e j z) (by rw [half_card, half_card]) hp.le hi ?_
    rw [half_card, Nat.cast_pow, Nat.cast_ofNat]
    exact lower
  have scale : (m : ℝ) = J * (S.card : ℝ) * (2 * 2^j.val) := by
    have eq : m = J * S.card * (2 * 2^j.val) := by
      unfold S
      rw [layer_card, mul_assoc, mul_assoc, layer_size, size]
      ring
    exact_mod_cast eq
  unfold liveCorrelation
  rw [Fintype.card_fin]
  apply (le_div_iff₀ (by positivity)).mpr
  refine le_trans ?_ (layer_bound _ _ labels S hp.le hi pay)
  rw [scale, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left upper (by positivity : 0 ≤ (J : ℝ) * S.card)]

end Layers

/-- Proposition 5. One finite, width-`m` first-hit list works simultaneously
for every real retention probability in the closed interval, with `c = 1/36`. -/
theorem list_obstruction {J m : ℕ} (hJ : 0 < J) (hm : 0 < m) (dvd : J * 2^J ∣ m) :
    ∃ D : DecisionList (Fin m) m, ∀ p : ℝ, 1 / (2:ℝ)^J ≤ p → p ≤ 1 →
      (1/36 : ℝ) / J ≤ liveCorrelation uniform id D.name p := by
  obtain ⟨n, hn⟩ := dvd
  have size : m = 1 * J * 2^J * n := by simpa using hn
  let e := layout size
  let D := parityList (blockOf e) (fun _ => True) (w := m) (by simp)
  exact ⟨D, all_scales e D.name (parityList_eq _ _ _) size hm hJ⟩

/-- The split form has disjoint supports across lists, width at most `m/r`
each, and the same normalized correlation lower bound for the tuple. -/
theorem split_list_obstruction {J r m : ℕ} (hJ : 0 < J) (hr : 0 < r) (hm : 0 < m)
    (dvd : r * J * 2^J ∣ m) :
    ∃ D : Fin r → DecisionList (Fin m) (m/r),
      (∀ c d, c ≠ d → ∀ u v, Disjoint ((D c).support u) ((D d).support v)) ∧
      ∀ p : ℝ, 1 / (2:ℝ)^J ≤ p → p ≤ 1 →
        (1/36 : ℝ) / J ≤ liveCorrelation uniform id (fun x c => (D c).name x) p := by
  obtain ⟨n, size⟩ := dvd
  let e := layout size
  let hw := copy_size e hr size
  let D := fun c => parityList (blockOf e) (fun b => b.1 = c) (hw c)
  refine ⟨D, ?_, all_scales e _ (split_eq (blockOf e) Prod.fst hw) size hm hJ⟩
  intro c d ne u v
  apply disjoint_left.mpr
  intro i hi hj
  have a := parityList_support (blockOf e) (fun b => b.1 = c) (hw c) u hi
  have b := parityList_support (blockOf e) (fun b => b.1 = d) (hw d) v hj
  exact ne (a.symm.trans b)

#print axioms list_obstruction
#print axioms split_list_obstruction
end RestrictionEnvelope.Obstruction
