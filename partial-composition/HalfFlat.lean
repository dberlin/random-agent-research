module
public import ParityStage
public import ParityMerge
public import ParityBill

@[expose] public section
namespace PartialComposition.Secret.Linear.ParityPrice
open Finset
open scoped Classical
noncomputable section
variable {N : ℕ}

private theorem mask_eq {m : ℕ} {x y : Mask m} (h : ∀ i, x.val i = y.val i) : x = y := by
  cases x; cases y
  congr 1
  exact funext h

private theorem translate_twice {m : ℕ} (a x : Mask m) : joinMask a (joinMask a x) = x := by
  apply mask_eq
  intro i
  simp only [joinMask, ← mul_assoc, a.sq, one_mul]

private theorem flip_column (a x : Mask (labels N)) (j : Group N)
    (h : a.val (column N j) = -1) :
    j ∈ active N (joinMask a x) ↔ j ∉ active N x := by
  simp only [active, mem_filter, mem_univ, true_and]
  change a.val (column N j) * x.val (column N j) = -1 ↔ _
  by_cases hx : x.val (column N j) = -1
  · norm_num [h, hx]
  · norm_num [h, x.sign _ hx]

/-- Translation by two masks differing at the column exchanges its two fibers. -/
private theorem balanced (S : Finset (Mask (labels N)))
    (flat : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, joinMask (joinMask x y) z ∈ S)
    (j : Group N) {a b : Mask (labels N)} (ha : a ∈ S) (hb : b ∈ S)
    (onA : j ∈ active N a) (offB : j ∉ active N b) :
    (S.filter fun x => j ∈ active N x).card = (S.filter fun x => j ∉ active N x).card := by
  simp only [active, mem_filter, mem_univ, true_and] at onA offB
  have flip (x : Mask (labels N)) :
      j ∈ active N (joinMask (joinMask a b) x) ↔ j ∉ active N x := by
    apply flip_column
    change a.val (column N j) * b.val (column N j) = -1
    rw [onA, b.sign _ offB, mul_one]
  refine card_bij' (fun x _ => joinMask (joinMask a b) x)
    (fun x _ => joinMask (joinMask a b) x) ?_ ?_
    (fun x _ => translate_twice _ x) (fun x _ => translate_twice _ x)
  · intro x hx
    obtain ⟨hs,h⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨flat a ha b hb x hs, fun e => (flip x).mp e h⟩
  · intro x hx
    obtain ⟨hs,h⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨flat a ha b hb x hs, (flip x).mpr h⟩

theorem flat_half (S : Finset (Mask (labels N)))
    (flat : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, joinMask (joinMask x y) z ∈ S)
    (j : Group N) (hit : (S.filter fun x => j ∈ active N x).Nonempty) :
    S.card ≤ 2 * (S.filter fun x => j ∈ active N x).card := by
  obtain ⟨a,ha⟩ := hit
  obtain ⟨hs,h⟩ := mem_filter.mp ha
  have partition := card_filter_add_card_filter_not (s := S) (fun x => j ∈ active N x)
  by_cases miss : (S.filter fun x => j ∉ active N x).Nonempty
  · obtain ⟨b,hb⟩ := miss
    obtain ⟨ht,k⟩ := mem_filter.mp hb
    have eq := balanced S flat j hs ht h k
    omega
  · rw [not_nonempty_iff_eq_empty.mp miss, card_empty] at partition
    omega

private theorem column_bound (S : Finset (Mask (labels N)))
    (flat : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, joinMask (joinMask x y) z ∈ S)
    (b : Mask (labels N)) (hb : b ∈ S) (j : Group N) :
    (S.filter fun x => j ∈ active N x).card +
      (S.filter fun x => j ∈ active N (joinMask b x)).card ≤ S.card := by
  have partition := card_filter_add_card_filter_not (s := S) (fun x => j ∈ active N x)
  by_cases h : j ∈ active N b
  · have eq : (S.filter fun x => j ∈ active N (joinMask b x)) =
        S.filter fun x => j ∉ active N x := by
      simp only [active, mem_filter, mem_univ, true_and] at h
      exact filter_congr fun x _ => flip_column b x j h
    rw [eq, partition]
  · have eq : (S.filter fun x => j ∈ active N (joinMask b x)) =
        S.filter fun x => j ∈ active N x := by
      simp only [active, mem_filter, mem_univ, true_and] at h
      apply filter_congr
      intro x _
      simp only [active, mem_filter, mem_univ, true_and]
      change b.val (column N j) * x.val (column N j) = -1 ↔ _
      rw [b.sign _ h, one_mul]
    rw [eq]
    by_cases hit : (S.filter fun x => j ∈ active N x).Nonempty
    · obtain ⟨a,ha⟩ := hit
      obtain ⟨hs,k⟩ := mem_filter.mp ha
      have e := balanced S flat j hs hb k h
      omega
    · simp [not_nonempty_iff_eq_empty.mp hit]

private theorem count_columns (S : Finset (Mask (labels N)))
    (f : Mask (labels N) → Mask (labels N)) :
    ∑ x ∈ S, (active N (f x)).card = ∑ j : Group N, (S.filter fun x => j ∈ active N (f x)).card := by
  simp only [active, mem_filter, mem_univ, true_and, card_filter]
  rw [sum_comm]

theorem flat_upper (large : 16 ≤ depth N) (S : Finset (Mask (labels N)))
    (flat : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, joinMask (joinMask x y) z ∈ S)
    (size : 16 ≤ S.card) :
    (∑ x ∈ S, ((active N x).card : ℝ)) ≤ (S.card : ℝ) * ((2 : ℝ) * groups N / 3) := by
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < S.card by omega)
  have lower : (S.card - 1) * dist N ≤ ∑ x ∈ S, (active N (joinMask b x)).card := by
    calc
      _ = ∑ _x ∈ S.erase b, dist N := by rw [sum_const, smul_eq_mul, card_erase_of_mem hb]
      _ ≤ ∑ x ∈ S.erase b, (active N (joinMask b x)).card := by
        refine sum_le_sum fun x hx => active_distance large _ ?_
        by_contra! h
        apply (mem_erase.mp hx).1
        have eq : joinMask b x = unit _ := mask_eq h
        rw [← translate_twice b x, eq]
        exact mask_eq fun i => mul_one (b.val i)
      _ ≤ _ := sum_le_sum_of_subset (erase_subset _ _)
  have upper : (∑ x ∈ S, (active N x).card) + (S.card - 1) * dist N ≤ groups N * S.card := by
    apply (Nat.add_le_add_left lower _).trans
    rw [count_columns S (fun x => x), count_columns S (joinMask b), ← sum_add_distrib]
    simpa [Group] using sum_le_sum (s := univ) (fun j _ => column_bound S flat b hb j)
  have d : 16 * groups N ≤ 45 * dist N := by unfold dist; omega
  have h₁ := Nat.mul_le_mul_left S.card d
  have h₂ := Nat.mul_le_mul_right (dist N) (show 15 * S.card ≤ 16 * (S.card - 1) by omega)
  have bound : 3 * (∑ x ∈ S, (active N x).card) ≤ S.card * (2 * groups N) := by
    nlinarith only [upper,h₁,h₂]
  rw [← mul_div_assoc, le_div_iff₀ (by norm_num : (0 : ℝ) < 3), mul_comm _ (3 : ℝ)]
  exact_mod_cast bound

#check flat_half
#print axioms flat_half
#check flat_upper
#print axioms flat_upper
end
end PartialComposition.Secret.Linear.ParityPrice
