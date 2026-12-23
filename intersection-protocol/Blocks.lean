import PrefixTree

/-! Public dictionary tests with an optional negative-score shortcut. -/
namespace IntersectionProtocol.Blocks
open Finset Layer
variable {α : Type*} [DecidableEq α] [Fintype α]

/-- Union of exactly the contained tested blocks. -/
def inside (I : Finset (Finset α)) (Z : Finset α) := (I.filter (· ⊆ Z)).biUnion id

omit [Fintype α] in
theorem inside_sub (I : Finset (Finset α)) (Z : Finset α) : inside I Z ⊆ Z := by
  intro e he
  obtain ⟨C, hc, hx⟩ := mem_biUnion.mp he
  exact (mem_filter.mp hc).2 hx

def cost (p n L : ℕ) := 2*p + 2*p*(L+1) + Buckets.bits (2*p+n+1) L + 1 + (L+3)

/-- If the missing load is too high, fall back to the public shortcut. Otherwise
Bob reports all near-one names contained in his input, and Alice answers with a
subset of these names. The continuation receives the exact union. -/
theorem test {Z : Type*} [Nonempty Z] (D : Finset α → Finset α → Prop)
    (F : Finset α → Finset α → Z) (I : Finset (Finset α)) (p n L c : ℕ)
    (size : I.card ≤ 2^L) (ne : ∀ C ∈ I, C.Nonempty)
    (load : ∀ x y, D x y → ∑ C ∈ I, mass (uniform id C) (x ∩ y) ≤ (p : ℝ))
    (stop : Can c (fun x y => D x y ∧ (n : ℝ) < ∑ C ∈ I, mass (uniform id C) (x ∪ y)ᶜ) F)
    (next : ∀ T, Can c (fun x y => D x y ∧ inside I (x ∩ y) = T) F) :
    Can (c + cost p n L) D F := by
  classical
  let w := uniform (α := α) id
  let a := fun x : Finset α => fun S => mass (w S) x
  let b := fun y : Finset α => fun S => 1 - mass (w S) y
  let val := fun x => ⌊4 * ∑ S ∈ I, a x S⌋
  let low := fun (m : ℤ) y => (m : ℝ)/4 - ∑ S ∈ I, b y S
  have nn (S) (U) : 0 ≤ mass (w S) U := sum_nonneg fun i _ => uniform_nn _ _ i
  have full (S) (hs : S ∈ I) (U) (hu : S ⊆ U) : mass (w S) U = 1 := by
    rw [show w = uniform id from rfl, uniform_mass id S U hu]
    simp [ne S hs]
  have tot (S) (hs : S ∈ I) := full S hs univ (subset_univ _)
  have rangeA (x S) (hs : S ∈ I) : a x S ≤ 1 := by
    rw [← tot S hs]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ => uniform_nn _ _ z
  have upper (x y S) (hs : S ∈ I) : score (w S) x y ≤ mass (w S) (x ∩ y) := by
    rw [score_eq _ _ _ (tot S hs)]
    exact sub_le_self _ (nn _ _)
  let M := Icc (0 : ℤ) (4*I.card)
  have hm : M.card ≤ 2^(L+3) := by
    have card : M.card = 4*I.card+1 := by unfold M; rw [Int.card_Icc]; omega
    rw [card, pow_add]
    have := Nat.one_le_two_pow (n := L)
    omega
  obtain ⟨msg, est, correct⟩ := Buckets.sketch I (2*p+n+1) L (Nat.succ_pos _) size
  rw [show c + cost p n L = c + 2*p + 2*p*(L+1) + Buckets.bits (2*p+n+1) L + 1 + (L+3) by
    unfold cost; omega]
  refine Can.send false (L+3) M (fun m x => val x = m) hm ?_ ?_
  · intro x y _
    refine ⟨val x, mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · exact Int.floor_nonneg.mpr (mul_nonneg (by norm_num) (sum_nonneg fun S _ => nn S x))
    · have hs : ∑ S ∈ I, a x S ≤ (I.card : ℝ) := by
        simpa using sum_le_sum (s := I) (f := a x) (g := fun _ => (1 : ℝ)) (fun S h => rangeA x S h)
      have ht : (val x : ℝ) ≤ 4 * (I.card : ℝ) := (Int.floor_le _).trans (by linarith)
      exact_mod_cast ht
  intro m _
  refine Can.ask true (fun y => low m y < -n - 1/4) ?_ ?_
  · refine stop.mono (by omega) ?_
    intro x y h
    refine ⟨h.1.1, ?_⟩
    have hl : Layer.lower I w x y < -(n : ℝ) - 1/4 := by
      change low (val x) y < _
      rw [show val x = m from h.1.2]; exact h.2
    have hsum : ∑ S ∈ I, -mass (w S) (x ∪ y)ᶜ ≤ ∑ S ∈ I, score (w S) x y := by
      refine sum_le_sum fun S hs => ?_
      rw [score_eq _ _ _ (tot S hs)]
      linarith [nn S (x ∩ y)]
    rw [sum_neg_distrib] at hsum
    change _ < ∑ S ∈ I, mass (w S) (x ∪ y)ᶜ
    linarith [(lower_bounds I w x y).2]
  refine Can.send false (Buckets.bits (2*p+n+1) L) univ (fun u x => msg (a x) = u)
    (by rw [card_univ, Buckets.alphabet]) (fun x _ _ => ⟨msg (a x), mem_univ _, rfl⟩) ?_
  intro u _
  let list := fun y => names I (est u (b y)) y
  have decode (x y) (hd : D x y) (hm : val x = m) (hl : ¬low m y < -n - 1/4) (he : msg (a x) = u) :
      (list y).card ≤ 2*p ∧ (list y).filter (· ⊆ x) = I.filter (· ⊆ x ∩ y) := by
    have hlo : -(n : ℝ) - 1/4 ≤ Layer.lower I w x y := by
      change _ ≤ low (val x) y
      rw [hm]; exact le_of_not_gt hl
    have hp : ∑ S ∈ I, mass (w S) (x ∩ y) ≤ p := load x y hd
    have hv : Buckets.valid I (2*p+n+1) (a x) (b y) := by
      refine ⟨fun S hs => ⟨nn _ _, rangeA _ _ hs⟩, ?_⟩
      change ∑ S ∈ I, |score (w S) x y| ≤ _
      have hsum : ∑ S ∈ I, |score (w S) x y| ≤ ∑ S ∈ I, (2*mass (w S) (x ∩ y) - score (w S) x y) := by
        refine sum_le_sum fun S hs => abs_le.mpr ⟨by linarith [nn S (x ∩ y)], by linarith [upper x y S hs]⟩
      rw [sum_sub_distrib, ← mul_sum] at hsum
      push_cast
      linarith [(lower_bounds I w x y).1]
    have err := correct (a x) (b y) hv
    rw [he] at err
    have good (S) (hs : S ∈ I) : |est u (b y) S - score (w S) x y| < 1/8 := err S hs
    constructor
    · have half : ∑ _S ∈ list y, (1/2 : ℝ) ≤ p := by
        refine le_trans (b := ∑ S ∈ list y, mass (w S) (x ∩ y)) ?_ ?_
        · refine sum_le_sum fun S hs => ?_
          obtain ⟨hi, ht, _⟩ := mem_filter.mp hs
          linarith [(abs_lt.mp (good S hi)).2, upper x y S hi]
        exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun S _ _ => nn S _).trans hp
      rw [sum_const, nsmul_eq_mul] at half
      exact_mod_cast (show ((list y).card : ℝ) ≤ 2*p by linarith)
    · ext S
      simp only [list, names, mem_filter]
      constructor
      · exact fun h => ⟨h.1.1, subset_inter h.2 h.1.2.2⟩
      · rintro ⟨hi, hz⟩
        have hx := hz.trans inter_subset_left
        have hy := hz.trans inter_subset_right
        have hone : score (w S) x y = 1 := by
          rw [score, full S hi _ hx, full S hi _ hy]; norm_num
        exact ⟨⟨hi, by linarith [(abs_lt.mp (good S hi)).1], hy⟩, hx⟩
  refine Can.report L (2*p) I size list ?_ ?_
  · intro x y h
    exact ⟨filter_subset _ _, (decode x y h.1.1.1 h.1.1.2 h.1.2 h.2).1⟩
  intro S
  by_cases hs : S.card ≤ 2*p
  case neg =>
    refine Can.constant (Classical.arbitrary Z) fun x y h => ?_
    obtain ⟨⟨⟨⟨hd, hm⟩, hl⟩, he⟩, hS⟩ := h
    exact absurd (hS ▸ (decode x y hd hm hl he).1) hs
  refine Can.send false (2*p) S.powerset (fun R x => S.filter (· ⊆ x) = R)
    (by rw [card_powerset]; exact Nat.pow_le_pow_right (by decide) hs) ?_ ?_
  · exact fun x _ _ => ⟨_, mem_powerset.mpr (filter_subset _ _), rfl⟩
  intro R _
  refine (next (R.biUnion id)).mono le_rfl ?_
  intro x y h
  obtain ⟨⟨⟨⟨⟨hd, hm⟩, hl⟩, he⟩, hS⟩, hR⟩ := h
  refine ⟨hd, ?_⟩
  rw [inside, ← (decode x y hd hm hl he).2, hS, show S.filter (· ⊆ x) = R from hR]
end IntersectionProtocol.Blocks
