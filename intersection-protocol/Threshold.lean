import Layer

/-!
# Deterministic selection by signed weights

A choice is a public index, so repetitions of a pair of strings are allowed. The only
quantities used to choose a child are four separately rounded local weights. We keep the
factor `4H` in the potential, avoiding any assumption that the two halves have equal size.
-/

namespace IntersectionProtocol.Threshold

open Finset
noncomputable section

variable {ι β : Type*}

section Bisection

/-- Mean Hamming weight, scaled before rounding. -/
def scaled (H : ℕ) (A : β → Finset ι) (S : Finset β) : ℝ :=
  (∑ j ∈ S, 4 * (H : ℝ) * (A j).card) / S.card

def message (H : ℕ) (A : β → Finset ι) (S : Finset β) : ℕ := ⌊scaled H A S⌋₊

theorem message_le [Fintype ι] (H : ℕ) (A : β → Finset ι) (S : Finset β) :
    message H A S ≤ 4 * H * Fintype.card ι := by
  rcases S.eq_empty_or_nonempty with rfl | h
  · simp [message, scaled]
  have hc : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr h
  apply Nat.floor_le_of_le
  rw [scaled, div_le_iff₀ hc, mul_comm _ (S.card : ℝ), ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun j _ => ?_
  push_cast
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_univ (A j)) (by positivity)

def signed (H : ℕ) (A B : β → Finset ι) (S : Finset β) := scaled H B S - scaled H A S

def estimate (H : ℕ) (A B : β → Finset ι) (S : Finset β) : ℝ :=
  (message H B S : ℝ) - message H A S

private theorem rounding (H : ℕ) (A B : β → Finset ι) (S : Finset β) :
    estimate H A B S - 1 ≤ signed H A B S ∧ signed H A B S ≤ estimate H A B S + 1 := by
  have nn (C : β → Finset ι) : 0 ≤ scaled H C S := by unfold scaled; positivity
  unfold estimate signed message
  constructor <;> linarith [Nat.floor_le (nn A), Nat.floor_le (nn B),
    Nat.lt_floor_add_one (scaled H A S), Nat.lt_floor_add_one (scaled H B S)]

private theorem weighted (H : ℕ) (A B : β → Finset ι) {S : Finset β} (hs : S.Nonempty) :
    signed H A B S * S.card = ∑ j ∈ S, 4 * (H : ℝ) * ((B j).card - ((A j).card : ℝ)) := by
  have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hs).ne'
  simp only [signed, scaled, sub_mul, div_mul_cancel₀ _ hc, mul_sub, sum_sub_distrib]

variable [DecidableEq β]

/-- A fixed public half, independent of both inputs. -/
def half (S : Finset β) := (exists_subset_card_eq (Nat.div_le_self S.card 2)).choose

def descend (H : ℕ) (A B : β → Finset ι) (S : Finset β) :=
  if estimate H A B (half S) ≤ estimate H A B (S \ half S) then half S else S \ half S

private theorem descent (H : ℕ) (A B : β → Finset ι) (S : Finset β) (hm : 2 ≤ S.card) :
    descend H A B S ⊆ S ∧ (descend H A B S).Nonempty ∧
    (descend H A B S).card ≤ (S.card + 1) / 2 ∧
    signed H A B (descend H A B S) ≤ signed H A B S + 2 := by
  obtain ⟨hl, he⟩ : half S ⊆ S ∧ (half S).card = S.card / 2 :=
    (exists_subset_card_eq (Nat.div_le_self S.card 2)).choose_spec
  have hr := card_sdiff_add_card_eq_card hl
  have lp : 0 < (half S).card := by omega
  have rp : 0 < (S \ half S).card := by omega
  have avg : signed H A B (S \ half S) ≤ signed H A B S ∨
      signed H A B (half S) ≤ signed H A B S := by
    by_contra! hn
    have left := mul_lt_mul_of_pos_right hn.2 (show (0 : ℝ) < (half S).card by exact_mod_cast lp)
    have right := mul_lt_mul_of_pos_right hn.1
      (show (0 : ℝ) < (S \ half S).card by exact_mod_cast rp)
    have both := add_lt_add right left
    rw [← mul_add, ← Nat.cast_add, hr, weighted H A B (card_pos.mp (by omega)),
      weighted H A B (card_pos.mp rp), weighted H A B (card_pos.mp lp), sum_sdiff hl] at both
    exact (lt_irrefl _ both)
  have r := rounding H A B (S \ half S)
  have l := rounding H A B (half S)
  unfold descend
  split
  · exact ⟨hl, card_pos.mp lp, by omega, by rcases avg with h | h <;> linarith⟩
  · exact ⟨sdiff_subset, card_pos.mp rp, by omega, by rcases avg with h | h <;> linarith⟩

/-- `r` is a public depth cap. A singleton stops immediately. -/
def bisect (H : ℕ) (A B : β → Finset ι) : ℕ → Finset β → Finset β
  | 0, S => S
  | r + 1, S => if 2 ≤ S.card then bisect H A B r (descend H A B S) else S

theorem bisect_bound (H : ℕ) (A B : β → Finset ι) (r : ℕ) (S : Finset β)
    (hs : S.Nonempty) (hc : S.card ≤ 2 ^ r) :
    ∃ j ∈ S, bisect H A B r S = {j} ∧
      4 * (H : ℝ) * ((B j).card - ((A j).card : ℝ)) ≤ signed H A B S + 2 * r := by
  have stop (S : Finset β) (hs : S.Nonempty) (n : ℕ) (hn : S.card ≤ 1)
      (he : bisect H A B n S = S) :
      ∃ j ∈ S, bisect H A B n S = {j} ∧
        4 * (H : ℝ) * ((B j).card - ((A j).card : ℝ)) ≤ signed H A B S + 2 * n := by
    obtain ⟨j, hj⟩ := card_eq_one.mp (le_antisymm hn (card_pos.mpr hs))
    refine ⟨j, by simp [hj], he.trans hj, ?_⟩
    have h := weighted H A B hs
    rw [hj, card_singleton, sum_singleton, Nat.cast_one, mul_one] at h
    rw [hj, h]; exact le_add_of_nonneg_right (by positivity)
  induction r generalizing S with
  | zero => exact stop S hs 0 (by simpa using hc) rfl
  | succ r ih =>
    by_cases hm : 2 ≤ S.card
    · obtain ⟨hsub, hp, hcard, hcost⟩ := descent H A B S hm
      rw [pow_succ] at hc
      obtain ⟨j, hj, he, h⟩ := ih (descend H A B S) hp (by omega)
      refine ⟨j, hsub hj, by rw [bisect, ite_eq_left hm, he], ?_⟩
      push_cast; linarith
    exact stop S hs _ (by omega) (by rw [bisect, ite_eq_right hm])

end Bisection

section Hamming

variable [DecidableEq ι]

def distance (x y : Finset ι) := (symmDiff x y).card

theorem distance_eq (x y : Finset ι) : distance x y = (x \ y).card + (y \ x).card := by
  change ((x \ y) ∪ (y \ x)).card = _
  apply card_union_of_disjoint
  exact disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1

theorem triangle (x y z : Finset ι) : distance x z ≤ distance x y + distance y z := by
  refine (card_le_card (t := symmDiff x y ∪ symmDiff y z) ?_).trans (card_union_le _ _)
  intro i
  simp only [mem_symmDiff, mem_union]
  tauto

variable [Fintype ι]

/-- A sparse set can be listed in `r` slots from an alphabet with one extra symbol. -/
theorem sparse_count (r : ℕ) :
    ((univ : Finset (Finset ι)).filter fun D => D.card ≤ r).card ≤ (Fintype.card ι + 1) ^ r := by
  induction r with
  | zero =>
    simp
    exact card_le_one.mpr fun _ hx _ hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  | succ r ih =>
    let F := (univ : Finset (Finset ι)).filter fun D => D.card ≤ r
    let add : Option ι × Finset ι → Finset ι := fun (i, D) => i.elim D (fun x => insert x D)
    have sub : (univ.filter fun D : Finset ι => D.card ≤ r + 1) ⊆ (univ ×ˢ F).image add := by
      intro D hD
      have hd := (mem_filter.mp hD).2
      rcases D.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
      · exact mem_image.mpr ⟨(none, ∅), by simp [F], rfl⟩
      refine mem_image.mpr ⟨(some i, D.erase i), ?_, insert_erase hi⟩
      simp [F, card_erase_of_mem hi]; omega
    refine (card_le_card sub).trans (card_image_le.trans ?_)
    rw [card_product, card_univ, Fintype.card_option, pow_succ']
    exact Nat.mul_le_mul_left _ ih

def ball (x : Finset ι) (r : ℕ) := univ.filter fun y => distance y x ≤ r

theorem ball_count (x : Finset ι) (r : ℕ) : (ball x r).card ≤ (Fintype.card ι + 1) ^ r := by
  let F := (univ : Finset (Finset ι)).filter fun D => D.card ≤ r
  have sub : ball x r ⊆ F.image (fun D => symmDiff D x) := by
    intro y hy
    exact mem_image.mpr ⟨symmDiff y x, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩,
      symmDiff_symmDiff_cancel_right x y⟩
  exact (card_le_card sub).trans (card_image_le.trans (sparse_count r))

/-- Greedy colouring. The closed ball counts the new vertex, so there is a spare colour. -/
private theorem colour_on (r : ℕ) (V : Finset (Finset ι)) :
    ∃ c : Finset ι → Fin ((Fintype.card ι + 1) ^ r),
      ∀ x ∈ V, ∀ y ∈ V, distance x y ≤ r → c x = c y → x = y := by
  induction V using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0, by positivity⟩, by simp⟩
  | @insert x V hx ih =>
    obtain ⟨c, hc⟩ := ih
    have lt : ((V ∩ ball x r).image c).card < (univ : Finset (Fin ((Fintype.card ι + 1) ^ r))).card := by
      rw [card_univ, Fintype.card_fin]
      refine lt_of_le_of_lt card_image_le ((card_lt_card ?_).trans_le (ball_count x r))
      refine ⟨inter_subset_right, fun h => hx (mem_inter.mp (h ?_)).1⟩
      simp [ball, distance_eq]
    obtain ⟨a, _, ha⟩ := exists_mem_notMem_of_card_lt_card lt
    have avoid (y) (hy : y ∈ V) (hd : distance y x ≤ r) : c y ≠ a := fun he =>
      ha (mem_image.mpr ⟨y, mem_inter.mpr ⟨hy, mem_filter.mpr ⟨mem_univ _, hd⟩⟩, he⟩)
    refine ⟨Function.update c x a, ?_⟩
    intro y hy' z hz' hd he
    rcases mem_insert.mp hy' with rfl | hy <;> rcases mem_insert.mp hz' with rfl | hz
    · rfl
    · rw [Function.update_self, Function.update_of_ne (ne_of_mem_of_not_mem hz hx)] at he
      exact (avoid _ hz (by rwa [distance, symmDiff_comm] at hd) he.symm).elim
    · rw [Function.update_self, Function.update_of_ne (ne_of_mem_of_not_mem hy hx)] at he
      exact (avoid _ hy hd he).elim
    · rw [Function.update_of_ne (ne_of_mem_of_not_mem hy hx),
        Function.update_of_ne (ne_of_mem_of_not_mem hz hx)] at he
      exact hc _ hy _ hz hd he

/-- One public code works for every pair of inputs. The decoder sees only the colour and
Bob's string, and has an arbitrary default when the radius promise fails. -/
theorem hamming_code (ι : Type*) [DecidableEq ι] [Fintype ι] (t : ℕ) :
    ∃ (encode : Finset ι → Fin ((Fintype.card ι + 1) ^ (2*t)))
      (decode : Fin ((Fintype.card ι + 1) ^ (2*t)) → Finset ι → Finset ι),
      ∀ x y, distance x y ≤ t → decode (encode x) y = x := by
  classical
  obtain ⟨c, hc⟩ := colour_on (ι := ι) (2*t) univ
  let ok := fun a y x => distance x y ≤ t ∧ c x = a
  refine ⟨c, fun a y => if h : ∃ x, ok a y x then h.choose else ∅, ?_⟩
  intro x y hd
  have e : ∃ z, ok (c x) y z := ⟨x, hd, rfl⟩
  dsimp only
  rw [dite_eq_left e]
  refine hc _ (mem_univ _) _ (mem_univ _) ?_ e.choose_spec.2
  have hxy : distance y x ≤ t := by rwa [distance, symmDiff_comm]
  rw [two_mul]
  exact (triangle _ y _).trans (Nat.add_le_add e.choose_spec.1 hxy)

end Hamming

section Selection

variable [DecidableEq β] [DecidableEq ι]

def height (n : ℕ) := max 1 (Nat.clog 2 n)

/-- `01` is controlled only on average; `10` must be controlled at every possible leaf. -/
theorem signed_selection (S : Finset β) (A B : β → Finset ι) (P K : ℝ)
    (hs : S.Nonempty) (pos : ∀ j ∈ S, ((A j \ B j).card : ℝ) ≤ P)
    (neg : ∑ j ∈ S, ((B j \ A j).card : ℝ) ≤ S.card * K) :
    ∃ j ∈ S, bisect (height S.card) A B (height S.card) S = {j} ∧
      distance (A j) (B j) ≤ ⌈K + 1 + 2 * P⌉₊ := by
  let H := height S.card
  have hH : (0 : ℝ) < H := by exact_mod_cast (show 0 < H from lt_of_lt_of_le
    Nat.zero_lt_one (le_max_left _ _))
  have hcap : S.card ≤ 2 ^ H := (Nat.le_pow_clog one_lt_two S.card).trans
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  obtain ⟨j, hj, hleaf, hle⟩ := bisect_bound H A B H S hs hcap
  have ident (j : β) : (B j).card - ((A j).card : ℝ) =
      (B j \ A j).card - ((A j \ B j).card : ℝ) := by
    have h₁ := card_sdiff_add_card_inter (A j) (B j)
    have h₂ := card_sdiff_add_card_inter (B j) (A j)
    rw [inter_comm] at h₂
    have he : (B j).card + (A j \ B j).card = (A j).card + (B j \ A j).card := by omega
    linarith [show ((B j).card : ℝ) + (A j \ B j).card =
      (A j).card + ((B j \ A j).card : ℝ) by exact_mod_cast he]
  have root : signed H A B S ≤ 4 * H * K := by
    apply le_of_mul_le_mul_right _ (show (0 : ℝ) < S.card by exact_mod_cast card_pos.mpr hs)
    rw [weighted H A B hs, ← mul_sum, mul_assoc _ K, mul_comm K]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ neg) (by positivity)
    exact sum_le_sum fun i _ => by rw [ident]; exact sub_le_self _ (by positivity)
  have hsigned : (B j).card - ((A j).card : ℝ) ≤ K + 1 := by
    apply le_of_mul_le_mul_left _ (show 0 < 4 * (H : ℝ) by positivity)
    linarith
  refine ⟨j, hj, hleaf, ?_⟩
  rw [ident j] at hsigned
  apply Nat.cast_le (α := ℝ) |>.mp
  refine le_trans ?_ (Nat.le_ceil _)
  rw [distance_eq, Nat.cast_add]
  linarith [pos j hj]

variable [Fintype ι]

/-- Bob's local result, using the fixed encoder guaranteed by `hamming_code`. -/
def report (t : ℕ) (x y : Finset ι) : Finset ι :=
  (hamming_code ι t).choose_spec.choose ((hamming_code ι t).choose x) y \ y

theorem report_eq {t : ℕ} {x y : Finset ι} (hd : distance x y ≤ t) :
    report t x y = x \ y := by
  unfold report
  rw [(hamming_code ι t).choose_spec.choose_spec x y hd]

/-- The selected leaf and the exact public sparse list, including its size bound. -/
theorem recover (S : Finset β) (A B : β → Finset ι) (P K : ℝ)
    (hs : S.Nonempty) (pos : ∀ j ∈ S, ((A j \ B j).card : ℝ) ≤ P)
    (neg : ∑ j ∈ S, ((B j \ A j).card : ℝ) ≤ S.card * K) :
    ∃ j ∈ S, bisect (height S.card) A B (height S.card) S = {j} ∧
      report ⌈K + 1 + 2 * P⌉₊ (A j) (B j) = A j \ B j ∧ ((A j \ B j).card : ℝ) ≤ P := by
  obtain ⟨j, hj, he, hd⟩ := signed_selection S A B P K hs pos neg
  exact ⟨j, hj, he, report_eq hd, pos j hj⟩

/-- A full `H` levels of four local messages, one colour, and the returned sparse list.
The slots for unused levels may be padded. This counts the finite alphabets, without
encoding their product as a binary protocol tree. -/
theorem alphabet_bits (H t m : ℕ) (ι : Type*) [DecidableEq ι] [Fintype ι] :
    let p := Fintype.card ι
    let sparse := (univ : Finset (Finset ι)).filter fun D => D.card ≤ m
    (4 * H * p + 1) ^ (4 * H) * (p + 1) ^ (2 * t) * sparse.card ≤
      2 ^ (4 * H * Nat.clog 2 (4 * H * p + 1) + (2 * t + m) * Nat.clog 2 (p + 1)) := by
  intro p sparse
  have bound (a r : ℕ) : a ^ r ≤ 2 ^ (r * Nat.clog 2 a) := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two a) _
  rw [mul_assoc, pow_add]
  refine Nat.mul_le_mul (bound _ _) ?_
  refine le_trans (Nat.mul_le_mul_left _ (sparse_count (ι := ι) m)) ?_
  rw [← pow_add]
  exact bound _ _

end Selection

section Types

variable {α : Type*} [DecidableEq α] [Fintype α]

def share (D X : Finset α) : ℝ := ((D ∩ X).card : ℝ) / D.card

/-- The last grid index at which the local bit is one. Bob uses `Yᶜ`. -/
def level (p : ℕ) (D X : Finset α) : ℕ := ⌊(p : ℝ) * share D X⌋₊

def grid (p : ℕ) := Ioc 0 p

/-- Count on the positive grid, with a truncated difference even when `b < a`. -/
theorem grid_count (p a b : ℕ) (hb : b ≤ p) :
    ((grid p).filter fun j => j ≤ b ∧ ¬j ≤ a).card = b - a := by
  have eq : (grid p).filter (fun j => j ≤ b ∧ ¬j ≤ a) = Ioc a b := by
    ext j
    simp only [grid, mem_filter, mem_Ioc]
    omega
  rw [eq, Nat.card_Ioc]

omit [Fintype α] in
private theorem level_le (p : ℕ) (D X : Finset α) (hd : D.Nonempty) : level p D X ≤ p := by
  have hc : (0 : ℝ) < D.card := by exact_mod_cast card_pos.mpr hd
  have hs : share D X ≤ 1 := (div_le_one hc).mpr (by exact_mod_cast card_le_card inter_subset_left)
  exact Nat.floor_le_of_le (mul_le_of_le_one_right (by positivity) hs)

/-- For a contained type, every index is `10` and no index is `01`. In the disjoint
case, the entire negative contribution is charged to the missing-both set, plus one
grid rounding unit. Neither case charges a negative quantity. -/
theorem type_test (p : ℕ) (D X Y : Finset α) (hd : D.Nonempty)
    (pure : D ⊆ X ∩ Y ∨ Disjoint D (X ∩ Y)) :
    (∀ j ∈ grid p, (j ≤ level p D X ∧ ¬j ≤ level p D Yᶜ) ↔ D ⊆ X ∩ Y) ∧
    (((grid p).filter fun j => j ≤ level p D Yᶜ ∧ ¬j ≤ level p D X).card : ℝ) ≤
      p * share D (X ∪ Y)ᶜ + 1 := by
  rw [grid_count _ _ _ (level_le p D Yᶜ hd)]
  rcases pure with hin | hout
  · have hx : D ∩ X = D := inter_eq_left.mpr (hin.trans inter_subset_left)
    have hy : D ∩ Yᶜ = ∅ := by
      apply disjoint_iff_inter_eq_empty.mp
      exact disjoint_left.mpr fun _ h h' => (mem_compl.mp h') (mem_inter.mp (hin h)).2
    have hc : (D.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hd).ne'
    have ha : level p D X = p := by simp [level, share, hx, div_self hc]
    have hb : level p D Yᶜ = 0 := by simp [level, share, hy]
    rw [ha, hb]
    constructor
    · intro j hj
      obtain ⟨hj₁, hj₂⟩ := mem_Ioc.mp hj
      exact iff_of_true ⟨hj₂, not_le.mpr hj₁⟩ hin
    · simp only [Nat.zero_sub, Nat.cast_zero]; unfold share; positivity
  · have he : D ∩ Yᶜ = (D ∩ X) ∪ (D ∩ (X ∪ Y)ᶜ) := by
      ext i
      have h : i ∈ D → i ∉ X ∩ Y := fun hi => disjoint_left.mp hout hi
      simp only [mem_inter, mem_union, mem_compl] at h ⊢
      tauto
    have dis : Disjoint (D ∩ X) (D ∩ (X ∪ Y)ᶜ) :=
      disjoint_left.mpr fun _ h h' => (mem_compl.mp (mem_inter.mp h').2)
        (mem_union_left _ (mem_inter.mp h).2)
    have hs : share D Yᶜ = share D X + share D (X ∪ Y)ᶜ := by
      unfold share
      rw [he, card_union_of_disjoint dis, Nat.cast_add, add_div]
    have hm : level p D X ≤ level p D Yᶜ := by
      apply Nat.floor_mono
      rw [hs]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by unfold share; positivity))
        (by positivity)
    constructor
    · intro j _
      exact iff_of_false (fun h => h.2 (h.1.trans hm)) fun h =>
        (disjoint_left.mp hout hd.choose_spec (h hd.choose_spec))
    rw [Nat.cast_sub hm]
    have hb := Nat.floor_le (show 0 ≤ (p : ℝ) * share D Yᶜ by unfold share; positivity)
    rw [hs] at hb
    unfold level
    rw [hs]
    linarith [Nat.lt_floor_add_one ((p : ℝ) * share D X)]

variable [DecidableEq ι]

def bits (p : ℕ) (I : Finset ι) (D : ι → Finset α) (X : Finset α) (j : ℕ) :=
  I.filter fun i => j ≤ level p (D i) X

def contained (I : Finset ι) (D : ι → Finset α) (Z : Finset α) :=
  I.filter fun i => D i ⊆ Z

omit [Fintype α] [DecidableEq ι] in
/-- Incidence homogeneity need only hold with respect to the hidden cover blocks.
A single covered point forces its entire type into the truth. -/
theorem pure_of_cover (J : Finset ι) (C : ι → Finset α) (D Z : Finset α)
    (cover : Z ⊆ J.biUnion C) (sub : ∀ i ∈ J, C i ⊆ Z)
    (uniform : ∀ i ∈ J, ∀ x ∈ D, x ∈ C i → D ⊆ C i) :
    D ⊆ Z ∨ Disjoint D Z := by
  by_cases h : Disjoint D Z
  · exact Or.inr h
  obtain ⟨x, hx, hz⟩ := not_disjoint_iff.mp h
  obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp (cover hz)
  exact Or.inl ((uniform i hi x hx hxi).trans (sub i hi))

/-- Positions are indexed, so repeated selections of the same type are counted separately. -/
theorem grid_bounds (p : ℕ) (I : Finset ι) (D : ι → Finset α) (X Y : Finset α)
    (hi : I.card ≤ p) (hd : ∀ i ∈ I, (D i).Nonempty)
    (pure : ∀ i ∈ I, D i ⊆ X ∩ Y ∨ Disjoint (D i) (X ∩ Y)) :
    (∀ j ∈ grid p, bits p I D X j \ bits p I D Yᶜ j = contained I D (X ∩ Y)) ∧
    ∑ j ∈ grid p, ((bits p I D Yᶜ j \ bits p I D X j).card : ℝ) ≤
      p * ((∑ i ∈ I, share (D i) (X ∪ Y)ᶜ) + 1) := by
  have spec (i) (h : i ∈ I) := type_test p (D i) X Y (hd i h) (pure i h)
  constructor
  · intro j hj
    ext i
    by_cases h : i ∈ I
    · simpa only [bits, contained, mem_sdiff, mem_filter, h, true_and] using (spec i h).1 j hj
    simp [bits, contained, h]
  have eq (j) : ((bits p I D Yᶜ j \ bits p I D X j).card : ℝ) =
      ∑ i ∈ I, if j ≤ level p (D i) Yᶜ ∧ ¬j ≤ level p (D i) X then (1 : ℝ) else 0 := by
    rw [sum_boole]
    congr 2
    ext i
    simp only [bits, mem_filter, mem_sdiff]
    tauto
  simp_rw [eq]
  rw [sum_comm]
  refine le_trans (b := ∑ i ∈ I, ((p : ℝ) * share (D i) (X ∪ Y)ᶜ + 1)) ?_ ?_
  · refine sum_le_sum fun i h => ?_
    rw [sum_boole]
    exact (spec i h).2
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_add, mul_one, mul_one]
  exact add_le_add_right (by exact_mod_cast hi) _

end Types

section Recovery

variable [DecidableEq β] [DecidableEq ι] [Fintype ι]
variable {α : Type*} [DecidableEq α] [Fintype α]

/-- Public list of `10` positions, as computed from the actual bisection leaf. -/
def selected (S : Finset β) (A B : β → Finset ι) (P K : ℝ) :=
  (bisect (height S.card) A B (height S.card) S).biUnion
    (fun j => report ⌈K + 1 + 2 * P⌉₊ (A j) (B j))

/-- A list of simultaneous selections crossed with the common grid. `M` bounds the
average missing share *after* rounding the tuple distribution. -/
theorem tuple_recovery (p : ℕ) (S : Finset β) (I : Finset ι) (D : β → ι → Finset α)
    (X Y : Finset α) (P M : ℝ) (hp : 0 < p) (hs : S.Nonempty) (hi : I.card ≤ p)
    (hd : ∀ r ∈ S, ∀ i ∈ I, (D r i).Nonempty)
    (pure : ∀ r ∈ S, ∀ i ∈ I, D r i ⊆ X ∩ Y ∨ Disjoint (D r i) (X ∩ Y))
    (pos : ∀ r ∈ S, ((contained I (D r) (X ∩ Y)).card : ℝ) ≤ P)
    (neg : ∑ r ∈ S, ∑ i ∈ I, share (D r i) (X ∪ Y)ᶜ ≤ S.card * M) :
    ∃ r ∈ S, selected (S ×ˢ grid p) (fun j => bits p I (D j.1) X j.2)
      (fun j => bits p I (D j.1) Yᶜ j.2) P (M + 1) = contained I (D r) (X ∩ Y) := by
  let A := fun j : β × ℕ => bits p I (D j.1) X j.2
  let B := fun j : β × ℕ => bits p I (D j.1) Yᶜ j.2
  have spec (r) (hr : r ∈ S) := grid_bounds p I (D r) X Y hi (hd r hr) (pure r hr)
  have nonempty : (S ×ˢ grid p).Nonempty :=
    hs.product ⟨p, mem_Ioc.mpr ⟨hp, le_rfl⟩⟩
  have hpos (j) (h : j ∈ S ×ˢ grid p) : ((A j \ B j).card : ℝ) ≤ P := by
    obtain ⟨hr, hj⟩ := mem_product.mp h
    dsimp [A, B]
    rw [(spec _ hr).1 _ hj]
    exact pos _ hr
  have hneg : ∑ j ∈ S ×ˢ grid p, ((B j \ A j).card : ℝ) ≤ (S ×ˢ grid p).card * (M + 1) := by
    rw [sum_product, card_product, grid, Nat.card_Ioc, Nat.sub_zero, Nat.cast_mul]
    refine (sum_le_sum (s := S) fun r hr => (spec r hr).2).trans ?_
    rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
    have h := mul_le_mul_of_nonneg_left neg (Nat.cast_nonneg (α := ℝ) p)
    linarith
  obtain ⟨j, hj, he, hrep, _⟩ := recover _ A B P (M + 1) nonempty hpos hneg
  obtain ⟨hr, hg⟩ := mem_product.mp hj
  refine ⟨j.1, hr, ?_⟩
  change selected _ A B _ _ = _
  rw [selected, he, singleton_biUnion, hrep]
  exact (spec _ hr).1 _ hg

/-- The last two bits for each proposed name are about the whole block. Partial hits
are allowed; every whole-block hit must have a selected type inside the truth. -/
theorem verified_recovery (p : ℕ) (S : Finset β) (I : Finset ι) (C : ι → Finset α)
    (D : β → ι → Finset α) (X Y : Finset α) (P M : ℝ) (hp : 0 < p) (hs : S.Nonempty)
    (hi : I.card ≤ p) (hd : ∀ r ∈ S, ∀ i ∈ I, (D r i).Nonempty)
    (sub : ∀ r ∈ S, ∀ i ∈ I, D r i ⊆ C i)
    (pure : ∀ r ∈ S, ∀ i ∈ I, D r i ⊆ X ∩ Y ∨ Disjoint (D r i) (X ∩ Y))
    (pos : ∀ r ∈ S, ((contained I (D r) (X ∩ Y)).card : ℝ) ≤ P)
    (neg : ∑ r ∈ S, ∑ i ∈ I, share (D r i) (X ∪ Y)ᶜ ≤ S.card * M) :
    let R := selected (S ×ˢ grid p) (fun j => bits p I (D j.1) X j.2)
      (fun j => bits p I (D j.1) Yᶜ j.2) P (M + 1)
    (R.card : ℝ) ≤ P ∧ R.filter (fun i => C i ⊆ X ∧ C i ⊆ Y) = contained I C (X ∩ Y) := by
  obtain ⟨r, hr, he⟩ := tuple_recovery p S I D X Y P M hp hs hi hd pure pos neg
  dsimp only
  rw [he]
  refine ⟨pos _ hr, ?_⟩
  ext i
  simp only [contained, mem_filter]
  exact ⟨fun h => ⟨h.1.1, subset_inter h.2.1 h.2.2⟩,
    fun h => ⟨⟨h.1, (sub r hr i h.1).trans h.2⟩, h.2.trans inter_subset_left,
      h.2.trans inter_subset_right⟩⟩

end Recovery

section Core

variable {α : Type*} [DecidableEq α] [DecidableEq ι]

/-- Cross-multiplied fine size cut. -/
def tested (J : Finset ι) (D : ι → Finset α) (w q L : ℕ) :=
  J.filter fun i => L ≤ 16 * w * q * (D i).card

/-- The common budget step for approximate and exact covers. `W` is only a witness
in the analysis, not data needed to form `T`. -/
theorem fine_budget (J W : Finset ι) (D : ι → Finset α) (Z : Finset α)
    (w q L g : ℕ) (hq : 1 ≤ q) (hL : L ≤ 2 * (g + Z.card))
    (hw : W.card ≤ w) (hs : W ⊆ contained J D Z)
    (tail : 16 * q * (Z \ W.biUnion D).card ≤ g + Z.card) :
    let T := (contained (tested J D w q L) D Z).biUnion D
    T ⊆ Z ∧ 2 * q * (Z \ T).card ≤ g + T.card := by
  let T := (contained (tested J D w q L) D Z).biUnion D
  have ht : T ⊆ Z := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hi).2 hxi
  let F := W \ tested J D w q L
  have small (i) (hi : i ∈ F) : 16 * w * q * (D i).card ≤ L := by
    obtain ⟨hwi, hni⟩ := mem_sdiff.mp hi
    exact le_of_not_ge fun h => hni (mem_filter.mpr ⟨(mem_filter.mp (hs hwi)).1, h⟩)
  have loss : 16 * q * (F.biUnion D).card ≤ L := by
    rcases Nat.eq_zero_or_pos w with h | h
    · have he : F = ∅ := card_eq_zero.mp (by
        have : F.card ≤ w := (card_le_card sdiff_subset).trans hw
        omega)
      simp [he]
    apply le_of_mul_le_mul_left _ h
    calc
      _ = 16 * w * q * (F.biUnion D).card := by ring
      _ ≤ 16 * w * q * ∑ i ∈ F, (D i).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ ≤ ∑ _i ∈ F, L := by rw [mul_sum]; exact sum_le_sum small
      _ ≤ w * L := by
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans hw)
  have miss : Z \ T ⊆ (Z \ W.biUnion D) ∪ F.biUnion D := by
    intro x hx
    obtain ⟨hz, hnt⟩ := mem_sdiff.mp hx
    by_cases h : x ∈ W.biUnion D
    · obtain ⟨i, hi, hx⟩ := mem_biUnion.mp h
      refine mem_union_right _ (mem_biUnion.mpr ⟨i, mem_sdiff.mpr ⟨hi, fun hit => hnt ?_⟩, hx⟩)
      exact mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨hit, (mem_filter.mp (hs hi)).2⟩, hx⟩
    exact mem_union_left _ (mem_sdiff.mpr ⟨hz, h⟩)
  have total := Nat.mul_le_mul_left (16 * q) ((card_le_card miss).trans (card_union_le _ _))
  rw [Nat.mul_add] at total
  have rem := card_sdiff_add_card_eq_card ht
  have charge : (2 * q + 1) * (Z \ T).card ≤ g + Z.card := by
    have coef : 3 * (2 * q + 1) ≤ 16 * q := by omega
    have hh := (Nat.mul_le_mul_right (Z \ T).card coef).trans total
    rw [Nat.mul_assoc] at hh
    omega
  rw [Nat.add_mul, one_mul] at charge
  exact ⟨ht, by change 2 * q * (Z \ T).card ≤ g + T.card; omega⟩

omit [DecidableEq ι] in
/-- A disjoint dictionary pays only one copy of every missing point. -/
theorem disjoint_load (I : Finset ι) (D : ι → Finset α) (U : Finset α)
    (c L : ℕ) (hl : 0 < L) (hu : U.card ≤ L)
    (size : ∀ i ∈ I, L ≤ c * (D i).card)
    (dis : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (D i) (D j)) :
    ∑ i ∈ I, share (D i) U ≤ (c : ℝ) := by
  have pair : (↑I : Set ι).PairwiseDisjoint (fun i => D i ∩ U) := by
    intro i hi j hj hne
    exact (dis i hi j hj hne).mono inter_subset_left inter_subset_left
  have sumle : ∑ i ∈ I, (D i ∩ U).card ≤ L := by
    rw [← card_biUnion pair]
    refine (card_le_card ?_).trans hu
    intro x hx
    obtain ⟨_, _, h⟩ := mem_biUnion.mp hx
    exact (mem_inter.mp h).2
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < L by exact_mod_cast hl)
  rw [mul_sum, mul_comm (L : ℝ)]
  calc
    _ ≤ ∑ i ∈ I, (c : ℝ) * (D i ∩ U).card := by
      refine sum_le_sum fun i hi => ?_
      have hc : (0 : ℝ) < (D i).card := by
        exact_mod_cast Nat.pos_of_mul_pos_left (hl.trans_le (size i hi))
      have hs : (L : ℝ) ≤ c * ((D i).card : ℝ) := by exact_mod_cast size i hi
      unfold share
      rw [← mul_div_assoc, div_le_iff₀ hc]
      calc
        _ ≤ c * ((D i).card : ℝ) * (D i ∩ U).card := mul_le_mul_of_nonneg_right hs (by positivity)
        _ = _ := by ring
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast sumle) (by positivity)

variable [Fintype ι] [Fintype α]

/-- From the positive scale returned by the search, recover the exact incidence-type
core on equal layers. The type names, not physical points, are the Hamming coordinates. -/
theorem incidence_core (D : ι → Finset α) (X Y : Finset α) (k g w q L : ℕ)
    (hp : 0 < Fintype.card ι) (hq : 1 ≤ q)
    (hx : X.card = k) (hy : Y.card = k) (hg : Fintype.card α = 2 * k + g)
    (lo : g + (X ∩ Y).card ≤ L) (hi : L ≤ 2 * (g + (X ∩ Y).card)) (hl : 0 < L)
    (dis : ∀ i j, i ≠ j → Disjoint (D i) (D j))
    (hw : (contained univ D (X ∩ Y)).card ≤ w)
    (cover : X ∩ Y ⊆ (contained univ D (X ∩ Y)).biUnion D) :
    let p := Fintype.card ι
    let I := tested univ D w q L
    let R := selected (grid p) (bits p I D X) (bits p I D Yᶜ) w (16 * w * q + 1)
    let T := R.biUnion D
    R = contained I D (X ∩ Y) ∧ T ⊆ X ∩ Y ∧ 2 * q * ((X ∩ Y) \ T).card ≤ g + T.card := by
  let p := Fintype.card ι
  let I := tested univ D w q L
  have hc : (grid p).card = p := by simp [grid]
  have hsize (i) (h : i ∈ I) : L ≤ 16 * w * q * (D i).card := (mem_filter.mp h).2
  have hd (i) (h : i ∈ I) : (D i).Nonempty :=
    card_pos.mp (Nat.pos_of_mul_pos_left (hl.trans_le (hsize i h)))
  have hu : (X ∪ Y)ᶜ.card ≤ L := by rw [Layer.missing_card X Y k g hx hy hg]; exact lo
  have bound := disjoint_load I D (X ∪ Y)ᶜ _ L hl hu hsize (fun i _ j _ => dis i j)
  have pure (i) : D i ⊆ X ∩ Y ∨ Disjoint (D i) (X ∩ Y) := by
    refine pure_of_cover _ D _ _ cover (fun _ h => (mem_filter.mp h).2) ?_
    intro j _ x hxi hxj
    have hij : i = j := Classical.byContradiction fun h => disjoint_left.mp (dis i j h) hxi hxj
    rw [hij]
  obtain ⟨ten, neg⟩ := grid_bounds p I D X Y (card_le_univ _) hd (fun i _ => pure i)
  have neg' : ∑ j ∈ grid p, ((bits p I D Yᶜ j \ bits p I D X j).card : ℝ) ≤
      (grid p).card * (16 * (w : ℝ) * q + 1) := by
    rw [hc]
    push_cast at bound
    exact neg.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have pos (j) (hj : j ∈ grid p) : ((bits p I D X j \ bits p I D Yᶜ j).card : ℝ) ≤ w := by
    rw [ten j hj]
    have sub : contained I D (X ∩ Y) ⊆ contained univ D (X ∩ Y) :=
      fun i h => mem_filter.mpr ⟨mem_univ i, (mem_filter.mp h).2⟩
    exact_mod_cast (card_le_card sub).trans hw
  have hne : (grid p).Nonempty := card_pos.mp (hc.symm ▸ hp)
  obtain ⟨j, hj, he, hrep, _⟩ := recover _ _ _ _ _ hne pos neg'
  have eq : selected (grid p) (bits p I D X) (bits p I D Yᶜ) w (16 * w * q + 1) =
      contained I D (X ∩ Y) := by
    rw [selected, he, singleton_biUnion, hrep, ten j hj]
  dsimp only
  rw [eq]
  exact ⟨rfl, fine_budget univ _ D _ w q L g hq hi hw Subset.rfl (by
    rw [sdiff_eq_empty_iff_subset.mpr cover]; simp)⟩

end Core

end
end IntersectionProtocol.Threshold
