module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace Multi.ParityEdges
open Finset Classical

abbrev Cube (b : ℕ) := Fin b → Bool
variable {b : ℕ}

def flip (i : Fin b) (x : Cube b) : Cube b := fun j => if j = i then !x j else x j

def parity (x : Cube b) : Bool := decide ((∑ j, (x j).toNat) % 2 = 1)

def side (b : ℕ) (c : Bool) := univ.filter fun x : Cube b => parity x = c

theorem flip_twice (i : Fin b) (x : Cube b) : flip i (flip i x) = x := by
  funext j
  by_cases h : j = i <;> simp [flip, h]

theorem parity_flip (i : Fin b) (x : Cube b) : parity (flip i x) = !parity x := by
  have rest : (∑ j ∈ univ.erase i, ((flip i x) j).toNat) =
      ∑ j ∈ univ.erase i, (x j).toNat := by
    exact sum_congr rfl fun j hj => by simp [flip, (mem_erase.mp hj).1]
  unfold parity
  rw [← add_sum_erase _ (fun j => ((flip i x) j).toNat) (mem_univ i), rest,
    ← add_sum_erase _ (fun j => (x j).toNat) (mem_univ i)]
  simp only [flip, ↓reduceIte]
  apply Bool.eq_iff_iff.mpr
  cases x i <;> simp <;> omega

theorem pair_sum {R : Type} [AddCommMonoid R] (i : Fin b) (c : Bool) (f : Cube b → R) :
    ∑ x ∈ side b c, f (flip i x) = ∑ x ∈ side b (!c), f x := by
  apply sum_bij' (fun x _ => flip i x) (fun x _ => flip i x)
  · intro x hx
    simp [side, parity_flip, (mem_filter.mp hx).2]
  · intro x hx
    simp [side, parity_flip, (mem_filter.mp hx).2]
  · exact fun x _ => flip_twice i x
  · exact fun x _ => flip_twice i x
  · exact fun _ _ => rfl

theorem both {R : Type} [AddCommMonoid R] (c : Bool) (f : Cube b → R) :
    (∑ x ∈ side b c, f x) + (∑ x ∈ side b (!c), f x) = ∑ x, f x := by
  have e : side b (!c) = univ.filter fun x : Cube b => ¬parity x = c := by
    ext x
    cases c <;> simp [side]
  rw [e]
  exact sum_filter_add_sum_filter_not _ _ _

@[simp] theorem cube_card (b : ℕ) : Fintype.card (Cube b) = 2 ^ b := by
  simp [Cube]

theorem side_card (hb : 0 < b) (c : Bool) : (side b c).card = 2 ^ (b-1) := by
  have eq := pair_sum ⟨0, hb⟩ c (fun _ => (1 : ℕ))
  have total := both c (fun _ : Cube b => (1 : ℕ))
  simp only [sum_const, smul_eq_mul, mul_one, card_univ, cube_card] at eq total
  rw [← eq, show 2 ^ b = 2 ^ (b-1) * 2 by rw [← pow_succ, Nat.sub_add_cancel hb]] at total
  omega

private def hit {α : Type} [DecidableEq α] (s : Finset α) (x : α) : ℝ := if x ∈ s then 1 else 0

private theorem hits {α : Type} [DecidableEq α] [Fintype α] (s : Finset α) :
    (∑ x, hit s x) = s.card := by
  simp [hit, sum_ite_mem]

def prob (c : Bool) (A : Finset (Cube b)) : ℝ :=
  ((side b c ∩ A).card : ℝ) / (side b c).card

/-- For a crossing from an accepted vertex outside the exceptional set T,
    the flipped coordinate occurs in at least one endpoint's stopped reads. -/
def Covers (A T : Finset (Cube b)) (reads : Cube b → Finset (Fin b)) : Prop :=
  ∀ x ∈ A, x ∉ T → ∀ i, flip i x ∉ A → i ∈ reads x ∨ i ∈ reads (flip i x)

/-- Each physical read pays once: fix a direction, transport the far endpoint
    by the corresponding involution, then sum over directions. -/
theorem charge (A T : Finset (Cube b)) (reads : Cube b → Finset (Fin b))
    (cover : Covers A T reads) (c : Bool) :
    (b : ℝ) * ((side b c ∩ A).card : ℝ) ≤
      b * ((side b (!c) ∩ A).card : ℝ) + b * (T.card : ℝ) + ∑ x, ((reads x).card : ℝ) := by
  have one (i : Fin b) : ((side b c ∩ A).card : ℝ) ≤
      ((side b (!c) ∩ A).card : ℝ) + T.card + ∑ x, hit (reads x) i := by
    have point (x : Cube b) : hit A x ≤ hit A (flip i x) + hit T x +
        (hit (reads x) i + hit (reads (flip i x)) i) := by
      unfold hit
      split_ifs <;> first | norm_num1; done | exfalso; grind [Covers]
    have h := sum_le_sum (s := side b c) fun x _ => point x
    simp only [sum_add_distrib, pair_sum i c (hit A),
      pair_sum i c (fun x => hit (reads x) i), both c (fun x => hit (reads x) i)] at h
    have count (s : Finset (Cube b)) : (∑ x ∈ side b c, hit s x) = (↑(side b c ∩ s).card : ℝ) := by
      simp [hit, sum_ite_mem]
    rw [count, count] at h
    refine h.trans (add_le_add (add_le_add ?_ ?_) le_rfl)
    · simp [hit, sum_ite_mem]
    · exact_mod_cast card_le_card (inter_subset_right (s₁ := side b c) (s₂ := T))
  have total := sum_le_sum (s := univ) fun i _ => one i
  rw [sum_add_distrib, sum_comm] at total
  simpa [hits, mul_add] using total

/-- Two-sided bias with the tail and stopped cost measured over the whole cube. -/
theorem bias (hb : 0 < b) (A T : Finset (Cube b)) (reads : Cube b → Finset (Fin b))
    (cover : Covers A T reads) (t u : ℝ) (tail : (T.card : ℝ) ≤ 2 ^ b * t)
    (cost : (∑ x, ((reads x).card : ℝ)) ≤ 2 ^ b * u) :
    |prob false A - prob true A| ≤ 2*t + 2*u/b := by
  have hp : (0 : ℝ) < b := by exact_mod_cast hb
  have two : (2 : ℝ) ^ b = 2 ^ (b-1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hb]
  have dir (c : Bool) : prob c A - prob (!c) A ≤ 2*t + 2*u/b := by
    have h := (charge A T reads cover c).trans
      (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left tail hp.le)) cost)
    rw [two] at h
    simp only [prob, side_card hb, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
    linarith
  exact abs_sub_le_iff.mpr ⟨dir false, dir true⟩

/-- An expanded row decision tree, with one node per physical bit test.
    A repeated test need not be charged a second time. -/
inductive Row (b : ℕ) where
  | leaf (v : Bool)
  | test (j : Fin b) (next : Bool → Row b)

def run (x : Cube b) : Row b → Bool × Finset (Fin b)
  | .leaf v => (v, ∅)
  | .test j next =>
    let r := run x (next (x j))
    (r.1, insert j r.2)

theorem replay (x : Cube b) (i : Fin b) (r : Row b) (h : i ∉ (run x r).2) :
    run (flip i x) r = run x r := by
  induction r with
  | leaf => rfl
  | test j next ih =>
    simp only [run, mem_insert, not_or] at h
    have hj : flip i x j = x j := ite_eq_right (Ne.symm h.1)
    simp only [run, hj, ih _ h.2]

/-- At most one answer can have conditional probability strictly above half.
    The choice may depend on the row and the inspected pins, not on skipped claims. -/
abbrev Predictor (b : ℕ) := Row b → (Fin b → Option Bool) → Option Bool

def pins (x : Cube b) (s : Finset (Fin b)) (j : Fin b) : Option Bool :=
  if j ∈ s then some (x j) else none

def step (P : Predictor b) (x : Cube b) (s : Finset (Fin b)) (r : Row b) :=
  if P r (pins x s) = some (run x r).1 then s else s ∪ (run x r).2

/-- Even if just one endpoint evaluates, missing the differing bit forces equal
    answers; with equal answers the two skip decisions and read sets coincide. -/
theorem step_sync (P : Predictor b) (x : Cube b) (i : Fin b) (s : Finset (Fin b))
    (r : Row b) (hx : i ∉ step P x s r) (hy : i ∉ step P (flip i x) s r) :
    (run x r).1 = (run (flip i x) r).1 ∧ step P x s r = step P (flip i x) s r := by
  have hi : i ∉ s := by unfold step at hx; split at hx <;> grind
  have hp : pins (flip i x) s = pins x s := by
    funext j
    by_cases hj : j = i <;> simp [pins, flip, hj, hi]
  unfold step at hx hy ⊢
  rw [hp] at hy ⊢
  by_cases hs : P r (pins x s) = some (run x r).1
  · by_cases ht : P r (pins x s) = some (run (flip i x) r).1
    · exact ⟨Option.some.inj (hs.symm.trans ht), by rw [ite_eq_left hs, ite_eq_left ht]⟩
    · rw [ite_eq_right ht] at hy
      have e := replay (flip i x) i r (fun h => hy (mem_union_right _ h))
      rw [flip_twice] at e
      rw [e]
      exact ⟨rfl, rfl⟩
  · rw [ite_eq_right hs] at hx
    rw [replay x i r (fun h => hx (mem_union_right _ h))]
    exact ⟨rfl, rfl⟩

def output (rs : List (Row b)) (x : Cube b) := rs.map fun r => (run x r).1

/-- The cutoff is checked between rows only. -/
def scan (P : Predictor b) (a : ℝ) (x : Cube b) :
    List (Row b) → Finset (Fin b) → Finset (Fin b)
  | [], s => s
  | r :: rs, s => if (s.card : ℝ) < a then scan P a x rs (step P x s r) else s

theorem scan_extends (P : Predictor b) (a : ℝ) (x : Cube b) (rs : List (Row b))
    (s : Finset (Fin b)) : s ⊆ scan P a x rs s := by
  induction rs generalizing s with
  | nil => exact Subset.rfl
  | cons r rs ih =>
    rw [scan]
    split
    · apply Subset.trans _ (ih _)
      unfold step
      split
      · exact Subset.rfl
      · exact subset_union_left
    · exact Subset.rfl

theorem synchronized (P : Predictor b) (a : ℝ) (x : Cube b) (i : Fin b)
    (rs : List (Row b)) (s : Finset (Fin b))
    (low : ((scan P a x rs s).card : ℝ) < a)
    (hx : i ∉ scan P a x rs s) (hy : i ∉ scan P a (flip i x) rs s) :
    output rs x = output rs (flip i x) := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih =>
    have lt : (s.card : ℝ) < a := lt_of_le_of_lt
      (Nat.cast_le.mpr (card_le_card (scan_extends P a x (r :: rs) s))) low
    simp only [scan, ite_eq_left lt] at low hx hy
    obtain ⟨v, e⟩ := step_sync P x i s r
      (fun h => hx (scan_extends P a x rs _ h))
      (fun h => hy (scan_extends P a (flip i x) rs _ h))
    rw [← e] at hy
    exact congrArg₂ List.cons v (ih _ low hx hy)

/-- Overshoot is bounded by the largest from-scratch path on this very input. -/
def width (rs : List (Row b)) (x : Cube b) := rs.toFinset.sup fun r => (run x r).2.card

theorem scan_cost (P : Predictor b) (a : ℝ) (x : Cube b) (rs : List (Row b))
    (s : Finset (Fin b)) (w : ℕ) (hw : ∀ r ∈ rs, (run x r).2.card ≤ w)
    (hs : (s.card : ℝ) ≤ a + w) : ((scan P a x rs s).card : ℝ) ≤ a + w := by
  induction rs generalizing s with
  | nil => exact hs
  | cons r rs ih =>
    rw [scan]
    split
    · rename_i lt
      apply ih _ (fun t ht => hw t (List.mem_cons_of_mem _ ht))
      unfold step
      split
      · exact hs
      · have c := (card_union_le s (run x r).2).trans
          (Nat.add_le_add_left (hw r (by simp)) _)
        exact le_trans (by exact_mod_cast c : ((s ∪ (run x r).2).card : ℝ) ≤ s.card + (w : ℝ))
          (add_le_add lt.le le_rfl)
    · exact hs

def accepted (rs : List (Row b)) (S : Finset (List Bool)) :=
  univ.filter fun x => output rs x ∈ S

def exceptional (rs : List (Row b)) (S : Finset (List Bool)) (P : Predictor b) (a : ℝ) :=
  (accepted rs S).filter fun x => a ≤ ((scan P a x rs ∅).card : ℝ)

theorem scan_covers (rs : List (Row b)) (S : Finset (List Bool)) (P : Predictor b) (a : ℝ) :
    Covers (accepted rs S) (exceptional rs S P a) (fun x => scan P a x rs ∅) := by
  intro x hx hlow i hy
  by_contra! miss
  have low := lt_of_not_ge fun h => hlow (mem_filter.mpr ⟨hx, h⟩)
  have e := synchronized P a x i rs ∅ low miss.1 miss.2
  exact hy (mem_filter.mpr ⟨mem_univ _, e ▸ (mem_filter.mp hx).2⟩)

/-- Full (unstopped) path of the procedure supplied the actual output. -/
def full (P : Predictor b) (x : Cube b) (rs : List (Row b)) (s : Finset (Fin b)) :=
  rs.foldl (step P x) s

theorem scan_subset (P : Predictor b) (a : ℝ) (x : Cube b) (rs : List (Row b))
    (s : Finset (Fin b)) : scan P a x rs s ⊆ full P x rs s := by
  induction rs generalizing s with
  | nil => exact Subset.rfl
  | cons r rs ih =>
    rw [scan]
    change _ ⊆ full P x rs (step P x s r)
    split
    · exact ih _
    · refine Subset.trans ?_ ((scan_extends P a x rs _).trans (ih _))
      unfold step
      split
      · exact Subset.rfl
      · exact subset_union_left

def meanWidth (rs : List (Row b)) : ℝ := (∑ x, (width rs x : ℝ)) / 2 ^ b

/-- Theorem 12 before optimizing the cutoff. The only tail input is per proposed
    string, for the full count, normalized by the size of the entire cube. -/
theorem query_bias (hb : 0 < b) (rs : List (Row b)) (S : Finset (List Bool))
    (P : Predictor b) (a : ℝ) (ha : 0 < a) (p : ℕ) (_hp : 0 < p)
    (tail : ∀ y ∈ S, (#{x | output rs x = y ∧ a ≤ ((full P x rs ∅).card : ℝ)} : ℝ)
      ≤ 2 ^ b * (2 : ℝ) ^ (-a / (8*p))) :
    |prob false (accepted rs S) - prob true (accepted rs S)| ≤
      2*S.card * (2 : ℝ) ^ (-a / (8*p)) + 2*(a + meanWidth rs)/b := by
  let F (y : List Bool) := univ.filter fun x => output rs x = y ∧ a ≤ ((full P x rs ∅).card : ℝ)
  have sub : exceptional rs S P a ⊆ S.biUnion F := by
    intro x hx
    obtain ⟨h, le⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨output rs x, (mem_filter.mp h).2, mem_filter.mpr
      ⟨mem_univ _, rfl, le.trans (Nat.cast_le.mpr (card_le_card (scan_subset P a x rs ∅)))⟩⟩
  rw [mul_assoc 2 (S.card : ℝ)]
  apply bias hb _ _ _ (scan_covers rs S P a)
  · calc
      _ ≤ ∑ y ∈ S, ((F y).card : ℝ) := by
        exact_mod_cast (card_le_card sub).trans card_biUnion_le
      _ ≤ ∑ _y ∈ S, 2 ^ b * (2 : ℝ) ^ (-a / (8*p)) := sum_le_sum tail
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
  · calc
      _ ≤ ∑ x, (a + (width rs x : ℝ)) := by
        apply sum_le_sum
        intro x _
        apply scan_cost
        · exact fun r hr => le_sup (f := fun t => (run x t).2.card) (List.mem_toFinset.mpr hr)
        · simp only [card_empty, Nat.cast_zero]
          positivity
      _ = _ := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, cube_card, meanWidth]
        push_cast
        field_simp

#check side_card
#check synchronized
#check charge
#print axioms charge
#check query_bias
#print axioms synchronized
#print axioms query_bias
#check bias
#print axioms side_card
#print axioms bias
end Multi.ParityEdges
