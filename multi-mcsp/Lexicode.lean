module

public import Codes

@[expose] public section
namespace Multi.Lexicode
noncomputable section
open scoped Classical

/-- The integer-order greedy scan for permitted XOR differences `P`. Restricting
it to a word width just truncates the scan; no later decisions affect a word. -/
def chosen (P : ℕ → Prop) (x : ℕ) : Prop :=
  ∀ y, y < x → chosen P y → P (x ^^^ y)
termination_by x

variable {P : ℕ → Prop} {n k x y : ℕ} {f : ℕ → ℕ}

theorem chosen_iff : chosen P x ↔ ∀ y, y < x → chosen P y → P (x ^^^ y) := by
  rw [chosen]

theorem chosen_zero (P : ℕ → Prop) : chosen P 0 :=
  chosen_iff.mpr fun _ h => (Nat.not_lt_zero _ h).elim

/-- The greedy rule specifies a unique family, without any condition on `P 0`. -/
theorem existsUnique_scan (P : ℕ → Prop) :
    ∃! C : ℕ → Prop, ∀ x, C x ↔ ∀ y < x, C y → P (x ^^^ y) := by
  refine ⟨chosen P, fun _ => chosen_iff, ?_⟩
  intro C hC
  funext x
  apply propext
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    rw [hC x, chosen_iff]
    exact ⟨fun h y hy cy => h y hy ((ih y hy).mpr cy),
      fun h y hy cy => h y hy ((ih y hy).mp cy)⟩

/-- The full scan of `n`-bit words, listed without gaps by `k`-bit ranks. -/
structure Sorted (P : ℕ → Prop) (n k : ℕ) (f : ℕ → ℕ) : Prop where
  strict : StrictMonoOn f (Set.Iio (2 ^ k))
  linear : ∀ i j, i < 2 ^ k → j < 2 ^ k → f (i ^^^ j) = f i ^^^ f j
  image : ∀ x, x < 2 ^ n ∧ chosen P x ↔ ∃ i < 2 ^ k, f i = x

private theorem Sorted.word (s : Sorted P n k f) (hi : x < 2 ^ k) :
    f x < 2 ^ n ∧ chosen P (f x) := (s.image _).mpr ⟨x, hi, rfl⟩

private theorem Sorted.closed (s : Sorted P n k f) (hx : x < 2 ^ n) (cx : chosen P x)
    (hy : y < 2 ^ n) (cy : chosen P y) : chosen P (x ^^^ y) := by
  obtain ⟨i, hi, rfl⟩ := (s.image _).mp ⟨hx, cx⟩
  obtain ⟨j, hj, rfl⟩ := (s.image _).mp ⟨hy, cy⟩
  rw [← s.linear i j hi hj]
  exact (s.word (Nat.xor_lt_two_pow hi hj)).2

private theorem cancel (a b : ℕ) : a ^^^ (a ^^^ b) = b := by
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

private theorem pair (a b c : ℕ) : (a ^^^ b) ^^^ (a ^^^ c) = b ^^^ c := by
  rw [Nat.xor_comm a b, Nat.xor_assoc, cancel]

/-- Translating an increasing pair preserves its order if the translating
word has a zero at the leading differing bit. Halving discards lower bits. -/
private theorem xor_order {a b : ℕ} (hab : a < b) (hx : x ≤ x ^^^ (a ^^^ b)) :
    x ^^^ a < x ^^^ b := by
  induction b using Nat.strong_induction_on generalizing a x with
  | ind b ih =>
    by_cases h : a / 2 < b / 2
    · have he := Nat.div_le_div_right (c := 2) hx
      rw [Nat.xor_div_two, Nat.xor_div_two] at he
      apply Nat.lt_of_div_lt_div (c := 2)
      rw [Nat.xor_div_two, Nat.xor_div_two]
      exact ih _ (by omega) h he
    · have he : a / 2 = b / 2 := by omega
      have ha : a % 2 ≠ 1 := by omega
      have hb : b % 2 = 1 := by omega
      have hd : (x ^^^ (a ^^^ b)) / 2 = x / 2 := by simp [Nat.xor_div_two, he]
      have hx0 : x % 2 ≠ 1 := by
        intro h1
        have : (x ^^^ (a ^^^ b)) % 2 ≠ 1 := by simp [h1, ha, hb]
        omega
      have hl : (x ^^^ a) % 2 ≠ 1 := by simp [hx0, ha]
      have hr : (x ^^^ b) % 2 = 1 := by simp [hx0, hb]
      have : (x ^^^ a) / 2 = (x ^^^ b) / 2 := by rw [Nat.xor_div_two, Nat.xor_div_two, he]
      omega

private def High (n x : ℕ) : Prop := x / 2 ^ n = 1

private theorem high_iff : High n x ↔ 2 ^ n ≤ x ∧ x < 2 ^ (n + 1) := by
  rw [pow_succ']
  have hp : 0 < 2 ^ n := by positivity
  constructor
  · intro hx
    exact ⟨by simpa only [one_mul] using (Nat.le_div_iff_mul_le hp).mp (le_of_eq hx.symm),
      (Nat.div_lt_iff_lt_mul hp).mp (show x / 2 ^ n < 2 by rw [show x / 2 ^ n = 1 from hx]; decide)⟩
  · rintro ⟨hl, hu⟩
    exact Nat.div_eq_of_lt_le (by simpa using hl) hu

private theorem High.low (hx : High n x) (hy : y < 2 ^ n) : High n (x ^^^ y) := by
  unfold High at *
  rw [Nat.xor_div_two_pow, hx, Nat.div_eq_of_lt hy, Nat.xor_zero]

private theorem High.high (hx : High n x) (hy : High n y) : x ^^^ y < 2 ^ n := by
  unfold High at *
  apply (Nat.div_eq_zero_iff.mp _).resolve_left (by positivity)
  rw [Nat.xor_div_two_pow, hx, hy, Nat.xor_self]

private def Admissible (P : ℕ → Prop) (n x : ℕ) : Prop :=
  High n x ∧ ∀ v, v < 2 ^ n → chosen P v → P (x ^^^ v)

private theorem admissible (hy : High n y) (cy : chosen P y) : Admissible P n y :=
  ⟨hy, fun v hv => chosen_iff.mp cy v (hv.trans_le (high_iff.mp hy).1)⟩

private theorem translate (s : Sorted P n k f) (hx : Admissible P n x)
    (hy : y < 2 ^ n) (cy : chosen P y) : Admissible P n (x ^^^ y) := by
  refine ⟨hx.1.low hy, ?_⟩
  intro v hv cv
  rw [Nat.xor_assoc]
  exact hx.2 _ (Nat.xor_lt_two_pow hy hv) (s.closed hy cy hv cv)

/-- If `x` is first admissible against the lower half, the scan selects
exactly its translate of the lower code, in the upper half. -/
private theorem coset (s : Sorted P n k f) (hx : Admissible P n x)
    (first : ∀ z, Admissible P n z → x ≤ z) (hy : High n y) :
    chosen P y ↔ chosen P (x ^^^ y) := by
  induction y using Nat.strong_induction_on with
  | ind y ih =>
    have hd := hx.1.high hy
    constructor
    · intro cy
      by_contra h
      rw [chosen_iff] at h
      push Not at h
      obtain ⟨v, hv, cv, bad⟩ := h
      have hl := hv.trans hd
      have hmin : x ≤ x ^^^ (v ^^^ (x ^^^ y)) := by
        rw [Nat.xor_comm v, ← Nat.xor_assoc, cancel]
        exact first _ (translate s (admissible hy cy) hl cv)
      have hbefore := xor_order hv hmin
      rw [cancel] at hbefore
      have c : chosen P (x ^^^ v) := (ih _ hbefore (hx.1.low hl)).mpr (by rwa [cancel])
      apply bad
      rw [Nat.xor_comm x y, Nat.xor_assoc]
      exact chosen_iff.mp cy _ hbefore c
    · intro cd
      have ay := translate s hx hd cd
      rw [cancel] at ay
      apply chosen_iff.mpr
      intro z hz cz
      by_cases hl : z < 2 ^ n
      · exact ay.2 _ hl cz
      have hu : High n z := high_iff.mpr ⟨le_of_not_gt hl, hz.trans (high_iff.mp hy).2⟩
      have c := s.closed hd cd (hx.1.high hu) ((ih z hz hu).mp cz)
      rw [pair] at c
      have hn : 0 < y ^^^ z := by
        by_contra! h
        have he : y ^^^ z = 0 := by omega
        have hh := cancel y z
        rw [he, Nat.xor_zero] at hh
        omega
      simpa only [Nat.xor_zero] using chosen_iff.mp c 0 hn (chosen_zero P)

private theorem pivot (k : ℕ) : High k (2 ^ k) := Nat.div_self (by positivity)

private theorem split_rank (hi : x < 2 ^ (k + 1)) :
    x < 2 ^ k ∨ ∃ i < 2 ^ k, x = 2 ^ k ^^^ i := by
  by_cases hl : x < 2 ^ k
  · exact Or.inl hl
  exact Or.inr ⟨_, (pivot k).high (high_iff.mpr ⟨le_of_not_gt hl, hi⟩), (cancel _ _).symm⟩

private def extend (k x : ℕ) (f : ℕ → ℕ) (i : ℕ) :=
  if i < 2 ^ k then f i else x ^^^ f (2 ^ k ^^^ i)

private theorem extend_low {i : ℕ} (hi : i < 2 ^ k) : extend k x f i = f i := ite_eq_left hi

private theorem extend_high {i : ℕ} (hi : i < 2 ^ k) :
    extend k x f (2 ^ k ^^^ i) = x ^^^ f i := by
  rw [extend, ite_eq_right (not_lt.mpr (high_iff.mp ((pivot k).low hi)).1), cancel]

private theorem extend_sorted (s : Sorted P n k f) (hx : Admissible P n x)
    (first : ∀ z, Admissible P n z → x ≤ z) : Sorted P (n + 1) (k + 1) (extend k x f) := by
  have upper : ∀ i, i < 2 ^ k → High n (x ^^^ f i) := fun _ hi => hx.1.low (s.word hi).1
  constructor
  · intro i hi j hj hij
    rcases split_rank hi with hi | ⟨a, ha, rfl⟩ <;> rcases split_rank hj with hj | ⟨b, hb, rfl⟩
    · rw [extend_low hi, extend_low hj]
      exact s.strict hi hj hij
    · rw [extend_low hi, extend_high hb]
      exact (s.word hi).1.trans_le (high_iff.mp (upper _ hb)).1
    · exact False.elim ((not_lt.mpr (high_iff.mp ((pivot k).low ha)).1) (hij.trans hj))
    · rw [extend_high ha, extend_high hb]
      have hab : a < b := by
        have hl := xor_order hij (x := 2 ^ k) (by
          rw [pair]
          exact (high_iff.mp ((pivot k).low (Nat.xor_lt_two_pow ha hb))).1)
        rwa [cancel, cancel] at hl
      apply xor_order (s.strict ha hb hab)
      exact first _ (translate s hx (Nat.xor_lt_two_pow (s.word ha).1 (s.word hb).1)
        (s.closed (s.word ha).1 (s.word ha).2 (s.word hb).1 (s.word hb).2))
  · intro i j hi hj
    rcases split_rank hi with hi | ⟨a, ha, rfl⟩ <;> rcases split_rank hj with hj | ⟨b, hb, rfl⟩
    · rw [extend_low hi, extend_low hj, extend_low (Nat.xor_lt_two_pow hi hj), s.linear _ _ hi hj]
    · rw [Nat.xor_comm i, Nat.xor_assoc, extend_high (Nat.xor_lt_two_pow hb hi),
        extend_low hi, extend_high hb, s.linear _ _ hb hi, ← Nat.xor_assoc, Nat.xor_comm (f i)]
    · rw [Nat.xor_assoc, extend_high (Nat.xor_lt_two_pow ha hj), extend_high ha,
        extend_low hj, s.linear _ _ ha hj, Nat.xor_assoc]
    · rw [pair, extend_low (Nat.xor_lt_two_pow ha hb), extend_high ha, extend_high hb,
        pair, s.linear _ _ ha hb]
  · intro y
    have grow : ∀ a, a < 2 ^ k → a < 2 ^ (k + 1) := by
      rw [pow_succ]
      intro a ha
      omega
    constructor
    · rintro ⟨hy, cy⟩
      by_cases hl : y < 2 ^ n
      · obtain ⟨i, hi, rfl⟩ := (s.image y).mp ⟨hl, cy⟩
        exact ⟨i, grow _ hi, extend_low hi⟩
      have hu := high_iff.mpr ⟨le_of_not_gt hl, hy⟩
      obtain ⟨i, hi, he⟩ := (s.image _).mp ⟨hx.1.high hu, (coset s hx first hu).mp cy⟩
      refine ⟨_, (high_iff.mp ((pivot k).low hi)).2, ?_⟩
      rw [extend_high hi, he, cancel]
    · rintro ⟨i, hi, rfl⟩
      rcases split_rank hi with hi | ⟨a, ha, rfl⟩
      · rw [extend_low hi, pow_succ]
        exact ⟨by have := (s.word hi).1; omega, (s.word hi).2⟩
      · rw [extend_high ha]
        refine ⟨(high_iff.mp (upper _ ha)).2, (coset s hx first (upper _ ha)).mpr ?_⟩
        rw [cancel]
        exact (s.word ha).2

/-- For arbitrary permitted differences the full greedy code has power-of-two
size, and the word at each binary rank is an XOR-linear function of the rank. -/
theorem sorted_linear (P : ℕ → Prop) (n : ℕ) : ∃ k ≤ n, ∃ f, Sorted P n k f := by
  induction n with
  | zero =>
    refine ⟨0, le_rfl, id, strictMono_id.strictMonoOn _, fun _ _ _ _ => rfl, ?_⟩
    intro x
    simp only [pow_zero, Nat.lt_one_iff, id_eq, exists_eq_left]
    exact ⟨fun h => h.1.symm, by rintro rfl; exact ⟨rfl, chosen_zero P⟩⟩
  | succ n ih =>
    obtain ⟨k, hk, f, s⟩ := ih
    by_cases h : ∃ x, Admissible P n x
    · exact ⟨k + 1, Nat.succ_le_succ hk, _, extend_sorted s (Nat.find_spec h)
        (fun _ hz => Nat.find_min' h hz)⟩
    refine ⟨k, Nat.le_succ_of_le hk, f, s.strict, s.linear, ?_⟩
    intro y
    rw [← s.image]
    constructor
    · rintro ⟨hy, cy⟩
      refine ⟨?_, cy⟩
      by_contra! hl
      exact h ⟨y, admissible (high_iff.mpr ⟨hl, hy⟩) cy⟩
    · rintro ⟨hy, cy⟩
      rw [pow_succ]
      exact ⟨by omega, cy⟩

/-- Closure of the actual scan. For a fixed width the XOR also fits that
width by `Nat.xor_lt_two_pow`. -/
theorem chosen_xor (hx : chosen P x) (hy : chosen P y) : chosen P (x ^^^ y) := by
  obtain ⟨_, _, _, s⟩ := sorted_linear P (max x y)
  exact s.closed ((le_max_left x y).trans_lt Nat.lt_two_pow_self) hx
    ((le_max_right x y).trans_lt Nat.lt_two_pow_self) hy

#check chosen_iff
#check existsUnique_scan
#check chosen_xor
#check sorted_linear
#check Sorted.strict
#check Sorted.linear
#check Sorted.image
#print axioms chosen_iff
#print axioms existsUnique_scan
#print axioms chosen_xor
#print axioms sorted_linear

end
end Multi.Lexicode
