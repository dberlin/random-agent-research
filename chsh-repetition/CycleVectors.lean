module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Ring.Fin
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section
namespace CHSH

abbrev Coord := Bool × Fin 8

/-- The table `i` contains vertices `i` and `i + 2`. -/
def vertex (i : Fin 8) (r : Bool) : Fin 8 := i + if r then 2 else 0

def opposite (i j : Fin 8) : Prop := j - i = 1 ∨ j - i = 3 ∨ j - i = 5 ∨ j - i = 7

def cyclePayoff (z : ℝ) (i j : Fin 8) (r s : Bool) : ℝ :=
  if vertex i r + 1 = vertex j s ∨ vertex j s + 1 = vertex i r then 1 else z

/-- A common nonnegative factorization for all eight local response tables. -/
structure CycleCertificate (μ z : ℝ) (F : Fin 8 → Bool → Coord → ℝ) : Prop where
  nonneg : ∀ i r c, 0 ≤ F i r c
  gram : ∀ i r s, (∑ c, F i r c * F i s c) = if r = s then μ else 0
  cross : ∀ i j, opposite i j → ∀ r s, cyclePayoff z i j r s ≤ ∑ c, F i r c * F j s c

noncomputable section

/-- Each position records the live entry and the exponent of its amplitude.
`false` selects U = 00001111; `true` selects V = 00100111. -/
def rotationWord : Bool → Fin 8 → Bool × ℕ
  | false => ![(false, 0), (false, 1), (false, 2), (false, 3),
               (true, 3), (true, 2), (true, 1), (true, 0)]
  | true => ![(false, 0), (false, 1), (true, 1), (false, 1),
              (false, 2), (true, 2), (true, 1), (true, 0)]

def entry (q : ℝ) (b r : Bool) (k : Fin 8) :=
  if (rotationWord b k).1 = r then q ^ (rotationWord b k).2 else 0

private def corr (q : ℝ) (b : Bool) (d : Fin 8) (r s : Bool) :=
  ∑ k, entry q b r k * entry q b s (k + d)

private lemma word_pow (q : ℝ) (b : Bool) (k : Fin 8) :
    q ^ (rotationWord b k).2 =
      if (rotationWord b k).2 = 0 then 1 else
      if (rotationWord b k).2 = 1 then q else
      if (rotationWord b k).2 = 2 then q ^ 2 else q ^ 3 := by
  have values : ∀ b k, (rotationWord b k).2 = 0 ∨ (rotationWord b k).2 = 1 ∨
      (rotationWord b k).2 = 2 ∨ (rotationWord b k).2 = 3 := by decide
  rcases values b k with h | h | h | h <;> simp [h]

private lemma sum_eight (f : Fin 8 → ℝ) :
    ∑ i, f i = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + f 7)))))) := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  rfl

private lemma corr_zero (q : ℝ) (b r s : Bool) :
    corr q b 0 r s = if r = s then
      (if b then (1 + q ^ 2) ^ 2 else 1 + q ^ 2 + q ^ 4 + q ^ 6) else 0 := by
  cases b <;> cases r <;> cases s <;>
    simp (config := { decide := true }) only [corr, sum_eight, entry, word_pow, ↓reduceIte] <;>
    ring

private lemma corr_one (q : ℝ) (b r s : Bool) :
    corr q b 1 r s =
      if r = s then (if b then q + q ^ 3 else q + q ^ 3 + q ^ 5)
      else if r then (if b then 1 + q ^ 2 else 1)
      else (if b then q ^ 2 + q ^ 4 else q ^ 6) := by
  cases b <;> cases r <;> cases s <;>
    simp (config := { decide := true }) only [corr, sum_eight, entry, word_pow, ↓reduceIte] <;>
    ring

private lemma corr_three (q : ℝ) (b r s : Bool) :
    corr q b 3 r s =
      if r = s then (if b then q + q ^ 3 else q ^ 3)
      else if b then 2 * q ^ 2
      else if r then 3 * q ^ 2 else 3 * q ^ 4 := by
  cases b <;> cases r <;> cases s <;>
    simp (config := { decide := true }) only [corr, sum_eight, entry, word_pow, ↓reduceIte] <;>
    ring

def t (q : ℝ) := (1 - q) / (q ^ 3 + q ^ 5)
def u (q : ℝ) := (1 - t q) / (1 + q ^ 2)
def weight (q : ℝ) (b : Bool) := if b then u q else t q

/-- Two blocks in the same 16-dimensional space for every table, one coordinate per rotation. -/
def cycleVectors (q : ℝ) (i : Fin 8) (r : Bool) (c : Coord) :=
  √(weight q c.1) * entry q c.1 r (i + c.2)

private lemma block_product (q : ℝ) (b : Bool) (hw : 0 ≤ weight q b)
    (i d : Fin 8) (r s : Bool) :
    ∑ k, cycleVectors q i r (b, k) * cycleVectors q (i + d) s (b, k) =
      weight q b * corr q b d r s := by
  unfold corr
  rw [← Equiv.sum_comp (Equiv.addLeft i) (fun k => entry q b r k * entry q b s (k + d)),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  change (√(weight q b) * entry q b r (i + k)) *
      (√(weight q b) * entry q b s (i + d + k)) =
    weight q b * (entry q b r (i + k) * entry q b s (i + k + d))
  rw [add_right_comm i d k, mul_mul_mul_comm, Real.mul_self_sqrt hw]

private lemma product (q : ℝ) (ht : 0 ≤ t q) (hu : 0 ≤ u q)
    (i d : Fin 8) (r s : Bool) :
    ∑ c, cycleVectors q i r c * cycleVectors q (i + d) s c =
      t q * corr q false d r s + u q * corr q true d r s := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, block_product q true hu,
    block_product q false ht, add_comm]
  rfl

private lemma weight_nonneg {q : ℝ} (hq : 0 < q) (h₁ : q ≤ 1)
    (hstar : 1 ≤ q + q ^ 3 + q ^ 5) : 0 ≤ t q ∧ 0 ≤ u q := by
  have hd : 0 < q ^ 3 + q ^ 5 := by positivity
  have ht : t q ≤ 1 := (div_le_iff₀ hd).2 (by linarith)
  exact ⟨div_nonneg (sub_nonneg.mpr h₁) hd.le, div_nonneg (sub_nonneg.mpr ht) (by positivity)⟩

private lemma diagonal {q : ℝ} (hq : 0 < q) :
    t q * (1 + q ^ 2 + q ^ 4 + q ^ 6) + u q * (1 + q ^ 2) ^ 2 = 1 + q := by
  unfold u t
  field_simp
  ring

private lemma adjacent_loss {q : ℝ} (hq : 0 < q) :
    t q * q ^ 6 + u q * (q ^ 2 + q ^ 4) = 1 + q - 1 / q := by
  unfold u t
  field_simp
  ring

private lemma third_win {q : ℝ} (hq : 0 < q) :
    1 ≤ t q * (3 * q ^ 2) + u q * (2 * q ^ 2) := by
  rw [← sub_nonneg]
  have he : t q * (3 * q ^ 2) + u q * (2 * q ^ 2) - 1 =
      (1 - q) ^ 2 * (1 + 2 * q ^ 2 + q ^ 3) / (q * (1 + q ^ 2) ^ 2) := by
    unfold u t
    field_simp
    ring
  rw [he]
  positivity

private lemma payoff_shift (z : ℝ) (i d : Fin 8) (r s : Bool) :
    cyclePayoff z i (i + d) r s = cyclePayoff z 0 d r s := by
  simp [cyclePayoff, vertex, add_assoc]

private lemma adjacent {q : ℝ} (hq : 0 < q) (ht : 0 ≤ t q) (hu : 0 ≤ u q)
    (i : Fin 8) (r s : Bool) :
    cyclePayoff (1 + q - 1 / q) i (i + 1) r s =
      ∑ c, cycleVectors q i r c * cycleVectors q (i + 1) s c := by
  have hdiag : t q * (q + q ^ 3 + q ^ 5) + u q * (q + q ^ 3) = 1 := by
    unfold u t
    field_simp
    ring
  have hwin : t q * 1 + u q * (1 + q ^ 2) = 1 := by
    unfold u
    field_simp
    ring
  rw [payoff_shift, product q ht hu, corr_one, corr_one]
  cases r <;> cases s <;>
    simp (config := { decide := true }) only [cyclePayoff, ↓reduceIte,
      hdiag, hwin, adjacent_loss hq]

private lemma third {q : ℝ} (hq : 0 < q) (h₁ : q ≤ 1) (ht : 0 ≤ t q) (hu : 0 ≤ u q)
    (i : Fin 8) (r s : Bool) :
    cyclePayoff (1 + q - 1 / q) i (i + 3) r s ≤
      ∑ c, cycleVectors q i r c * cycleVectors q (i + 3) s c := by
  have hpow : ∀ m n : ℕ, m ≤ n → q ^ n ≤ q ^ m :=
    fun _ _ h => pow_le_pow_of_le_one hq.le h₁ h
  have hdiag : 1 + q - 1 / q ≤ t q * q ^ 3 + u q * (q + q ^ 3) := by
    rw [← adjacent_loss hq]
    exact add_le_add (mul_le_mul_of_nonneg_left (hpow 3 6 (by decide)) ht)
      (mul_le_mul_of_nonneg_left (add_le_add (by simpa using hpow 1 2 (by decide))
        (hpow 3 4 (by decide))) hu)
  have hloss : 1 + q - 1 / q ≤ t q * (3 * q ^ 4) + u q * (2 * q ^ 2) := by
    rw [← adjacent_loss hq]
    have h₄ : q ^ 6 ≤ 3 * q ^ 4 := by linarith [hpow 4 6 (by decide), pow_nonneg hq.le 4]
    have h₂ : q ^ 2 + q ^ 4 ≤ 2 * q ^ 2 := by linarith [hpow 2 4 (by decide)]
    exact add_le_add (mul_le_mul_of_nonneg_left h₄ ht) (mul_le_mul_of_nonneg_left h₂ hu)
  rw [payoff_shift, product q ht hu, corr_three, corr_three]
  cases r <;> cases s <;>
    simp (config := { decide := true }) only [cyclePayoff, ↓reduceIte] <;>
    first | exact hdiag | exact hloss | exact third_win hq

private lemma transpose_bound {z : ℝ} {i j : Fin 8} {r s : Bool} {F : Fin 8 → Bool → Coord → ℝ}
    (h : cyclePayoff z j i s r ≤ ∑ c, F j s c * F i r c) :
    cyclePayoff z i j r s ≤ ∑ c, F i r c * F j s c := by
  simpa only [cyclePayoff, or_comm, mul_comm] using h

private lemma cutoff_pos {q : ℝ} (hstar : 1 ≤ q + q ^ 3 + q ^ 5) : 0 < q := by
  by_contra! hq
  have h₃ := mul_nonpos_of_nonpos_of_nonneg hq (sq_nonneg q)
  have h₅ := mul_nonpos_of_nonpos_of_nonneg hq (sq_nonneg (q ^ 2))
  linarith

/-- The sharp two-word certificate, including the endpoints. No table is excluded. -/
theorem highTilt_cycle {q : ℝ} (hstar : 1 ≤ q + q ^ 3 + q ^ 5) (h₁ : q ≤ 1) :
    CycleCertificate (1 + q) (1 + q - 1 / q) (cycleVectors q) := by
  have hq := cutoff_pos hstar
  obtain ⟨ht, hu⟩ := weight_nonneg hq h₁ hstar
  constructor
  · intro i r c
    unfold cycleVectors entry
    split <;> positivity
  · intro i r s
    have h := product q ht hu i 0 r s
    rw [add_zero, corr_zero, corr_zero] at h
    rw [h]
    by_cases hrs : r = s <;> simp [hrs, diagonal hq]
  · intro i j hij r s
    rcases hij with hd | hd | hd | hd
    · rw [show j = i + 1 from (sub_eq_iff_eq_add'.mp hd)]
      exact (adjacent hq ht hu i r s).le
    · rw [show j = i + 3 from (sub_eq_iff_eq_add'.mp hd)]
      exact third hq h₁ ht hu i r s
    · have h : i - j = 3 := by rw [← neg_sub, hd]; decide
      rw [sub_eq_iff_eq_add'.mp h]
      exact transpose_bound (third hq h₁ ht hu j s r)
    · have h : i - j = 1 := by rw [← neg_sub, hd]; decide
      rw [sub_eq_iff_eq_add'.mp h]
      exact transpose_bound (adjacent hq ht hu j s r).le

/-- Answer pairs in ordinary question order; `false` is Alice and `true` Bob.
Vertices around the cycle are A00, B00, A10, B11, A01, B01, A11, B10. -/
def tableIndex : Bool → Bool → Bool → Fin 8
  | false, false, false => 0
  | false, true,  false => 2
  | false, true,  true  => 4
  | false, false, true  => 6
  | true,  false, true  => 1
  | true,  true,  true  => 3
  | true,  true,  false => 5
  | true,  false, false => 7

def slot (i : Fin 8) (x : Bool) : Bool :=
  if i = 2 ∨ i = 3 ∨ i = 6 ∨ i = 7 then !x else x

private lemma slot_eq (i : Fin 8) (x y : Bool) : slot i x = slot i y ↔ x = y := by
  unfold slot
  split <;> simp

private lemma different_shores : ∀ a b c d : Bool,
    opposite (tableIndex false a b) (tableIndex true c d) := by
  unfold opposite
  decide

private lemma wins : ∀ a b c d x y : Bool,
    let i := tableIndex false a b
    let j := tableIndex true c d
    let v := vertex i (slot i x)
    let w := vertex j (slot j y)
    (v + 1 = w ∨ w + 1 = v) ↔
      ((if x then b else a) ^^ (if y then d else c)) = (x && y) := by
  decide

/-- Reindex the two columns of each table by the actual local question. -/
def questionVectors (F : Fin 8 → Bool → Coord → ℝ)
    (bob : Bool) (a : Bool → Bool) (x : Bool) : Coord → ℝ :=
  let i := tableIndex bob (a false) (a true)
  F i (slot i x)

/-- Residual-induction interface. `a` and `b` are arbitrary response functions of the
local question after fixing each player's own remaining questions. -/
structure QuestionCertificate (μ z : ℝ) (P : Bool → (Bool → Bool) → Bool → Coord → ℝ) : Prop where
  nonneg : ∀ bob a x c, 0 ≤ P bob a x c
  gram : ∀ bob a x y, (∑ c, P bob a x c * P bob a y c) = if x = y then μ else 0
  cross : ∀ a b x y, (if (a x ^^ b y) = (x && y) then 1 else z) ≤
    ∑ c, P false a x c * P true b y c

theorem CycleCertificate.toQuestions {μ z : ℝ} {F : Fin 8 → Bool → Coord → ℝ}
    (h : CycleCertificate μ z F) : QuestionCertificate μ z (questionVectors F) := by
  constructor
  · exact fun _ _ _ _ => h.nonneg _ _ _
  · intro bob a x y
    simp only [questionVectors, h.gram, slot_eq]
  · intro a b x y
    let i := tableIndex false (a false) (a true)
    let j := tableIndex true (b false) (b true)
    have hcross := h.cross i j (different_shores _ _ _ _) (slot i x) (slot j y)
    have hw : (vertex i (slot i x) + 1 = vertex j (slot j y) ∨
        vertex j (slot j y) + 1 = vertex i (slot i x)) ↔ (a x ^^ b y) = (x && y) := by
      cases x <;> cases y <;> exact wins (a false) (a true) (b false) (b true) _ _
    simp only [cyclePayoff, hw] at hcross
    exact hcross

/-- The same certificate directly on ordinary CHSH response functions. -/
theorem highTilt_local {q : ℝ} (hstar : 1 ≤ q + q ^ 3 + q ^ 5) (h₁ : q ≤ 1) :
    QuestionCertificate (1 + q) (1 + q - 1 / q) (questionVectors (cycleVectors q)) :=
  (highTilt_cycle hstar h₁).toQuestions

end

end CHSH
