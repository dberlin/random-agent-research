import CommonMask

/-! A compatible line at the sharp outside-energy fraction. A mask reads one
selector parity and, when enabled, the conjunction of two bits of one triple. -/
namespace AffineCoverRank.SharpMask
open Finset Function
open CommonMask (Digit Word character)
open scoped Classical
noncomputable section

abbrev Pair := Fin 4
abbrev Choice := Fin 3

/-- The two physical points where both selected bits are one. -/
def corner : Choice → Digit := ![3,5,6]

def test (r q : Choice) (b : Bool) (t : Digit) (y : Pair) : ℕ :=
  if (character (q.succ.castLE (by decide)) (y.castLE (by decide)) = 1) ↔
      (b = false ∨ (t ≠ corner r ∧ t ≠ 7)) then 1 else 0

set_option maxHeartbeats 1800000 in
/-- A conditional parity and its flip are both balanced. The minimum is six
of eighteen over each fixed triple, attained at t = 0 and nonzero y. -/
theorem coverage : (∀ r q b t, ∑ y, test r q b t y = 2) ∧
    (∀ t y, 6 ≤ ∑ r, ∑ q, ∑ b, test r q b t y) ∧
    (∑ r, ∑ q, ∑ b, test r q b 0 1) = 6 := by
  refine ⟨?_, ?_, by decide⟩
  · intro r q b t
    fin_cases r <;> fin_cases q <;> cases b <;> fin_cases t <;> decide
  · intro t y
    fin_cases t <;> fin_cases y <;> decide

/-- Addition of the nonzero selector frequency q+1, i.e. two-bit XOR. -/
private def shift : Choice → Pair → Pair := ![![1,0,3,2], ![2,3,0,1], ![3,2,1,0]]

private def kernel (r : Choice) (d a : Digit) : ℤ :=
  character d (corner r) * character a (corner r) + character d 7 * character a 7

private def corr (r : Choice) (d : Digit) (v : Digit → ℝ) : ℝ :=
  ∑ a, (kernel r d a : ℝ) * v a

def coeff : Digit → ℝ := ![2,1,1,0,1,0,0,-1]
def sign (s : Pair) : ℝ := if s = 0 then 1 else -1

private lemma zero_corr (r : Choice) (d : Digit) : corr r d coeff = 0 := by
  have h : ∀ r d, ∑ a, kernel r d a * (![2,1,1,0,1,0,0,-1] : Digit → ℤ) a = 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  have he : ∀ a, coeff a = ((![2,1,1,0,1,0,0,-1] : Digit → ℤ) a : ℝ) := by
    intro a; fin_cases a <;> norm_num [coeff]
  unfold corr
  simp_rw [he, ← Int.cast_mul, ← Int.cast_sum, h, Int.cast_zero]

private lemma local_factor (v : Digit → ℝ) (hc : ∀ r d, corr r d v = 0)
    (hz : ∀ r, v (corner r) = 0) (a : Digit) : v a = coeff a * v 1 := by
  have h₀ := hc 0 0
  have h₁ := hc 1 0
  have h₂ := hc 2 0
  have h₃ := hc 0 4
  have e₀ : v 3 = 0 := hz 0
  have e₁ : v 5 = 0 := hz 1
  have e₂ : v 6 = 0 := hz 2
  norm_num [corr, Fin.sum_univ_succ, kernel, character, corner, e₀, e₁, e₂] at h₀ h₁ h₂ h₃
  fin_cases a <;> norm_num [coeff, e₀, e₁, e₂] <;> linarith only [h₀,h₁,h₂,h₃]

variable {k : ℕ}
abbrev Spectrum (k : ℕ) := Word k → Pair → ℝ

def good (x : Word k) : Prop := ∀ i r, x i ≠ corner r

def base (x : Word k) : ℝ := ∏ i, coeff (x i)

/-- Eight times the masked spectrum. The unflipped parity shifts by q+1;
the two-point correction is the Walsh matrix of the selected corner. -/
def masked (f : Spectrum k) (i : Fin k) (r q : Choice) (b : Bool) (x : Word k) (s : Pair) : ℝ :=
  4 * (f x s + f x (shift q s)) -
    if b then corr r (x i) (fun a => f (update x i a) (shift q s)) else 0

private def pairChar (s y : Pair) : ℤ :=
  character (s.castLE (by decide)) (y.castLE (by decide))

private def flip (r : Choice) (b : Bool) (t : Digit) : ℤ :=
  if b = true ∧ (t = corner r ∨ t = 7) then -1 else 1

private lemma physical (r q : Choice) (b : Bool) (t : Digit) (y : Pair) :
    2 * (test r q b t y : ℤ) = 1 + flip r b t * pairChar q.succ y := by
  have hc : pairChar q.succ y = 1 ∨ pairChar q.succ y = -1 := by
    unfold pairChar character; split <;> simp
  unfold test flip
  change 2 * ((if (pairChar q.succ y = 1) ↔ _ then 1 else 0 : ℕ) : ℤ) = _
  cases b <;> rcases hc with h | h <;> simp [h] <;> split_ifs <;> simp_all

private lemma pair_orth (s u : Pair) :
    ∑ y, pairChar s y * pairChar u y = if s = u then 4 else 0 := by
  fin_cases s <;> fin_cases u <;> decide

private lemma char_shift (q : Choice) (s y : Pair) :
    pairChar q.succ y * pairChar s y = pairChar (shift q s) y := by
  fin_cases q <;> fin_cases s <;> fin_cases y <;> decide

private lemma triple_orth (d a : Digit) :
    ∑ t, character d t * character a t = if d = a then 8 else 0 := by
  fin_cases d <;> fin_cases a <;> decide

private lemma flip_orth (r : Choice) (d a : Digit) :
    ∑ t, character d t * character a t * flip r true t =
      (if d = a then 8 else 0) - 2 * kernel r d a := by
  rw [← triple_orth]
  have e (t : Digit) : flip r true t =
      1 - (if t = corner r then 2 else 0) - (if t = 7 then 2 else 0) := by
    fin_cases r <;> fin_cases t <;> decide
  simp_rw [e, mul_sub, mul_one, mul_ite, mul_zero, sum_sub_distrib]
  simp [kernel]; ring

/-- Actual Walsh matrix entry for multiplication by the physical test.
The integer matrix is 32 times the normalized one, hence four times the
entry used by `masked`. -/
theorem matrix_entry (r q : Choice) (b : Bool) (d a : Digit) (s u : Pair) :
    (∑ t, character d t * character a t *
      ∑ y, (test r q b t y : ℤ) * pairChar s y * pairChar u y) =
    4 * ((if d = a then (if s = u then 4 else 0) + (if shift q s = u then 4 else 0) else 0) -
      (if b = true ∧ shift q s = u then kernel r d a else 0)) := by
  have e (t : Digit) : 2 * (∑ y, (test r q b t y : ℤ) * pairChar s y * pairChar u y) =
      (if s = u then 4 else 0) + flip r b t * (if shift q s = u then 4 else 0) := by
    rw [mul_sum]
    have ev (y : Pair) : 2 * ((test r q b t y : ℤ) * pairChar s y * pairChar u y) =
        pairChar s y * pairChar u y + flip r b t * (pairChar (shift q s) y * pairChar u y) := by
      rw [← mul_assoc, ← mul_assoc, physical, ← char_shift]; ring
    simp_rw [ev, sum_add_distrib, ← mul_sum, pair_orth]
  apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
  rw [mul_sum]
  simp_rw [mul_left_comm (2 : ℤ) (character _ _ * character _ _) _, e, mul_add,
    ← mul_assoc (character _ _ * character _ _) (flip _ _ _), sum_add_distrib,
    ← sum_mul, triple_orth]
  cases b
  · simp only [show ∀ t, flip r false t = 1 by intro t; simp [flip], mul_one, triple_orth,
      Bool.false_eq_true, false_and, ↓reduceIte, sub_zero]
    split_ifs <;> norm_num
  · rw [flip_orth]
    simp only [true_and]
    split_ifs <;> ring

def Compatible (f : Spectrum k) : Prop :=
  ∀ i r q b x s, (s = 0 ∨ ¬good x) → masked f i r q b x s = 0

private lemma selector (hk : 0 < k) (f : Spectrum k) (h : Compatible f) (x : Word k) (s : Pair) :
    f x s = sign s * f x 0 := by
  have eq (q : Choice) : f x (shift q 0) = -f x 0 := by
    have he := h ⟨0,hk⟩ 0 q false x 0 (Or.inl rfl)
    simp only [masked, Bool.false_eq_true, ↓reduceIte, sub_zero] at he
    linarith
  fin_cases s
  · norm_num [sign]
  · simpa [sign,shift] using eq 0
  · simpa [sign,shift] using eq 1
  · simpa [sign,shift] using eq 2

private lemma zero_out (hk : 0 < k) (f : Spectrum k) (h : Compatible f) (x : Word k)
    (hx : ¬good x) : f x 0 = 0 := by
  have e := h ⟨0,hk⟩ 0 0 false x 2 (Or.inr hx)
  change 4 * (f x 2 + f x 3) - 0 = 0 at e
  rw [selector hk f h x 2, selector hk f h x 3] at e
  norm_num [sign] at e
  linarith

private lemma forced (hk : 0 < k) (f : Spectrum k) (h : Compatible f) (x : Word k) (i : Fin k) :
    f x 0 = coeff (x i) * f (update x i 1) 0 := by
  let v := fun a => f (update x i a) 0
  have hc (r : Choice) (d : Digit) : corr r d v = 0 := by
    have e := h i r 0 true (update x i d) 0 (Or.inl rfl)
    have en (z : Word k) : f z (shift 0 0) = -f z 0 := by
      rw [selector hk f h z (shift 0 0)]; norm_num [shift,sign]
    simpa [masked,en,update_idem,corr,mul_neg,sum_neg_distrib,v] using e
  have hz (r : Choice) : v (corner r) = 0 :=
    zero_out hk f h _ (fun hx => hx i r (update_self ..))
  simpa [v] using local_factor v hc hz (x i)

private lemma coeff_ne (a : Digit) : coeff a ≠ 0 ↔ ∀ r, a ≠ corner r := by
  fin_cases a <;> norm_num [coeff,corner,Fin.forall_fin_succ]

theorem support (x : Word k) : base x ≠ 0 ↔ good x := by
  simp [base, prod_ne_zero_iff, coeff_ne, good]

/-- The complete common-set condition, not merely the forbidden selector-DC equations. -/
theorem rigidity (hk : 0 < k) (f : Spectrum k) : Compatible f ↔
    ∃ c : ℝ, ∀ x s, f x s = sign s * (base x * c) := by
  constructor
  · intro h
    refine ⟨f (fun _ => 1) 0, fun x s => ?_⟩
    rw [selector hk f h x s]
    exact congrArg (sign s * ·) (CommonMask.expand coeff (fun z => f z 0) (forced hk f h) x univ (by simp))
  · rintro ⟨c,hc⟩ i r q b x s hs
    have ec : corr r (x i) (fun a => f (update x i a) (shift q s)) = 0 := by
      let z := (∏ j ∈ univ.erase i, coeff (x j)) * c * sign (shift q s)
      have ea (a : Digit) : f (update x i a) (shift q s) = coeff a * z := by
        rw [hc, base, CommonMask.product_update]; unfold z; ring
      unfold corr
      simp_rw [ea, ← mul_assoc]
      rw [← sum_mul, show ∑ a, (kernel r (x i) a : ℝ) * coeff a = 0 from zero_corr r (x i), zero_mul]
    rw [masked, ec, show (if b then (0 : ℝ) else 0) = 0 by simp, sub_zero, hc, hc]
    rcases hs with rfl | hx
    · fin_cases q <;> norm_num [sign,shift]
    · have e : base x = 0 := by simpa using (not_congr (support x)).mpr hx
      simp [e]

theorem size (k : ℕ) : Fintype.card {x : Word k // good x} = 5 ^ k := by
  let e : {x : Word k // good x} ≃ (Fin k → {a : Digit // ∀ r, a ≠ corner r}) :=
    { toFun := fun x i => ⟨x.val i, x.property i⟩
      invFun := fun x => ⟨fun i => (x i).val, fun i => (x i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin,
    show Fintype.card {a : Digit // ∀ r, a ≠ corner r} = 5 by decide]

/-- Outside is the selector-DC slice, since all other forbidden entries vanish.
Its squared mass is a quarter of the total. Its own peak/min ratio is exponential. -/
theorem outside (hk : 0 < k) (f : Spectrum k) (h : Compatible f) :
    (∀ x s, ¬good x → f x s = 0) ∧
    (∀ x, |f x 0| ≤ |f (fun _ => 0) 0|) ∧
    (∀ x, good x → |f (fun _ => 1) 0| ≤ |f x 0|) ∧
    |f (fun _ => 0) 0| = 2 ^ k * |f (fun _ => 1) 0| ∧
    (∑ x, ∑ s, f x s ^ 2) = 4 * ∑ x, f x 0 ^ 2 ∧
    ∑ x, f x 0 ^ 2 = 2 ^ k * |f (fun _ => 0) 0| ^ 2 := by
  obtain ⟨c,hc⟩ := (rigidity hk f).mp h
  have e (x : Word k) : f x 0 = base x * c := by rw [hc]; simp [sign]
  have lo : f (fun _ => 1) 0 = c := by rw [e]; simp [base,coeff]
  have hi : f (fun _ => 0) 0 = 2 ^ k * c := by rw [e]; simp [base,coeff]
  have peak : |f (fun _ => 0) 0| = 2 ^ k * |c| := by rw [hi, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^k)]
  have bounds (a : Digit) : |coeff a| ≤ 2 ∧ (coeff a ≠ 0 → 1 ≤ |coeff a|) := by
    fin_cases a <;> norm_num [coeff]
  refine ⟨?_, ?_, ?_, by rw [lo,peak], ?_, ?_⟩
  · intro x s hx; rw [selector hk f h x s, zero_out hk f h x hx, mul_zero]
  · intro x
    rw [peak, e, abs_mul, base, abs_prod]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    calc
      _ ≤ ∏ _ : Fin k, (2 : ℝ) := prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => (bounds (x i)).1)
      _ = _ := by simp
  · intro x hx
    rw [lo, e x, abs_mul, base, abs_prod]
    exact le_mul_of_one_le_left (abs_nonneg _) (one_le_prod₀ fun i _ => (bounds (x i)).2 ((coeff_ne _).mpr (hx i)))
  · rw [mul_sum]
    apply sum_congr rfl
    intro x _
    norm_num [Fin.sum_univ_succ, hc, sign]
  · have single : ∑ a, coeff a ^ 2 = 8 := by norm_num [Fin.sum_univ_succ,coeff]
    have mass := Fintype.prod_sum (ι := Fin k) (κ := fun _ => Digit) (fun _ a => coeff a ^ 2)
    simp only [single, prod_const, card_univ, Fintype.card_fin] at mass
    rw [hi, sq_abs, mul_pow]
    simp_rw [e, mul_pow, base, ← prod_pow]
    rw [← sum_mul, ← mass, ← pow_mul, mul_comm k 2, pow_mul, ← mul_assoc, ← mul_pow]
    norm_num

end
end AffineCoverRank.SharpMask
