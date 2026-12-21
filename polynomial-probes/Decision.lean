module

public import Model
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace Probes
noncomputable section
open Finset
open scoped Classical BigOperators

variable {X R : Type} {d q : ℕ}

private theorem false_degree (X : Type) (d : ℕ) :
    Degree d (fun _ : Table X => false) := by
  induction d with
  | zero => exact fun _ _ => rfl
  | succ d ih => exact fun _ => ih

private theorem xor_degree {P Q : Table X → Bool} (hp : Degree d P) (hq : Degree d Q) :
    Degree d (fun x => P x ^^ Q x) := by
  induction d generalizing P Q with
  | zero =>
    simp only [Degree] at *
    intro x y
    rw [hp x y, hq x y]
  | succ d ih =>
    rw [Degree] at hp hq ⊢
    intro a
    have swap (b c e f : Bool) : ((b ^^ c) ^^ (e ^^ f)) = ((b ^^ e) ^^ (c ^^ f)) := by
      cases b <;> cases c <;> cases e <;> cases f <;> rfl
    rw [show (fun x => (P (bx x a) ^^ Q (bx x a)) ^^ (P x ^^ Q x)) =
        (fun x => (P (bx x a) ^^ P x) ^^ (Q (bx x a) ^^ Q x)) from
      funext fun _ => swap _ _ _ _]
    exact ih (hp a) (hq a)

private def marked (t : Tree X) (P : Table X → Bool) (x : Table X) : ℝ :=
  if t.eval x then sg (P x) else 0

-- Each branch contributes half its marked acceptance with and without the query phase.
private theorem marked_ask (Q : Table X → Bool) (l r : Tree X) (P : Table X → Bool)
    (x : Table X) :
    marked (.ask Q l r) P x =
      ((marked l P x + marked l (fun y => P y ^^ Q y) x) +
       (marked r P x - marked r (fun y => P y ^^ Q y) x)) / 2 := by
  have flip (b : Bool) : sg (!b) = -sg b := by cases b <;> simp [sg]
  have neg_if (b : Bool) (a : ℝ) : (if b then -a else 0) = -(if b then a else 0) := by
    cases b <;> simp
  by_cases h : Q x = true
  · simp [marked, Tree.eval, h, flip, neg_if]
  · simp [marked, Tree.eval, Bool.eq_false_iff.mpr h]

private theorem marked_gap [Fintype X] [Fintype R] {A : R → Table X} {δ : ℝ}
    (ha : Fools d A δ) {t : Tree X} (ht : t.Valid d q) {P : Table X → Bool}
    (hp : Degree d P) :
    |(𝔼 r, marked t P (A r)) - (𝔼 x, marked t P x)| ≤ 2^q * δ := by
  induction t generalizing q P with
  | leaf b =>
    have hδ := (abs_nonneg _).trans (ha P hp)
    have hpow : (1 : ℝ) ≤ 2^q := one_le_pow₀ (by norm_num)
    cases b
    · simp only [marked, Tree.eval, Bool.false_eq_true, ↓reduceIte, expect_const_zero,
        sub_self, abs_zero]
      exact mul_nonneg (by positivity) hδ
    · simp only [marked, Tree.eval, ↓reduceIte]
      exact (ha P hp).trans (le_mul_of_one_le_left hδ hpow)
  | ask Q l r il ir =>
    cases q with
    | zero => simp only [Tree.Valid] at ht
    | succ q =>
      rw [Tree.Valid] at ht
      obtain ⟨hq, hl, hr⟩ := ht
      have hpq := xor_degree hp hq
      have ⟨a, b⟩ := abs_le.mp (il hl hp)
      have ⟨c, e⟩ := abs_le.mp (il hl hpq)
      have ⟨f, g⟩ := abs_le.mp (ir hr hp)
      have ⟨i, j⟩ := abs_le.mp (ir hr hpq)
      simp only [marked_ask, ← expect_div, expect_add_distrib, expect_sub_distrib, pow_succ]
      exact abs_le.mpr ⟨by linarith only [a, c, f, j], by linarith only [b, e, g, i]⟩

private theorem small_density {n s : ℕ}
    (hrare : (univ.filter (fun x : Table (Addr n) => Small s x)).card * 8 ≤ 2^(2^n)) :
    (𝔼 x : Table (Addr n), if Small s x then (1 : ℝ) else 0) ≤ 1/8 := by
  have hc : Fintype.card (Table (Addr n)) = 2^(2^n) := by
    simp [Table, Addr]
  rw [Fintype.expect_eq_sum_div_card, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, hc]
  apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
  rw [one_mul]
  exact_mod_cast hrare

private theorem mixture_gap {I : Type} [Fintype I] [Fintype R] [Fintype X]
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (A : R → X)
    (f : I → X → ℝ) (e : ℝ) (hf : ∀ i, (𝔼 r, f i (A r)) - (𝔼 x, f i x) ≤ e) :
    (𝔼 r, ∑ i, w i * f i (A r)) - (𝔼 x, ∑ i, w i * f i x) ≤ e := by
  rw [expect_sum_comm, expect_sum_comm, ← sum_sub_distrib]
  refine le_trans (b := ∑ i, w i * e) (sum_le_sum ?_) ?_
  · intro i _
    rw [← mul_expect, ← mul_expect, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (hf i) (hw i)
  · rw [← sum_mul, hw1, one_mul]

theorem decision_lower {n s d q : ℕ} {R : Type} [Fintype R] [Nonempty R]
    {A : R → Table (Addr n)} {δ : ℝ} (ha : Fools d A δ) (hs : ∀ r, Small s (A r))
    (hrare : (univ.filter (fun x : Table (Addr n) => Small s x)).card * 8 ≤ 2^(2^n))
    (hd : (2:ℝ)^q * δ < 1/8) : ¬ Decides (n := n) s d q := by
  rintro ⟨I, inst, w, T, hw, hw1, hv, correct⟩
  let accept (x : Table (Addr n)) := ∑ i, w i * marked (T i) (fun _ => false) x
  have hgap : (𝔼 r, accept (A r)) - (𝔼 x, accept x) ≤ 2^q * δ := by
    refine mixture_gap w hw hw1 A (fun i => marked (T i) (fun _ => false)) (2^q * δ) ?_
    intro i
    have h := (abs_le.mp (marked_gap ha (hv i) (false_degree (Addr n) d))).2
    -- The generic table average uses classical equality on addresses.
    rw [Subsingleton.elim (fun a b : Addr n => Classical.propDecidable (a = b))
      (inferInstance : DecidableEq (Addr n))] at h
    exact h
  have hyes : (2:ℝ)/3 ≤ 𝔼 r, accept (A r) := by
    apply le_expect univ_nonempty
    intro r _
    simpa [accept, marked, sg, hs r, mul_ite] using correct (A r)
  have hub (x : Table (Addr n)) : accept x ≤ 1/3 + (if Small s x then 1 else 0) := by
    have hsum : accept x +
        (∑ i, if ((T i).eval x = true ↔ Small s x) then w i else 0) ≤
        1 + (if Small s x then 1 else 0) := by
      unfold accept
      rw [← sum_add_distrib]
      calc
        _ ≤ ∑ i, (w i + (if Small s x then w i else 0)) := by
          apply sum_le_sum
          intro i _
          by_cases hx : Small s x <;> cases he : (T i).eval x <;>
            simp [marked, sg, hx, he, hw i]
        _ = _ := by rw [sum_add_distrib]; by_cases hx : Small s x <;> simp [hx, hw1]
    linarith only [hsum, correct x]
  have hunif := expect_le_expect (s := univ) (fun x _ => hub x)
  rw [expect_add_distrib, expect_const univ_nonempty] at hunif
  linarith only [hyes, hunif, small_density hrare, hgap, hd]

end
end Probes
