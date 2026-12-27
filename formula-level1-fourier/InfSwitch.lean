module

public import InfCube

/-! Exact evolution of bias and influence, and the two scalar inequalities
for the supporting-line form of the block induction. -/

@[expose] public section
namespace LevelOne.Inf
noncomputable section
open Finset Real
open scoped BigOperators
variable {n : ℕ} {S T : Finset (Fin n)} {t c a : Fn n}

def select (t c a : Fn n) : Fn n := fun x => if t x then a x else c x

def Splice (t c a : Fn n) (S T : Finset (Fin n)) : Prop :=
  On S t ∧ On T c ∧ On T a ∧ Disjoint S T ∧ (∀ x, c x = true → a x = true)

theorem On.bit_on {f : Fn n} (h : On S f) : On S (fun x => bit (f x)) :=
  fun x y e => congrArg bit (h x y e)

theorem On.sub {f g : Cube n → ℝ} (hf : On S f) (hg : On S g) : On S (fun x => f x - g x) := by
  intro x y e; exact congrArg₂ (· - ·) (hf x y e) (hg x y e)

theorem On.const {α : Type} (b : α) : On S (fun _ => b) := fun _ _ _ => rfl

theorem Splice.ordered (h : Splice t c a S T) : bias c ≤ bias a := by
  refine expect_le_expect fun x _ => ?_
  have e := h.2.2.2.2 x
  cases hc : c x <;> cases ha : a x <;> simp_all [bit]

theorem Splice.prob (h : Splice t c a S T) :
    bias (select t c a) = (1 - bias t) * bias c + bias t * bias a := by
  obtain ⟨ht, hc, ha, d, _⟩ := h
  have e (x : Cube n) : bit (select t c a x) =
      (1 - bit (t x)) * bit (c x) + bit (t x) * bit (a x) := by
    cases h : t x <;> simp [select, h, bit]
  unfold bias
  simp only [e, expect_add_distrib]
  rw [independent ((On.const 1).sub ht.bit_on) hc.bit_on d,
    independent ht.bit_on ha.bit_on d, expect_sub_distrib, Fintype.expect_const]

private theorem diff_select (h : Splice t c a S T) (i : Fin n) (x : Cube n) :
    diff (select t c a) i x = diff t i x * (bit (a x) - bit (c x)) +
      (1 - bit (t x)) * diff c i x + bit (t x) * diff a i x := by
  obtain ⟨ht, hc, ha, d, mono⟩ := h
  unfold diff select
  by_cases hi : i ∈ S
  · have hi' := disjoint_left.mp d hi
    rw [hc.fixed hi' x, ha.fixed hi' x]
    have e := mono x
    cases ht₀ : t x <;> cases ht₁ : t (toggle i x) <;> cases hc₀ : c x <;> cases ha₀ : a x <;>
      simp_all [bit]
  rw [ht.fixed hi x]
  cases t x <;> simp [bit]

theorem Splice.influence_eq (h : Splice t c a S T) :
    total (select t c a) = (bias a - bias c) * total t +
      (1 - bias t) * total c + bias t * total a := by
  unfold total influence bias
  simp only [diff_select h, expect_add_distrib, mul_sum, ← sum_add_distrib]
  obtain ⟨ht, hc, ha, d, _⟩ := h
  refine sum_congr rfl fun i _ => ?_
  rw [independent (ht.change i) (ha.bit_on.sub hc.bit_on) d,
      independent ((On.const 1).sub ht.bit_on) (hc.change i) d,
      independent ht.bit_on (ha.change i) d, expect_sub_distrib, expect_sub_distrib,
      Fintype.expect_const, mul_comm (𝔼 x, diff t i x)]

/-- Dual of the (3/2,3) Hölder bound. The coefficient `m` is the budget,
additive for pure gates and increased by four at a port. -/
def Budget (D m : ℝ) (f : Fn n) : Prop := ∀ z : ℝ, 0 < z →
  z^2 * total f ≤ D * (z^3 * varB (bias f) + m)

variable {D m k : ℝ}

theorem Budget.scale {f : Fn n} (h : Budget D m f) (hd : 0 ≤ D) (hm : 0 ≤ m)
    {p z : ℝ} (hp : 0 ≤ p) (hz : 0 < z) :
    z^2 * (p * total f) ≤ D * (z^3 * (p * sqrt p * varB (bias f)) + m) := by
  rcases hp.eq_or_lt with e | hp
  · subst p; simp [mul_nonneg hd hm]
  have h' := h (z * sqrt p) (by positivity)
  rw [mul_pow, mul_pow, pow_succ (sqrt p) 2, sq_sqrt hp.le] at h'
  convert h' using 1 <;> ring

theorem Budget.average {f : Fn n} (h : Budget D 1 f) {p z : ℝ} (hp : 0 ≤ p) (hz : 0 < z) :
    z^2 * (p * total f) ≤ D * (z^3 * (p * varB (bias f) / 2) + 4 * p) := by
  have h' := mul_le_mul_of_nonneg_left (h (z/2) (by positivity)) (show 0 ≤ 4*p by positivity)
  convert h' using 1 <;> ring

private theorem gate_var {p q : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1) :
    q * sqrt q * varB p + p * sqrt p * varB q ≤ varB (p*q) := by
  have ep := sq_sqrt hp.1
  have eq := sq_sqrt hq.1
  have ap : 0 ≤ 1 - sqrt p := by nlinarith [hp.2, sqrt_nonneg p]
  have aq : 0 ≤ 1 - sqrt q := by nlinarith [hq.2, sqrt_nonneg q]
  have ab : 0 ≤ 1 - sqrt p * sqrt q := by
    nlinarith [mul_nonneg ap (sqrt_nonneg q)]
  have e : sqrt q * (1-p) + sqrt p * (1-q) ≤ 1 - p*q := by
    conv_lhs => arg 1; arg 2; rw [← ep]
    conv_lhs => arg 2; arg 2; rw [← eq]
    conv_rhs => arg 2; rw [← ep, ← eq]
    linarith [mul_nonneg (mul_nonneg ap aq) ab]
  unfold varB
  linarith [mul_le_mul_of_nonneg_left e (mul_nonneg hp.1 hq.1)]

private theorem port_var {p q r : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1)
    (hr : 0 ≤ r ∧ r ≤ 1) (he : q ≤ r) :
    (r-q) * sqrt (r-q) * varB p + (1-p) * varB q / 2 + p * varB r / 2 ≤
      varB ((1-p)*q + p*r) := by
  let d := r-q
  have h0 : 0 ≤ d := sub_nonneg.mpr he
  have h1 : 0 ≤ 1-r := sub_nonneg.mpr hr.2
  have h2 : 0 ≤ 1-p := sub_nonneg.mpr hp.2
  have lower : p*(1-p)*d*(1-d) ≤ (1-p)*q*(1-q) + p*r*(1-r) := by
    have e := add_nonneg (mul_nonneg hq.1 h1)
      (mul_nonneg h0 (add_nonneg (mul_nonneg (sq_nonneg (1-p)) hq.1)
        (mul_nonneg (sq_nonneg p) h1)))
    unfold d at *; linarith
  have s : 2 * sqrt d ≤ 1+d := by nlinarith [sq_sqrt h0, sq_nonneg (1 - sqrt d)]
  have e := mul_le_mul_of_nonneg_left s (mul_nonneg (mul_nonneg hp.1 h2) h0)
  unfold varB
  change d * sqrt d * (4*p*(1-p)) + _ + _ ≤ _
  unfold d at *; linarith

theorem port_step (h : Splice t c a S T) (ht : Budget D m t) (hc : Budget D 1 c)
    (ha : Budget D 1 a) (hd : 0 ≤ D) (hm : 0 ≤ m) : Budget D (m+4) (select t c a) := by
  intro z hz
  have p := bias_mem t
  have v := port_var p (bias_mem c) (bias_mem a) h.ordered
  rw [h.influence_eq, h.prob]
  linarith only [ht.scale hd hm (sub_nonneg.mpr h.ordered) hz,
    hc.average (sub_nonneg.mpr p.2) hz, ha.average p.1 hz,
    mul_le_mul_of_nonneg_left v (show 0 ≤ D*z^3 by positivity)]

theorem gate_step {f g : Fn n} (hf : On S f) (hg : On T g) (d : Disjoint S T)
    (h : Budget D m f) (j : Budget D k g) (hd : 0 ≤ D) (hm : 0 ≤ m) (hk : 0 ≤ k)
    (b : Bool) : Budget D (m+k) (fun x => if b then f x && g x else f x || g x) := by
  intro z hz
  have p := bias_mem f
  have q := bias_mem g
  cases b
  · have sp : Splice f g (fun _ => true) S T := ⟨hf, hg, On.const _, d, by simp⟩
    have e : (fun x => f x || g x) = select f g (fun _ => true) := by
      funext x; cases hx : f x <;> simp [select, hx]
    change z^2 * total (fun x => f x || g x) ≤ D * (z^3 * varB (bias (fun x => f x || g x)) + (m+k))
    rw [e, sp.influence_eq, sp.prob, total_const]
    rw [show bias (fun _ : Cube n => true) = 1 by simp [bias, bit]]
    have v := gate_var (p := 1-bias f) (q := 1-bias g) ⟨by linarith [p.2], by linarith [p.1]⟩
      ⟨by linarith [q.2], by linarith [q.1]⟩
    have a := h.scale hd hm (sub_nonneg.mpr q.2) hz
    have c := j.scale hd hk (sub_nonneg.mpr p.2) hz
    have l := mul_le_mul_of_nonneg_left v (show 0 ≤ D*z^3 by positivity)
    unfold varB at a c l ⊢; linarith only [a,c,l]
  · have sp : Splice f (fun _ => false) g S T := ⟨hf, On.const _, hg, d, by simp⟩
    have e : (fun x => f x && g x) = select f (fun _ => false) g := by
      funext x; cases hx : f x <;> simp [select, hx]
    change z^2 * total (fun x => f x && g x) ≤ D * (z^3 * varB (bias (fun x => f x && g x)) + (m+k))
    rw [e, sp.influence_eq, sp.prob, total_const]
    rw [show bias (fun _ : Cube n => false) = 0 by simp [bias, bit]]
    simp only [sub_zero, mul_zero, add_zero, zero_add]
    linarith only [h.scale hd hm q.1 hz, j.scale hd hk p.1 hz,
      mul_le_mul_of_nonneg_left (gate_var p q) (show 0 ≤ D*z^3 by positivity)]

end
end LevelOne.Inf
