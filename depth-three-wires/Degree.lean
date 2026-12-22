import Mathlib

/-!
# Degrees of functions of bits over `ZMod p` and the digit-degree argument

Tools for Proposition 18 (prime powers).  Throughout `p` is a prime and the bits are
`t : Fin k → Bool`.

* `Deg p k D f`: the function `f : (Fin k → Bool) → ZMod p` is the evaluation, at the `0/1`
  vector of `t`, of a polynomial of total degree at most `D`.
* Closure: constants, variables, sums, products, powers, composition with an arbitrary function
  of `r` values in `ZMod p` (`Deg.comp`: degree times `r (p - 1)`), functions of `Q` bits
  (`deg_local`: degree `|Q|`).
* `alt f = ∑ₜ (∏ᵢ ±1) f t`: it vanishes for degree below `k` (`alt_eq_zero`) and is `1` for the
  conjunction of all bits (`alt_and`).
* Digits: for `v : ZMod (p ^ e)`, `digit i v` is the `i`-th base-`p` digit of `v`, in `ZMod p`.
  `DigDeg D F` says that every digit of `F` has degree at most `D`.  `DigDeg.gate`: if every
  summand has digit degree at most `D`, then any function of the sum has digit degree at most
  `gateK p e * D`, with `gateK p e = e² (p - 1) p ^ (e - 1) (p - 1)` (Lucas' theorem and the
  elementary symmetric polynomials, as in the proof of Proposition 18).
-/

namespace DepthThree

namespace Degree

open Finset MvPolynomial

variable {p : ℕ} {k : ℕ}

/-- The value of a bit in `ZMod p`. -/
def bit (p : ℕ) (b : Bool) : ZMod p := if b then 1 else 0

/-- `f` is a polynomial of total degree at most `D` in the bits. -/
def Deg (p k D : ℕ) (f : (Fin k → Bool) → ZMod p) : Prop :=
  ∃ P : MvPolynomial (Fin k) (ZMod p), P.totalDegree ≤ D ∧
    ∀ t, f t = MvPolynomial.eval (fun i => bit p (t i)) P

theorem Deg.mono {D D' : ℕ} {f : (Fin k → Bool) → ZMod p} (h : Deg p k D f) (hD : D ≤ D') :
    Deg p k D' f := by
  obtain ⟨P, hP, hf⟩ := h
  exact ⟨P, hP.trans hD, hf⟩

theorem Deg.congr {D : ℕ} {f g : (Fin k → Bool) → ZMod p} (h : Deg p k D f) (hfg : ∀ t, f t = g t) :
    Deg p k D g := by
  obtain ⟨P, hP, hf⟩ := h
  exact ⟨P, hP, fun t => (hfg t).symm.trans (hf t)⟩

theorem deg_const (c : ZMod p) : Deg p k 0 (fun _ => c) :=
  ⟨C c, by rw [totalDegree_C], fun t => by rw [eval_C]⟩

theorem deg_var [Fact p.Prime] (i : Fin k) : Deg p k 1 (fun t => bit p (t i)) :=
  ⟨X i, by rw [totalDegree_X], fun t => by rw [eval_X]⟩

theorem Deg.add {D : ℕ} {f g : (Fin k → Bool) → ZMod p} (hf : Deg p k D f) (hg : Deg p k D g) :
    Deg p k D (fun t => f t + g t) := by
  obtain ⟨P, hP, hfP⟩ := hf
  obtain ⟨Q, hQ, hgQ⟩ := hg
  exact ⟨P + Q, (totalDegree_add P Q).trans (max_le hP hQ),
    fun t => by rw [eval_add, ← hfP, ← hgQ]⟩

theorem Deg.sub {D : ℕ} {f g : (Fin k → Bool) → ZMod p} (hf : Deg p k D f) (hg : Deg p k D g) :
    Deg p k D (fun t => f t - g t) := by
  obtain ⟨P, hP, hfP⟩ := hf
  obtain ⟨Q, hQ, hgQ⟩ := hg
  exact ⟨P - Q, (totalDegree_sub P Q).trans (max_le hP hQ),
    fun t => by rw [eval_sub, ← hfP, ← hgQ]⟩

theorem Deg.mul {D E : ℕ} {f g : (Fin k → Bool) → ZMod p} (hf : Deg p k D f)
    (hg : Deg p k E g) : Deg p k (D + E) (fun t => f t * g t) := by
  obtain ⟨P, hP, hfP⟩ := hf
  obtain ⟨Q, hQ, hgQ⟩ := hg
  exact ⟨P * Q, (totalDegree_mul P Q).trans (add_le_add hP hQ),
    fun t => by rw [eval_mul, ← hfP, ← hgQ]⟩

theorem deg_sum {ι : Type} (s : Finset ι) {D : ℕ} (f : ι → (Fin k → Bool) → ZMod p)
    (h : ∀ i ∈ s, Deg p k D (f i)) : Deg p k D (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ((deg_const 0).mono (Nat.zero_le _)).congr (fun t => by simp)
  | insert a s ha ih =>
    have h1 := (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))
    exact h1.congr fun t => by rw [sum_insert ha]

theorem deg_prod {ι : Type} (s : Finset ι) {D : ℕ} (f : ι → (Fin k → Bool) → ZMod p)
    (h : ∀ i ∈ s, Deg p k D (f i)) : Deg p k (s.card * D) (fun t => ∏ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [card_empty, zero_mul, prod_empty]
    exact deg_const 1
  | insert a s ha ih =>
    have h1 := (h a (mem_insert_self a s)).mul (ih fun i hi => h i (mem_insert_of_mem hi))
    refine (h1.congr fun t => by rw [prod_insert ha]).mono ?_
    rw [card_insert_of_notMem ha]
    nlinarith

theorem Deg.pow {D : ℕ} {f : (Fin k → Bool) → ZMod p} (hf : Deg p k D f) (n : ℕ) :
    Deg p k (n * D) (fun t => f t ^ n) := by
  have h := deg_prod (range n) (fun _ => f) (fun _ _ => hf)
  rw [card_range] at h
  exact h.congr fun t => by rw [prod_const, card_range]

/-- `1 - (x - a) ^ (p - 1)` is the indicator of `x = a` in `ZMod p`. -/
theorem indicator_eq [hp : Fact p.Prime] (x a : ZMod p) : 1 - (x - a) ^ (p - 1) = if x = a then 1 else 0 := by
  by_cases h : x = a
  · rw [ite_eq_left h, h, sub_self, zero_pow (by have := hp.out.two_le; omega), sub_zero]
  · rw [ite_eq_right h, ZMod.pow_card_sub_one_eq_one (sub_ne_zero.2 h), sub_self]

/-- **Composition.**  An arbitrary function of `r = |ι|` values of degree at most `D` has degree
at most `|ι| (p - 1) D`. -/
theorem Deg.comp [hp : Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {D : ℕ}
    (fs : ι → (Fin k → Bool) → ZMod p) (h : ∀ j, Deg p k D (fs j))
    (Φ : (ι → ZMod p) → ZMod p) :
    Deg p k (Fintype.card ι * ((p - 1) * D)) (fun t => Φ (fun j => fs j t)) := by
  classical
  have key : ∀ x : ι → ZMod p,
      Φ x = ∑ a : ι → ZMod p, Φ a * ∏ j, (1 - (x j - a j) ^ (p - 1)) := by
    intro x
    rw [Finset.sum_eq_single x]
    · simp [sub_self, zero_pow (show p - 1 ≠ 0 by have := hp.out.two_le; omega)]
    · intro a _ hax
      obtain ⟨j, hj⟩ : ∃ j, x j ≠ a j := by
        by_contra hcon
        push Not at hcon
        exact hax (funext hcon).symm
      rw [Finset.prod_eq_zero (mem_univ j) (by rw [indicator_eq, ite_eq_right hj]), mul_zero]
    · intro h; exact absurd (mem_univ x) h
  have hterm : ∀ a : ι → ZMod p, Deg p k (Fintype.card ι * ((p - 1) * D))
      (fun t => Φ a * ∏ j, (1 - (fs j t - a j) ^ (p - 1))) := by
    intro a
    have h1 : ∀ j ∈ (univ : Finset ι), Deg p k ((p - 1) * D)
        (fun t => 1 - (fs j t - a j) ^ (p - 1)) := by
      intro j _
      have h2 := ((h j).sub ((deg_const (a j)).mono (Nat.zero_le D))).pow (p - 1)
      exact ((deg_const 1).mono (Nat.zero_le _)).sub h2
    have h3 := deg_prod univ _ h1
    rw [card_univ] at h3
    have h4 := ((deg_const (Φ a)).mul h3)
    rw [zero_add] at h4
    exact h4
  exact (deg_sum univ _ (fun a _ => hterm a)).congr fun t => (key _).symm

/-- One-variable composition. -/
theorem Deg.comp1 [Fact p.Prime] {D : ℕ} {f : (Fin k → Bool) → ZMod p} (hf : Deg p k D f)
    (φ : ZMod p → ZMod p) : Deg p k ((p - 1) * D) (fun t => φ (f t)) := by
  have h := Deg.comp (ι := Unit) (fun _ => f) (fun _ => hf) (fun x => φ (x ()))
  rw [Fintype.card_unit, one_mul] at h
  exact h

/-- A function of the bits in `Q` has degree at most `|Q|`. -/
theorem deg_local [Fact p.Prime] (Q : Finset (Fin k)) (f : (Fin k → Bool) → ZMod p)
    (hf : ∀ t t', (∀ i ∈ Q, t i = t' i) → f t = f t') : Deg p k Q.card f := by
  classical
  let ext : (Q → Bool) → Fin k → Bool := fun a i => if h : i ∈ Q then a ⟨i, h⟩ else false
  have hind : ∀ (t : Fin k → Bool) (a : Q → Bool) (i : Q),
      (if a i then bit p (t i) else 1 - bit p (t i)) = if t i = a i then 1 else 0 := by
    intro t a i
    cases a i <;> cases t i <;> simp [bit]
  have key : ∀ t, f t = ∑ a : Q → Bool, f (ext a) *
      ∏ i : Q, (if a i then bit p (t i) else 1 - bit p (t i)) := by
    intro t
    rw [Finset.sum_eq_single (fun i : Q => t i)]
    · rw [Finset.prod_eq_one (fun i _ => by rw [hind t (fun i : Q => t i) i, ite_eq_left rfl]),
        mul_one]
      refine hf _ _ (fun i hi => ?_)
      simp [ext, hi]
    · intro a _ ha
      obtain ⟨i, hi⟩ : ∃ i : Q, t i ≠ a i := by
        by_contra hcon
        push Not at hcon
        exact ha (funext hcon).symm
      rw [Finset.prod_eq_zero (mem_univ i) (by rw [hind, ite_eq_right hi]), mul_zero]
    · intro h; exact absurd (mem_univ _) h
  have hterm : ∀ a : Q → Bool, Deg p k Q.card (fun t => f (ext a) *
      ∏ i : Q, (if a i then bit p (t i) else 1 - bit p (t i))) := by
    intro a
    have h1 : ∀ i ∈ (univ : Finset Q), Deg p k 1
        (fun t => if a i then bit p (t i) else 1 - bit p (t i)) := by
      intro i _
      cases a i
      · exact ((deg_const 1).mono (Nat.zero_le 1)).sub (deg_var i.1) |>.congr fun t => by simp
      · exact (deg_var i.1).congr fun t => by simp
    have h2 := deg_prod univ _ h1
    rw [card_univ, Fintype.card_coe, mul_one] at h2
    have h3 := (deg_const (f (ext a))).mul h2
    rw [zero_add] at h3
    exact h3
  exact (deg_sum univ _ (fun a _ => hterm a)).congr fun t => (key t).symm

/-! ### The alternating sum -/

/-- The sign `∏ᵢ (±1)` of a point of the cube. -/
def sgn (p : ℕ) {k : ℕ} (t : Fin k → Bool) : ZMod p := ∏ i, if t i then 1 else -1

/-- The alternating sum over the cube. -/
def alt (p : ℕ) {k : ℕ} (f : (Fin k → Bool) → ZMod p) : ZMod p := ∑ t, sgn p t * f t

theorem sgn_flip (t : Fin k → Bool) (i : Fin k) :
    sgn p (Function.update t i (!t i)) = - sgn p t := by
  unfold sgn
  rw [← Finset.mul_prod_erase _ _ (mem_univ i), ← Finset.mul_prod_erase _ _ (mem_univ i)]
  have h1 : ∀ j ∈ univ.erase i, (if Function.update t i (!t i) j = true then (1 : ZMod p)
      else -1) = if t j = true then 1 else -1 := by
    intro j hj
    rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [Finset.prod_congr rfl h1, Function.update_self]
  cases t i <;> simp

/-- If `f` does not depend on bit `i`, its alternating sum vanishes. -/
theorem alt_eq_zero_of_indep (f : (Fin k → Bool) → ZMod p) (i : Fin k)
    (hf : ∀ t, f (Function.update t i (!t i)) = f t) : alt p f = 0 := by
  classical
  unfold alt
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun t : Fin k → Bool => t i = false)]
  have h : ∑ t ∈ univ.filter (fun t : Fin k → Bool => ¬ t i = false), sgn p t * f t =
      ∑ t ∈ univ.filter (fun t : Fin k → Bool => t i = false),
        sgn p (Function.update t i (!t i)) * f (Function.update t i (!t i)) := by
    refine Finset.sum_nbij' (fun t => Function.update t i (!t i))
      (fun t => Function.update t i (!t i)) ?_ ?_ ?_ ?_ ?_
    · intro t ht
      simp only [mem_filter, mem_univ, true_and] at ht ⊢
      simp [ht]
    · intro t ht
      simp only [mem_filter, mem_univ, true_and] at ht ⊢
      simp [ht]
    · intro t _
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [Function.update_of_ne hj]
    · intro t _
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [Function.update_of_ne hj]
    · intro t _
      congr 2 <;> funext j <;> by_cases hj : j = i <;> simp [hj, Function.update_of_ne]
  rw [h, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [sgn_flip, hf]
  ring

theorem alt_const (hk : 1 ≤ k) (c : ZMod p) : alt p (fun _ : Fin k → Bool => c) = 0 :=
  alt_eq_zero_of_indep _ ⟨0, hk⟩ (fun _ => rfl)

/-- The conjunction of all bits. -/
def andF (p k : ℕ) (t : Fin k → Bool) : ZMod p := if ∀ i, t i = true then 1 else 0

theorem alt_and : alt p (andF p k) = 1 := by
  unfold alt andF
  rw [Finset.sum_eq_single (fun _ => true)]
  · simp [sgn]
  · intro t _ ht
    have : ¬ ∀ i, t i = true := fun h => ht (funext h)
    rw [ite_eq_right this, mul_zero]
  · intro h; exact absurd (mem_univ _) h

theorem alt_linear (f g : (Fin k → Bool) → ZMod p) (a b : ZMod p) :
    alt p (fun t => a * f t + b * g t) = a * alt p f + b * alt p g := by
  unfold alt
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

/-- **Degree below `k` kills the alternating sum.** -/
theorem alt_eq_zero {D : ℕ} (hD : D < k) {f : (Fin k → Bool) → ZMod p} (hf : Deg p k D f) :
    alt p f = 0 := by
  classical
  obtain ⟨P, hP, hfP⟩ := hf
  have h1 : alt p f = ∑ d ∈ P.support, P.coeff d *
      alt p (fun t => ∏ i, bit p (t i) ^ d i) := by
    unfold alt
    simp only [hfP, eval_eq', Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun t _ => ?_
    ring
  rw [h1]
  refine Finset.sum_eq_zero fun d hd => ?_
  have hdeg := le_totalDegree hd
  obtain ⟨i, hi⟩ : ∃ i, d i = 0 := by
    by_contra hcon
    push Not at hcon
    have h2 : k ≤ d.sum (fun _ e => e) := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      calc k = ∑ _i : Fin k, 1 := by simp
        _ ≤ ∑ i, d i := Finset.sum_le_sum fun i _ => Nat.one_le_iff_ne_zero.2 (hcon i)
    omega
  rw [alt_eq_zero_of_indep _ i, mul_zero]
  intro t
  rw [← Finset.mul_prod_erase _ _ (mem_univ i), ← Finset.mul_prod_erase _ _ (mem_univ i), hi,
    pow_zero, pow_zero]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (ne_of_mem_erase hj)]

/-! ### Digits -/

/-- The `i`-th base-`p` digit of `v`, in `ZMod p`. -/
def digit (p : ℕ) {e : ℕ} (i : ℕ) (v : ZMod (p ^ e)) : ZMod p := ((v.val / p ^ i : ℕ) : ZMod p)

/-- Every base-`p` digit of `F` has degree at most `D`. -/
def DigDeg (p e k D : ℕ) (F : (Fin k → Bool) → ZMod (p ^ e)) : Prop :=
  ∀ i < e, Deg p k D (fun t => digit p i (F t))

/-- The factor by which one layer of gates multiplies the digit degree:
`e² (p - 1) p ^ (e - 1) (p - 1)`. -/
def gateK (p e : ℕ) : ℕ := e ^ 2 * ((p - 1) * (p ^ (e - 1) * (p - 1)))

theorem DigDeg.mono {e D D' : ℕ} {F : (Fin k → Bool) → ZMod (p ^ e)} (h : DigDeg p e k D F)
    (hD : D ≤ D') : DigDeg p e k D' F := fun i hi => (h i hi).mono hD

theorem DigDeg.congr {e D : ℕ} {F G : (Fin k → Bool) → ZMod (p ^ e)} (h : DigDeg p e k D F)
    (hFG : ∀ t, F t = G t) : DigDeg p e k D G :=
  fun i hi => (h i hi).congr fun t => by rw [hFG]

theorem digDeg_const {e : ℕ} (c : ZMod (p ^ e)) : DigDeg p e k 0 (fun _ => c) :=
  fun _ _ => deg_const _

theorem digDeg_local [Fact p.Prime] {e : ℕ} (Q : Finset (Fin k)) (F : (Fin k → Bool) → ZMod (p ^ e))
    (hF : ∀ t t', (∀ i ∈ Q, t i = t' i) → F t = F t') : DigDeg p e k Q.card F :=
  fun _ _ => deg_local Q _ (fun t t' h => by rw [hF t t' h])

theorem mod_pow_expand (p n : ℕ) : ∀ e, n % p ^ e = ∑ i ∈ range e, p ^ i * (n / p ^ i % p)
  | 0 => by simp [Nat.mod_one]
  | e + 1 => by rw [Nat.mod_pow_succ, mod_pow_expand p n e, sum_range_succ]

theorem digit_count (p x : ℕ) (hx : x < p) :
    (∑ c : Fin (p - 1), if c.1 + 1 ≤ x then 1 else 0) = x := by
  rw [Fin.sum_univ_eq_sum_range (fun c => if c + 1 ≤ x then 1 else 0), Finset.sum_boole,
    Nat.cast_id]
  have h : (range (p - 1)).filter (fun c => c + 1 ≤ x) = range x := by
    ext c
    simp only [mem_filter, mem_range]
    omega
  rw [h, card_range]

/-- The `j`-th digit of `S` is `C(S, p ^ j)` modulo `p` (Lucas' theorem). -/
theorem div_pow_modEq_choose [Fact p.Prime] : ∀ (j S : ℕ), S / p ^ j ≡ S.choose (p ^ j) [MOD p]
  | 0, S => by rw [pow_zero, Nat.div_one, Nat.choose_one_right]
  | j + 1, S => by
    have hp1 : 0 < p := (Fact.out : p.Prime).pos
    have h1 := (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := S) (k := p ^ (j + 1))
      (p := p))
    have h2 : p ^ (j + 1) % p = 0 := by rw [pow_succ]; exact Nat.mul_mod_left _ _
    have h3 : p ^ (j + 1) / p = p ^ j := by rw [pow_succ]; exact Nat.mul_div_cancel _ hp1
    rw [h2, h3, Nat.choose_zero_right, one_mul] at h1
    have h4 : S / p ^ (j + 1) = S / p / p ^ j := by
      rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm]
    rw [h4]
    exact (div_pow_modEq_choose j (S / p)).trans h1.symm

/-- `C(|{j : β j}|, m)` is the elementary symmetric polynomial of degree `m` in the bits. -/
theorem choose_count {J : Type} [Fintype J] [DecidableEq J] (β : J → Bool) (m : ℕ) :
    (((∑ j, if β j = true then 1 else 0 : ℕ).choose m : ℕ) : ZMod p) =
      ∑ A ∈ powersetCard m univ, ∏ j ∈ A, bit p (β j) := by
  have h1 : ∀ A : Finset J, ∏ j ∈ A, bit p (β j) = if ∀ j ∈ A, β j = true then 1 else 0 := by
    intro A
    unfold bit
    convert Finset.prod_boole (M₀ := ZMod p) (s := A) (p := fun j => β j = true)
  simp only [h1]
  rw [Finset.sum_boole, Finset.sum_boole, Nat.cast_id]
  congr 1
  have h2 : (powersetCard m univ).filter (fun A : Finset J => ∀ j ∈ A, β j = true) =
      powersetCard m (univ.filter (fun j => β j = true)) := by
    ext A
    simp only [mem_filter, mem_powersetCard, subset_iff, mem_univ, true_and]
    tauto
  rw [h2, card_powersetCard]

section Gate

variable {ι : Type} [Fintype ι] {e : ℕ}

/-- The bit `[digit_i (F s) ≥ c + 1]`. -/
def gbit (F : ι → (Fin k → Bool) → ZMod (p ^ e)) (i : ℕ) (t : Fin k → Bool)
    (sc : ι × Fin (p - 1)) : Bool :=
  decide (sc.2.1 + 1 ≤ (F sc.1 t).val / p ^ i % p)

/-- The number of bits `gbit F i t` that are set. -/
def gcount (F : ι → (Fin k → Bool) → ZMod (p ^ e)) (i : ℕ) (t : Fin k → Bool) : ℕ :=
  ∑ sc, if gbit F i t sc = true then 1 else 0

omit [Fintype ι] in
theorem gbit_deg [Fact p.Prime] {D : ℕ} (F : ι → (Fin k → Bool) → ZMod (p ^ e))
    (hF : ∀ s, DigDeg p e k D (F s)) (i : ℕ) (hi : i < e) (sc : ι × Fin (p - 1)) :
    Deg p k ((p - 1) * D) (fun t => bit p (gbit F i t sc)) := by
  refine ((hF sc.1 i hi).comp1 (fun y => if sc.2.1 + 1 ≤ y.val then 1 else 0)).congr
    fun t => ?_
  simp only [digit, ZMod.val_natCast, gbit, bit, decide_eq_true_eq]

omit [Fintype ι] in
theorem gval [hp : Fact p.Prime] [NeZero (p ^ e)] (F : ι → (Fin k → Bool) → ZMod (p ^ e))
    (s : ι) (t : Fin k → Bool) : (F s t).val =
      ∑ i ∈ range e, p ^ i * ∑ c : Fin (p - 1), if gbit F i t (s, c) = true then 1 else 0 := by
  have h := mod_pow_expand p (F s t).val e
  rw [Nat.mod_eq_of_lt (ZMod.val_lt (F s t))] at h
  rw [h]
  refine sum_congr rfl fun i _ => ?_
  congr 1
  rw [← digit_count p ((F s t).val / p ^ i % p) (Nat.mod_lt _ hp.out.pos)]
  refine sum_congr rfl fun c _ => ?_
  simp only [gbit, decide_eq_true_eq]

theorem gsum [Fact p.Prime] [NeZero (p ^ e)] (F : ι → (Fin k → Bool) → ZMod (p ^ e))
    (t : Fin k → Bool) : (∑ s, F s t) =
      ∑ i ∈ range e, (p : ZMod (p ^ e)) ^ i * ((gcount F i t : ℕ) : ZMod (p ^ e)) := by
  have h1 : (∑ s, F s t) = ∑ s, (((F s t).val : ℕ) : ZMod (p ^ e)) :=
    sum_congr rfl fun s _ => (ZMod.natCast_zmod_val _).symm
  rw [h1]
  simp only [gval F _ t, gcount, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, Fintype.sum_prod_type]

/-- The sum modulo `p ^ e` as a function of the digits of the counts. -/
def gPsi (p e : ℕ) (x : Fin e × Fin e → ZMod p) : ZMod (p ^ e) :=
  ∑ i : Fin e, (p : ZMod (p ^ e)) ^ (i : ℕ) *
    ((∑ j : Fin e, p ^ (j : ℕ) * (x (i, j)).val : ℕ) : ZMod (p ^ e))

theorem gsum_psi [Fact p.Prime] [NeZero (p ^ e)] (F : ι → (Fin k → Bool) → ZMod (p ^ e))
    (t : Fin k → Bool) : (∑ s, F s t) =
      gPsi p e (fun ij => ((gcount F ij.1 t / p ^ (ij.2 : ℕ) : ℕ) : ZMod p)) := by
  rw [gsum F t]
  unfold gPsi
  simp only [ZMod.val_natCast]
  rw [← Fin.sum_univ_eq_sum_range (fun i => (p : ZMod (p ^ e)) ^ i *
    ((gcount F i t : ℕ) : ZMod (p ^ e)))]
  refine sum_congr rfl fun i _ => ?_
  congr 1
  rw [← ZMod.natCast_mod (gcount F i t), mod_pow_expand p (gcount F i t) e,
    ← Fin.sum_univ_eq_sum_range (fun j => p ^ j * (gcount F i t / p ^ j % p))]

theorem gdig_deg [hp : Fact p.Prime] [DecidableEq ι] {D : ℕ}
    (F : ι → (Fin k → Bool) → ZMod (p ^ e)) (hF : ∀ s, DigDeg p e k D (F s))
    (ij : Fin e × Fin e) : Deg p k (p ^ (e - 1) * ((p - 1) * D))
      (fun t => ((gcount F ij.1 t / p ^ (ij.2 : ℕ) : ℕ) : ZMod p)) := by
  have h1 : ∀ t, ((gcount F ij.1 t / p ^ (ij.2 : ℕ) : ℕ) : ZMod p) =
      ∑ A ∈ powersetCard (p ^ (ij.2 : ℕ)) univ, ∏ sc ∈ A, bit p (gbit F ij.1 t sc) := by
    intro t
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 (div_pow_modEq_choose _ _)]
    exact choose_count (gbit F ij.1 t) _
  refine (deg_sum _ _ (fun A hA => ?_)).congr fun t => (h1 t).symm
  have h2 := deg_prod A (fun sc t => bit p (gbit F ij.1 t sc))
    (fun sc _ => gbit_deg F hF ij.1 ij.1.2 sc)
  rw [(mem_powersetCard.1 hA).2] at h2
  exact h2.mono (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.out.pos (by omega)))

/-- **One layer of gates.**  If every summand has digit degree at most `D`, then every function
of the sum has digit degree at most `gateK p e * D`. -/
theorem DigDeg.gate [hp : Fact p.Prime] [DecidableEq ι] {D : ℕ}
    (F : ι → (Fin k → Bool) → ZMod (p ^ e)) (hF : ∀ s, DigDeg p e k D (F s))
    (ψ : ZMod (p ^ e) → ZMod (p ^ e)) :
    DigDeg p e k (gateK p e * D) (fun t => ψ (∑ s, F s t)) := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  intro i _
  have h := Deg.comp (ι := Fin e × Fin e) (D := p ^ (e - 1) * ((p - 1) * D))
    (fun (ij : Fin e × Fin e) (t : Fin k → Bool) => ((gcount F ij.1 t / p ^ (ij.2 : ℕ) : ℕ) : ZMod p))
    (gdig_deg F hF) (fun x => digit p i (ψ (gPsi p e x)))
  have hle : Fintype.card (Fin e × Fin e) * ((p - 1) * (p ^ (e - 1) * ((p - 1) * D))) ≤
      gateK p e * D := by
    rw [Fintype.card_prod, Fintype.card_fin, gateK]
    exact le_of_eq (by ring)
  refine (h.mono hle).congr fun t => ?_
  show digit p i (ψ (gPsi p e _)) = digit p i (ψ (∑ s, F s t))
  rw [← gsum_psi F t]

end Gate

end Degree

end DepthThree

#print axioms DepthThree.Degree.alt_eq_zero
#print axioms DepthThree.Degree.Deg.comp
#print axioms DepthThree.Degree.deg_local
#print axioms DepthThree.Degree.DigDeg.gate
