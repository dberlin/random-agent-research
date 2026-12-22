import Mathlib
import S4Word

/-!
# Proposition 4: functions constant on the cosets of `V` with `O(n^{3/2})` wires

A function `f : S4 → Bool` that is constant on every coset of the Klein four-group depends only
on the image of its argument in `S4 / V ≅ S3`.  We write this image as a pair
`(qx g, qt g) ∈ ZMod 3 × ZMod 2` (the maps `z ↦ x + (-1)^t z` of `F₃`), and compute
`f (w₁ ⋯ wₙ)` by a circuit of depth three over `ZMod 6` with `1`-local input wires and at most
`2 n β + n + (6 β² + 2 β + 2)(2 β + 4)` wires, where `n ≤ β²` (`prop4`, and `prop4_ceil` with
`β = ⌈√n⌉`).

The construction is that of Section 6 of the paper: blocks of `β` consecutive positions, bottom
gates for the prefix parities inside a block, before a block and of the whole word, one middle
gate per term of the expansion of `f'(r, Θ)` as a polynomial over `F₃`, and a top gate that sums
`4 · (value of the term)`.

This file: the algebra (the quotient map, the product formula, the expansion).
-/

namespace DepthThree

open Finset

/-! ### The quotient `S4 → S3` -/

/-- `(-1)^t ∈ F₃`. -/
def sgn2 (t : ZMod 2) : ZMod 3 := if t = 0 then 1 else -1

theorem sgn2_add : ∀ a b : ZMod 2, sgn2 (a + b) = sgn2 a * sgn2 b := by decide
theorem sgn2_zero : sgn2 0 = 1 := rfl
theorem sgn2_sq : ∀ a : ZMod 2, sgn2 a * sgn2 a = 1 := by decide

/-- The sign part of the image in `S3`. -/
def qt (g : S4) : ZMod 2 := if S g = 0 then 0 else 1

/-- The translation part of the image in `S3`. -/
def qx (g : S4) : ZMod 3 := ((c' g).val : ZMod 3)

theorem qt_one : qt 1 = 0 := by decide
theorem qx_one : qx 1 = 0 := by decide

set_option maxRecDepth 100000 in
theorem qt_mul : ∀ h g : S4, qt (h * g) = qt h + qt g := by decide +kernel

set_option maxRecDepth 100000 in
theorem qx_mul : ∀ h g : S4, qx (h * g) = qx h + sgn2 (qt h) * qx g := by decide +kernel

set_option maxRecDepth 100000 in
/-- The kernel of `g ↦ (qx g, qt g)` is the Klein four-group. -/
theorem q_ker : ∀ g h : S4, qt g = qt h → qx g = qx h → ∃ k ∈ V4, h = g * k := by
  decide +kernel

/-! ### The product of a word -/

theorem qt_pre (u : ℕ → S4) (k : ℕ) : qt (pre u k) = ∑ j ∈ range k, qt (u j) := by
  induction k with
  | zero => simp [pre, qt_one]
  | succ k ih => rw [pre, qt_mul, ih, sum_range_succ]

theorem qx_pre (u : ℕ → S4) (k : ℕ) :
    qx (pre u k) = ∑ j ∈ range k, sgn2 (∑ i ∈ range j, qt (u i)) * qx (u j) := by
  induction k with
  | zero => simp [pre, qx_one]
  | succ k ih => rw [pre, qx_mul, ih, sum_range_succ, qt_pre]

/-- The prefix parity before position `j` of a word. -/
def preT {n : ℕ} (w : Fin n → S4) (j : Fin n) : ZMod 2 :=
  ∑ i : Fin n, if i < j then qt (w i) else 0

theorem sum_range_ext {n : ℕ} (w : Fin n → S4) (j : ℕ) (hj : j ≤ n) :
    ∑ i ∈ range j, qt (ext w i) = ∑ i : Fin n, if i.val < j then qt (w i) else 0 := by
  calc ∑ i ∈ range j, qt (ext w i) = ∑ i ∈ range n, if i < j then qt (ext w i) else 0 := by
        rw [← sum_filter, show (range n).filter (· < j) = range j by
          ext i; simp only [mem_filter, mem_range]; omega]
    _ = ∑ i : Fin n, if i.val < j then qt (ext w i) else 0 :=
        (Fin.sum_univ_eq_sum_range (fun i => if i < j then qt (ext w i) else 0) n).symm
    _ = _ := sum_congr rfl (fun i _ => by simp [ext, i.2])

theorem qt_prod {n : ℕ} (w : Fin n → S4) : qt (List.ofFn w).prod = ∑ i, qt (w i) := by
  rw [← pre_ext_full, qt_pre, sum_range_ext w n le_rfl]
  simp

theorem qx_prod {n : ℕ} (w : Fin n → S4) :
    qx (List.ofFn w).prod = ∑ j, sgn2 (preT w j) * qx (w j) := by
  rw [← pre_ext_full, qx_pre]
  rw [← Fin.sum_univ_eq_sum_range (fun j => sgn2 (∑ i ∈ range j, qt (ext w i)) * qx (ext w j)) n]
  apply sum_congr rfl
  intro j _
  rw [sum_range_ext w j j.2.le]
  simp only [ext, j.2, dite_true, preT, Fin.lt_def]

/-! ### Interpolation over `F₃` -/

theorem interp3 (φ : ZMod 3 → ZMod 3) (x : ZMod 3) :
    φ x = φ 0 + (φ 2 - φ 1) * x + (2 * φ 1 - φ 0 - φ 2) * x ^ 2 := by
  have key : ∀ a b c : ZMod 3,
      c = a + (c - b) * 2 + (2 * b - a - c) * 2 ^ 2 ∧
        (b = a + (c - b) * 1 + (2 * b - a - c) * 1 ^ 2 ∧
          a = a + (c - b) * 0 + (2 * b - a - c) * 0 ^ 2) := by
    decide
  fin_cases x
  · exact (key (φ 0) (φ 1) (φ 2)).2.2
  · exact (key (φ 0) (φ 1) (φ 2)).2.1
  · exact (key (φ 0) (φ 1) (φ 2)).1

theorem interp2 (a : ZMod 2 → ZMod 3) (t : ZMod 2) :
    a t = 2 * (a 0 + a 1) + 2 * (a 0 - a 1) * sgn2 t := by
  have key : ∀ a0 a1 : ZMod 3, a0 = 2 * (a0 + a1) + 2 * (a0 - a1) * 1 ∧
      a1 = 2 * (a0 + a1) + 2 * (a0 - a1) * (-1) := by decide
  fin_cases t
  · exact (key (a 0) (a 1)).1
  · exact (key (a 0) (a 1)).2

/-- The coefficient of `x ^ e` in the interpolation of `φ`. -/
def lcoef (φ : ZMod 3 → ZMod 3) : Fin 3 → ZMod 3 :=
  ![φ 0, φ 2 - φ 1, 2 * φ 1 - φ 0 - φ 2]

/-- The coefficient of `(-1)^(ε Θ) x ^ e` in the expansion of `F x Θ`. -/
def tcoef (F : ZMod 3 → ZMod 2 → ZMod 3) (e : Fin 3) (ε : ZMod 2) : ZMod 3 :=
  if ε = 0 then 2 * (lcoef (fun x => F x 0) e + lcoef (fun x => F x 1) e)
  else 2 * (lcoef (fun x => F x 0) e - lcoef (fun x => F x 1) e)

theorem expand (F : ZMod 3 → ZMod 2 → ZMod 3) (x : ZMod 3) (t : ZMod 2) :
    F x t = ∑ ε : ZMod 2, ∑ e : Fin 3, tcoef F e ε * sgn2 (ε * t) * x ^ (e : ℕ) := by
  have h1 : ∀ s : ZMod 2, F x s = ∑ e : Fin 3, lcoef (fun x => F x s) e * x ^ (e : ℕ) := by
    intro s
    rw [interp3 (fun x => F x s) x, Fin.sum_univ_three]
    simp [lcoef]
  have hsum : ∀ g : ZMod 2 → ZMod 3, ∑ ε, g ε = g 0 + g 1 := fun g => Fin.sum_univ_two g
  rw [hsum]
  rw [interp2 (fun s => F x s) t, h1 0, h1 1, Fin.sum_univ_three, Fin.sum_univ_three,
    Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [tcoef, zero_mul, one_mul, sgn2_zero, ite_true, show (1 : ZMod 2) ≠ 0 by decide,
    ite_false]
  ring

/-! ### Blocks -/

section blocks

variable {n β : ℕ} (hβ : n ≤ β * β)

include hβ in
theorem div_lt_of_le_sq {j : ℕ} (hj : j < n) : j / β < β := by
  have hβ0 : 0 < β := by
    rcases Nat.eq_zero_or_pos β with h | h
    · subst h; simp at hβ; omega
    · exact h
  exact (Nat.div_lt_iff_lt_mul hβ0).2 (lt_of_lt_of_le hj hβ)

/-- The block of a position: `⌊j / β⌋`. -/
def blk (j : Fin n) : Fin β := ⟨j.val / β, div_lt_of_le_sq hβ j.2⟩

/-- The parity of the positions before block `b`. -/
def thetaB (w : Fin n → S4) (b : Fin β) : ZMod 2 :=
  ∑ i : Fin n, if blk hβ i < b then qt (w i) else 0

/-- The parity of the earlier positions in the block of `j`. -/
def vIn (w : Fin n → S4) (j : Fin n) : ZMod 2 :=
  ∑ i : Fin n, if blk hβ i = blk hβ j ∧ i < j then qt (w i) else 0

/-- The signed sum of the translations in block `b`. -/
def Rblk (w : Fin n → S4) (b : Fin β) : ZMod 3 :=
  ∑ j : Fin n, if blk hβ j = b then sgn2 (vIn hβ w j) * qx (w j) else 0

theorem preT_split (w : Fin n → S4) (j : Fin n) :
    preT w j = thetaB hβ w (blk hβ j) + vIn hβ w j := by
  unfold preT thetaB vIn
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have h1 : i < j → blk hβ i ≤ blk hβ j := fun h =>
    Fin.le_def.2 (Nat.div_le_div_right (Fin.le_def.1 h.le))
  have h2 : blk hβ i < blk hβ j → i < j := fun h =>
    Fin.lt_def.2 (Nat.lt_of_div_lt_div (Fin.lt_def.1 h))
  by_cases hij : i < j
  · rcases lt_or_eq_of_le (h1 hij) with h | h
    · simp [hij, h, ne_of_lt h]
    · simp [hij, h]
  · have : ¬ blk hβ i < blk hβ j := fun h => hij (h2 h)
    simp [hij, this]

theorem qx_prod_blocks (w : Fin n → S4) :
    qx (List.ofFn w).prod = ∑ b : Fin β, sgn2 (thetaB hβ w b) * Rblk hβ w b := by
  rw [qx_prod]
  simp only [Rblk, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [preT_split hβ w j, sgn2_add]
  simp only [mul_ite, mul_zero]
  rw [sum_ite_eq]
  simp only [mem_univ, ite_true]
  ring

end blocks

/-! ### The terms of the expansion -/

/-- The kind of a term: the constant term, a linear term for one block, or one of the three
squares for an ordered pair of blocks. -/
abbrev Kind (β : ℕ) := Unit ⊕ Fin β ⊕ (Fin β × Fin β × Fin 3)

/-- A term: a sign exponent `ε` and a kind. -/
abbrev Tm (β : ℕ) := ZMod 2 × Kind β

/-- The exponent `e` of a term. -/
def kex {β : ℕ} : Kind β → Fin 3
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 2

/-- The (at most two) blocks whose sums form `Λ`. -/
def klam {β : ℕ} : Kind β → Fin 2 → Option (Fin β)
  | Sum.inl _ => fun _ => none
  | Sum.inr (Sum.inl b) => ![some b, none]
  | Sum.inr (Sum.inr (b, b', k)) =>
      ![if k = 2 then some b' else some b, if k = 0 then some b' else none]

/-- The (at most two) blocks whose prefix parities enter the sign. -/
def ksg {β : ℕ} : Kind β → Fin 2 → Option (Fin β)
  | Sum.inl _ => fun _ => none
  | Sum.inr (Sum.inl b) => ![some b, none]
  | Sum.inr (Sum.inr (b, b', _)) => ![some b, some b']

/-- The constant `2, -2, -2` of the three squares in `a b = 2 ((a + b)² - a² - b²)`. -/
def kcc {β : ℕ} : Kind β → ZMod 3
  | Sum.inr (Sum.inr (_, _, k)) => if k = 0 then 2 else -2
  | _ => 1

def optT {β : ℕ} (θ : Fin β → ZMod 2) : Option (Fin β) → ZMod 2
  | none => 0
  | some b => θ b

def optR {β : ℕ} (R : Fin β → ZMod 3) : Option (Fin β) → ZMod 3
  | none => 0
  | some b => R b

/-- The sign exponent of a term. -/
def tP {β : ℕ} (θ : Fin β → ZMod 2) (Θ : ZMod 2) (τ : Tm β) : ZMod 2 :=
  τ.1 * Θ + ∑ k : Fin 2, optT θ (ksg τ.2 k)

/-- The sum `Λ` of a term. -/
def tL {β : ℕ} (R : Fin β → ZMod 3) (τ : Tm β) : ZMod 3 :=
  ∑ k : Fin 2, optR R (klam τ.2 k)

/-- The value of a term as a function of its sign exponent and its sum. -/
def tfun {β : ℕ} (F : ZMod 3 → ZMod 2 → ZMod 3) (τ : Tm β) (p : ZMod 2) (L : ZMod 3) : ZMod 3 :=
  tcoef F (kex τ.2) τ.1 * kcc τ.2 * sgn2 p * L ^ (kex τ.2 : ℕ)

theorem prod_eq_sq_terms : ∀ a b : ZMod 3,
    a * b = 2 * (a + b) ^ 2 + (-2) * a ^ 2 + (-2) * b ^ 2 := by decide

/-- **The expansion.**  The values of all terms add up to `F r Θ` with
`r = ∑_b (-1)^(θ_b) R_b`. -/
theorem sum_tfun {β : ℕ} (F : ZMod 3 → ZMod 2 → ZMod 3) (θ : Fin β → ZMod 2)
    (R : Fin β → ZMod 3) (Θ : ZMod 2) :
    ∑ τ : Tm β, tfun F τ (tP θ Θ τ) (tL R τ) = F (∑ b, sgn2 (θ b) * R b) Θ := by
  set r := ∑ b, sgn2 (θ b) * R b with hr
  rw [expand F _ Θ, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro ε _
  have h0 : ∑ u : Unit, tfun F (ε, (Sum.inl u : Kind β)) (tP θ Θ (ε, Sum.inl u)) (tL R (ε, Sum.inl u)) =
      tcoef F 0 ε * sgn2 (ε * Θ) * r ^ ((0 : Fin 3) : ℕ) := by
    simp [tfun, tP, tL, kex, ksg, klam, kcc, optT, optR]
  have h1 : ∑ b : Fin β, tfun F (ε, Sum.inr (Sum.inl b)) (tP θ Θ (ε, Sum.inr (Sum.inl b)))
      (tL R (ε, Sum.inr (Sum.inl b))) = tcoef F 1 ε * sgn2 (ε * Θ) * r ^ ((1 : Fin 3) : ℕ) := by
    simp only [tfun, tP, tL, kex, ksg, klam, kcc, optT, optR, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, add_zero, sgn2_add, mul_one,
      Fin.isValue, Fin.val_one, pow_one, hr, mul_sum]
    apply sum_congr rfl
    intro b _
    ring
  have h2 : ∑ p : Fin β × Fin β × Fin 3, tfun F (ε, Sum.inr (Sum.inr p))
      (tP θ Θ (ε, Sum.inr (Sum.inr p))) (tL R (ε, Sum.inr (Sum.inr p))) =
      tcoef F 2 ε * sgn2 (ε * Θ) * r ^ ((2 : Fin 3) : ℕ) := by
    simp only [tfun, tP, tL, kex, ksg, klam, kcc, optT, optR, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, sgn2_add, Fintype.sum_prod_type,
      Fin.sum_univ_three]
    simp only [Fin.isValue, Fin.val_two, show (1 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 2 by decide, ite_true, ite_false, add_zero]
    rw [hr, sq (∑ b, sgn2 (θ b) * R b), sum_mul_sum, mul_sum]
    apply sum_congr rfl
    intro b _
    rw [mul_sum]
    apply sum_congr rfl
    intro b' _
    rw [show sgn2 (θ b) * R b * (sgn2 (θ b') * R b') =
      sgn2 (θ b) * sgn2 (θ b') * (R b * R b') by ring, prod_eq_sq_terms (R b) (R b')]
    ring
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_three, h0, h1, h2]
  ring

end DepthThree
