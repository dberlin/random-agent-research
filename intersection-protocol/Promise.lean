import Mathlib

/-!
# Coloured patterns under a promise: the finite core of the protocol (Section 5)

A pool of coloured labels (patterns) carries, during a phase, frozen weights in which each
colour has weight `1/2`. The potential of a pool is the product of the numbers of labels of the
two colours.

* `loss_mul`, `frac_loss`, `potential_step`: if a phase removes weight at least `a` (counted
  from the start of the phase), the potential is multiplied by at most `1 - a`;
  `potential_init`: the initial potential is at most `d² / 4`.
* `phases_le`, `phases_le_packing`: if the potential stays at least `1` for `k` phases, then
  `k a ≤ log Φ₀`, and with `a = 1/(4(B+1))`, `Φ₀ = d²/4`, `k ≤ 8 (B+1) ln (d/2)`;
  `promise_bits`: the total number of bits.
* `forbidden_sum`, `greedy`: the greedy packing. If every label is light (its neighbourhood,
  the labels whose petal meets its petal, has weight `< a`) and each colour has weight
  `> (2q - 1) a`, then any sequence of at most `2q` colours is realised by labels with pairwise
  disjoint petals (a label with an empty petal may be used repeatedly).
* `IsWitness`: a packing witness with core `T` and `q` labels of each colour.
  `light_witness` and `light_loss`: the last step of a phase. If there is no witness with
  `B + 1` labels of each colour, discarding the heavy labels loses weight at least
  `1/(4(B+1))`.
* `rect_disjoint_le`: a rectangle `A × B` of subsets of `G` in which no pair meets in exactly
  one element contains at most `2 ^ |G|` disjoint pairs (the counting lemma behind the lower
  bound `D ≥ B log₂ (3/2)`).

Not formalized here: the protocol itself as a protocol tree (its correctness on promised inputs
and its cost), the step from `rect_disjoint_le` to the lower bound for protocols, and the
randomized and rank bounds of Section 5.
-/

namespace IntersectionProtocol

open Finset

/-! ## Weight loss and the number of phases -/

/-- `(1 - x)(1 - y) ≤ 1 - (x + y)/2` for `x, y ∈ [0, 1]`. -/
theorem loss_mul (x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (1 - x) * (1 - y) ≤ 1 - (x + y) / 2 := by
  nlinarith [mul_le_mul_of_nonneg_left hy1 hx0, mul_le_mul_of_nonneg_right hx1 hy0]

/-- If the surviving fractions `f₀, f₁` of the two colours lose weight at least `a` in total
(each colour having weight `1/2`), their product is at most `1 - a`. -/
theorem frac_loss (f₀ f₁ a : ℝ) (h0 : 0 ≤ f₀) (h0' : f₀ ≤ 1) (h1 : 0 ≤ f₁) (h1' : f₁ ≤ 1)
    (ha : a ≤ (1 - f₀) / 2 + (1 - f₁) / 2) : f₀ * f₁ ≤ 1 - a := by
  have := loss_mul (1 - f₀) (1 - f₁) (by linarith) (by linarith) (by linarith) (by linarith)
  simp only [sub_sub_cancel] at this
  linarith

/-- The potential step: `b₀ b₁ ≤ (1 - a) a₀ a₁` when `b_c` of the `a_c` labels of colour `c`
survive and the weight lost is at least `a`. -/
theorem potential_step (a₀ a₁ b₀ b₁ : ℕ) (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (hb₀ : b₀ ≤ a₀)
    (hb₁ : b₁ ≤ a₁) (a : ℝ)
    (ha : a ≤ (1 - (b₀ : ℝ) / a₀) / 2 + (1 - (b₁ : ℝ) / a₁) / 2) :
    (b₀ * b₁ : ℝ) ≤ (1 - a) * (a₀ * a₁) := by
  have p₀ : (0 : ℝ) < a₀ := by exact_mod_cast ha₀
  have p₁ : (0 : ℝ) < a₁ := by exact_mod_cast ha₁
  have hf := frac_loss ((b₀ : ℝ) / a₀) ((b₁ : ℝ) / a₁) a (by positivity)
    ((div_le_one p₀).2 (by exact_mod_cast hb₀)) (by positivity)
    ((div_le_one p₁).2 (by exact_mod_cast hb₁)) ha
  have e : (b₀ * b₁ : ℝ) = ((b₀ : ℝ) / a₀ * ((b₁ : ℝ) / a₁)) * (a₀ * a₁) := by
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right hf (by positivity)

/-- The initial potential: `a₀ a₁ ≤ d² / 4` when `a₀ + a₁ = d`. -/
theorem potential_init (a₀ a₁ d : ℕ) (h : a₀ + a₁ = d) : (a₀ * a₁ : ℝ) ≤ (d : ℝ) ^ 2 / 4 := by
  have h' : (a₀ : ℝ) + a₁ = d := by exact_mod_cast h
  rw [← h']
  nlinarith [sq_nonneg ((a₀ : ℝ) - a₁)]

/-- If a quantity is multiplied by at most `1 - a` per phase, starts at most `Φ₀` and is still
at least `1` after `k` phases, then `k a ≤ log Φ₀`. -/
theorem phases_le (Φ : ℕ → ℝ) (a Φ₀ : ℝ) (ha1 : a ≤ 1) (h0 : Φ 0 ≤ Φ₀)
    (hstep : ∀ j, Φ (j + 1) ≤ (1 - a) * Φ j) (k : ℕ) (hk : 1 ≤ Φ k) :
    k * a ≤ Real.log Φ₀ := by
  have hpow : ∀ j, Φ j ≤ (1 - a) ^ j * Φ 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      calc Φ (j + 1) ≤ (1 - a) * Φ j := hstep j
        _ ≤ (1 - a) * ((1 - a) ^ j * Φ 0) := mul_le_mul_of_nonneg_left ih (by linarith)
        _ = (1 - a) ^ (j + 1) * Φ 0 := by ring
  have hk' := hk.trans (hpow k)
  have hpos : 0 < (1 - a) ^ k * Φ 0 := lt_of_lt_of_le one_pos hk'
  have hΦ0 : 0 < Φ 0 := by
    rcases (pow_nonneg (by linarith : (0 : ℝ) ≤ 1 - a) k).lt_or_eq with h | h
    · exact pos_of_mul_pos_right hpos h.le
    · rw [← h, zero_mul] at hpos; exact absurd hpos (lt_irrefl 0)
  have hΦ₀ : 0 < Φ₀ := lt_of_lt_of_le hΦ0 h0
  have hexp : (1 - a) ^ k ≤ Real.exp (-(k * a)) := by
    have h1 : 1 - a ≤ Real.exp (-a) := by linarith [Real.add_one_le_exp (-a)]
    calc (1 - a) ^ k ≤ Real.exp (-a) ^ k := pow_le_pow_left₀ (by linarith) h1 k
      _ = Real.exp (-(k * a)) := by rw [← Real.exp_nat_mul]; ring_nf
  have key : 1 ≤ Real.exp (-(k * a)) * Φ₀ :=
    calc (1 : ℝ) ≤ (1 - a) ^ k * Φ 0 := hk'
      _ ≤ (1 - a) ^ k * Φ₀ :=
          mul_le_mul_of_nonneg_left h0 (pow_nonneg (by linarith) k)
      _ ≤ Real.exp (-(k * a)) * Φ₀ := mul_le_mul_of_nonneg_right hexp hΦ₀.le
  have hl := Real.log_le_log one_pos key
  rw [Real.log_one, Real.log_mul (Real.exp_pos _).ne' hΦ₀.ne', Real.log_exp] at hl
  linarith

/-- The phase count with `a = 1/(4(B+1))` and initial potential at most `d²/4`:
`k ≤ 8 (B+1) ln (d/2)`. -/
theorem phases_le_packing (B d : ℕ) (Φ : ℕ → ℝ) (h0 : Φ 0 ≤ (d : ℝ) ^ 2 / 4)
    (hstep : ∀ j, Φ (j + 1) ≤ (1 - 1 / (4 * ((B : ℝ) + 1))) * Φ j) (k : ℕ) (hk : 1 ≤ Φ k) :
    (k : ℝ) ≤ 8 * ((B : ℝ) + 1) * Real.log ((d : ℝ) / 2) := by
  have hB : (0 : ℝ) < 4 * ((B : ℝ) + 1) := by positivity
  have ha1 : 1 / (4 * ((B : ℝ) + 1)) ≤ 1 := by
    rw [div_le_one hB]; have : (0 : ℝ) ≤ B := Nat.cast_nonneg B; linarith
  have h := phases_le Φ _ _ ha1 h0 hstep k hk
  have hsq : (d : ℝ) ^ 2 / 4 = ((d : ℝ) / 2) ^ 2 := by ring
  rw [hsq, Real.log_pow] at h
  have e : (k : ℝ) = (k * (1 / (4 * ((B : ℝ) + 1)))) * (4 * ((B : ℝ) + 1)) := by
    field_simp
  rw [e]
  have := mul_le_mul_of_nonneg_right h hB.le
  push_cast at this ⊢
  linarith

/-- The total number of bits: if the potential is still at least `1` after `k` phases (so that
at most `k + 1` phases are started) and a phase costs at most `2 L + 3` bits, the protocol uses
at most `(8 (B+1) ln (d/2) + 1)(2 L + 3)` bits. -/
theorem promise_bits (B d L : ℕ) (Φ : ℕ → ℝ) (h0 : Φ 0 ≤ (d : ℝ) ^ 2 / 4)
    (hstep : ∀ j, Φ (j + 1) ≤ (1 - 1 / (4 * ((B : ℝ) + 1))) * Φ j) (k : ℕ) (hk : 1 ≤ Φ k) :
    ((k : ℝ) + 1) * (2 * L + 3) ≤ (8 * ((B : ℝ) + 1) * Real.log ((d : ℝ) / 2) + 1) * (2 * L + 3) :=
  mul_le_mul_of_nonneg_right (by linarith [phases_le_packing B d Φ h0 hstep k hk])
    (by positivity)

/-! ## The greedy packing -/

section Greedy

variable {ι β : Type*} [DecidableEq ι] [DecidableEq β]

/-- The labels of `Q` whose petal meets the petal of some member of `l`. -/
def forbidden (Q : Finset ι) (petal : ι → Finset β) (l : List ι) : Finset ι :=
  Q.filter (fun A => ∃ S ∈ l, ¬ Disjoint (petal A) (petal S))

/-- The neighbourhood of `S` in `Q`: the labels whose petal meets the petal of `S`. -/
def nbhd (Q : Finset ι) (petal : ι → Finset β) (S : ι) : Finset ι :=
  Q.filter (fun A => ¬ Disjoint (petal A) (petal S))

theorem forbidden_sum (Q : Finset ι) (petal : ι → Finset β) (w : ι → ℚ) (a : ℚ)
    (hw : ∀ A ∈ Q, 0 ≤ w A) (hlight : ∀ S ∈ Q, ∑ A ∈ nbhd Q petal S, w A < a) :
    ∀ l : List ι, (∀ S ∈ l, S ∈ Q) → ∑ A ∈ forbidden Q petal l, w A ≤ l.length * a := by
  intro l
  induction l with
  | nil => intro _; simp [forbidden]
  | cons S l ih =>
    intro hl
    have hS : S ∈ Q := hl S List.mem_cons_self
    have ih' := ih (fun S' h => hl S' (List.mem_cons_of_mem _ h))
    have hsub : forbidden Q petal (S :: l) ⊆ nbhd Q petal S ∪ forbidden Q petal l := by
      intro A hA
      simp only [forbidden, mem_filter, List.mem_cons, exists_eq_or_imp] at hA
      simp only [forbidden, nbhd, mem_union, mem_filter]
      rcases hA.2 with h | h
      · exact Or.inl ⟨hA.1, h⟩
      · exact Or.inr ⟨hA.1, h⟩
    have hunion : nbhd Q petal S ∪ forbidden Q petal l ⊆ Q := by
      intro A hA
      rcases mem_union.1 hA with h | h
      · exact (mem_filter.1 h).1
      · exact (mem_filter.1 h).1
    have h1 : ∑ A ∈ forbidden Q petal (S :: l), w A ≤
        ∑ A ∈ nbhd Q petal S ∪ forbidden Q petal l, w A :=
      sum_le_sum_of_subset_of_nonneg hsub (fun A hA _ => hw A (hunion hA))
    have h2 := sum_union_inter (s₁ := nbhd Q petal S) (s₂ := forbidden Q petal l) (f := w)
    have h3 : 0 ≤ ∑ A ∈ nbhd Q petal S ∩ forbidden Q petal l, w A :=
      sum_nonneg (fun A hA => hw A ((mem_filter.1 (mem_inter.1 hA).1).1))
    have h4 := hlight S hS
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- **Greedy packing.** If every label of `Q` is light and each colour has weight greater than
`(2q - 1) a`, every sequence of at most `2q` colours is realised by a list of labels of `Q` with
pairwise disjoint petals. -/
theorem greedy (Q : Finset ι) (petal : ι → Finset β) (col : ι → Bool) (w : ι → ℚ) (a : ℚ)
    (q : ℕ) (ha : 0 ≤ a) (hw : ∀ A ∈ Q, 0 ≤ w A)
    (hlight : ∀ S ∈ Q, ∑ A ∈ nbhd Q petal S, w A < a)
    (hcol : ∀ c, (2 * q - 1 : ℚ) * a < ∑ A ∈ Q.filter (fun A => col A = c), w A) :
    ∀ cs : List Bool, cs.length ≤ 2 * q → ∃ l : List ι, l.map col = cs ∧ (∀ A ∈ l, A ∈ Q) ∧
      l.Pairwise (fun A A' => Disjoint (petal A) (petal A')) := by
  intro cs
  induction cs with
  | nil => intro _; exact ⟨[], rfl, by simp, List.Pairwise.nil⟩
  | cons c cs ih =>
    intro hlen
    simp only [List.length_cons] at hlen
    obtain ⟨l, hmap, hmem, hpw⟩ := ih (by omega)
    have hlenl : (l.length : ℚ) ≤ 2 * q - 1 := by
      have : l.length + 1 ≤ 2 * q := by
        rw [← List.length_map (f := col), hmap]; exact hlen
      have : (l.length : ℚ) + 1 ≤ 2 * q := by exact_mod_cast this
      linarith
    -- a label of colour `c` outside the forbidden set
    have hex : ∃ A ∈ Q.filter (fun A => col A = c), A ∉ forbidden Q petal l := by
      by_contra hne
      push Not at hne
      have hsub : Q.filter (fun A => col A = c) ⊆ forbidden Q petal l := hne
      have h1 : ∑ A ∈ Q.filter (fun A => col A = c), w A ≤ ∑ A ∈ forbidden Q petal l, w A :=
        sum_le_sum_of_subset_of_nonneg hsub (fun A hA _ => hw A (mem_filter.1 hA).1)
      have h2 := forbidden_sum Q petal w a hw hlight l hmem
      have h3 := hcol c
      have h4 : (l.length : ℚ) * a ≤ (2 * q - 1) * a := mul_le_mul_of_nonneg_right hlenl ha
      linarith
    obtain ⟨A, hA, hAf⟩ := hex
    rw [mem_filter] at hA
    refine ⟨A :: l, by simp [hmap, hA.2], ?_, ?_⟩
    · intro B hB
      rcases List.mem_cons.1 hB with rfl | h
      · exact hA.1
      · exact hmem B h
    · refine List.Pairwise.cons (fun S hS => ?_) hpw
      by_contra hd
      exact hAf (mem_filter.2 ⟨hA.1, S, hS, hd⟩)

end Greedy

/-! ## Packing witnesses and the last step of a phase -/

section Witness

variable {α : Type*} [DecidableEq α]

/-- A packing witness with core `T` and `q` labels of each colour: a list of labels of `P`
containing `T`, `q` of colour `false` followed by `q` of colour `true`, whose petals `A \ T`
are pairwise disjoint (at distinct positions; a label equal to `T` may be repeated). -/
def IsWitness (P : Finset (Finset α)) (col : Finset α → Bool) (T : Finset α) (q : ℕ)
    (l : List (Finset α)) : Prop :=
  (∀ A ∈ l, A ∈ P ∧ T ⊆ A) ∧ l.map col = List.replicate q false ++ List.replicate q true ∧
    l.Pairwise (fun A A' => Disjoint (A \ T) (A' \ T))

/-- If all labels of `Q ⊆ P` contain `T`, are light for `a = 1/(4q)`, and each colour has weight
greater than `1/2 - a` in `Q`, there is a witness with `q` labels of each colour. -/
theorem light_witness (P Q : Finset (Finset α)) (col : Finset α → Bool) (T : Finset α) (q : ℕ)
    (hq : 1 ≤ q) (w : Finset α → ℚ) (hw : ∀ A ∈ Q, 0 ≤ w A) (hQ : Q ⊆ P)
    (hT : ∀ A ∈ Q, T ⊆ A)
    (hlight : ∀ S ∈ Q, ∑ A ∈ Q.filter (fun A => ¬ Disjoint (A \ T) (S \ T)), w A < 1 / (4 * q))
    (hcol : ∀ c, 1 / 2 - 1 / (4 * q) < ∑ A ∈ Q.filter (fun A => col A = c), w A) :
    ∃ l, IsWitness P col T q l := by
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  have e : (2 * q - 1 : ℚ) * (1 / (4 * q)) = 1 / 2 - 1 / (4 * q) := by
    field_simp; ring
  obtain ⟨l, hmap, hmem, hpw⟩ := greedy Q (fun A => A \ T) col w (1 / (4 * q)) q (by positivity)
    hw hlight (fun c => by rw [e]; exact hcol c)
    (List.replicate q false ++ List.replicate q true) (by simp; omega)
  exact ⟨l, fun A hA => ⟨hQ (hmem A hA), hT A (hmem A hA)⟩, hmap, hpw⟩

/-- **The last step of a phase.** Let the weights `w` on a pool give each colour weight `1/2`,
let `Q₁` be the labels of the pool containing `T`, and let `Q₂` be the light labels of `Q₁`
(neighbourhood weight `< 1/(4(B+1))`). If `P` has no witness with `B + 1` labels of each colour,
then `Q₂` has weight at most `1 - 1/(4(B+1))`: discarding the heavy labels loses at least
`1/(4(B+1))`, counted from the start of the phase. -/
theorem light_loss (P pool : Finset (Finset α)) (col : Finset α → Bool) (T : Finset α) (B : ℕ)
    (w : Finset α → ℚ) (hw : ∀ A ∈ pool, 0 ≤ w A) (hpool : pool ⊆ P)
    (hhalf : ∀ c, ∑ A ∈ pool.filter (fun A => col A = c), w A = 1 / 2)
    (hno : ∀ T' l, ¬ IsWitness P col T' (B + 1) l) :
    ∑ A ∈ (pool.filter (T ⊆ ·)).filter (fun S => ∑ A ∈ (pool.filter (T ⊆ ·)).filter
        (fun A => ¬ Disjoint (A \ T) (S \ T)), w A < 1 / (4 * ((B : ℚ) + 1))), w A ≤
      1 - 1 / (4 * ((B : ℚ) + 1)) := by
  set Q₁ := pool.filter (T ⊆ ·) with hQ₁
  set a : ℚ := 1 / (4 * ((B : ℚ) + 1)) with ha
  set Q₂ := Q₁.filter (fun S => ∑ A ∈ Q₁.filter (fun A => ¬ Disjoint (A \ T) (S \ T)), w A < a)
    with hQ₂
  have hQ₂pool : Q₂ ⊆ pool := fun A h => (mem_filter.1 (mem_filter.1 h).1).1
  have hw₂ : ∀ A ∈ Q₂, 0 ≤ w A := fun A h => hw A (hQ₂pool h)
  by_contra hgt
  push Not at hgt
  have hcol : ∀ c, 1 / 2 - 1 / (4 * ((B + 1 : ℕ) : ℚ)) <
      ∑ A ∈ Q₂.filter (fun A => col A = c), w A := by
    intro c
    have hsplit := sum_filter_add_sum_filter_not Q₂ (fun A => col A = c) w
    have hother : ∑ A ∈ Q₂.filter (fun A => ¬ col A = c), w A ≤
        ∑ A ∈ pool.filter (fun A => col A = !c), w A := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro A hA
        rw [mem_filter] at hA ⊢
        refine ⟨hQ₂pool hA.1, ?_⟩
        cases h : col A <;> cases c <;> simp_all
      · intro A hA _; exact hw A (mem_filter.1 hA).1
    have := hhalf (!c)
    push_cast
    rw [← ha]
    linarith
  obtain ⟨l, hl⟩ := light_witness P Q₂ col T (B + 1) (by omega) w hw₂
    (hQ₂pool.trans hpool) (fun A h => (mem_filter.1 (mem_filter.1 h).1).2)
    (fun S hS => by
      have hS' := (mem_filter.1 hS).2
      have hle : ∑ A ∈ Q₂.filter (fun A => ¬ Disjoint (A \ T) (S \ T)), w A ≤
          ∑ A ∈ Q₁.filter (fun A => ¬ Disjoint (A \ T) (S \ T)), w A := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro A hA
          rw [mem_filter] at hA ⊢
          exact ⟨(mem_filter.1 hA.1).1, hA.2⟩
        · intro A hA _; exact hw A (mem_filter.1 (mem_filter.1 hA).1).1
      push_cast
      rw [← ha]
      exact lt_of_le_of_lt hle hS')
    hcol
  exact hno T l hl

/-! ## Rectangles avoiding singleton intersections -/

/-- **Rectangles avoiding singleton intersections** (the counting lemma behind the lower bound):
if no `a ∈ A`, `b ∈ B` meet in exactly one element, and all sets lie in `G`, then `A × B`
contains at most `2 ^ |G|` disjoint pairs. -/
theorem rect_disjoint_le (G : Finset α) : ∀ A B : Finset (Finset α), (∀ a ∈ A, a ⊆ G) →
    (∀ b ∈ B, b ⊆ G) → (∀ a ∈ A, ∀ b ∈ B, (a ∩ b).card ≠ 1) →
    ((A ×ˢ B).filter (fun p => Disjoint p.1 p.2)).card ≤ 2 ^ G.card := by
  induction G using Finset.induction_on with
  | empty =>
    intro A B hA hB _
    have hA1 : A.card ≤ 1 := by
      apply card_le_one.2
      intro a ha a' ha'
      rw [subset_empty.1 (hA a ha), subset_empty.1 (hA a' ha')]
    have hB1 : B.card ≤ 1 := by
      apply card_le_one.2
      intro b hb b' hb'
      rw [subset_empty.1 (hB b hb), subset_empty.1 (hB b' hb')]
    calc _ ≤ (A ×ˢ B).card := card_filter_le _ _
      _ = A.card * B.card := card_product _ _
      _ ≤ 1 * 1 := Nat.mul_le_mul hA1 hB1
      _ = 2 ^ (∅ : Finset α).card := by simp
  | insert e G he ih =>
    intro A B hA hB hsing
    have hsubG : ∀ a : Finset α, a ⊆ insert e G → a.erase e ⊆ G := by
      intro a h x hx
      rw [mem_erase] at hx
      rcases mem_insert.1 (h hx.2) with h' | h'
      · exact absurd h' hx.1
      · exact h'
    have hsubG' : ∀ a : Finset α, a ⊆ insert e G → e ∉ a → a ⊆ G := by
      intro a h hea
      have := hsubG a h
      rwa [erase_eq_of_notMem hea] at this
    have erase_inter : ∀ a b : Finset α, e ∉ b → a.erase e ∩ b = a ∩ b := by
      intro a b hb
      ext x
      simp only [mem_inter, mem_erase]
      constructor
      · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h, h'⟩
      · rintro ⟨h, h'⟩; exact ⟨⟨fun hx => hb (hx ▸ h'), h⟩, h'⟩
    -- the two smaller rectangles
    set A' := A.image (·.erase e)
    set B₀ := B.filter (e ∉ ·)
    set A₀ := A.filter (e ∉ ·)
    set B' := B.image (·.erase e)
    have h₁ := ih A' B₀
      (by intro a ha; obtain ⟨a₀, ha₀, rfl⟩ := mem_image.1 ha; exact hsubG a₀ (hA a₀ ha₀))
      (by intro b hb; rw [mem_filter] at hb; exact hsubG' b (hB b hb.1) hb.2)
      (by
        intro a ha b hb
        obtain ⟨a₀, ha₀, rfl⟩ := mem_image.1 ha
        rw [mem_filter] at hb
        rw [erase_inter a₀ b hb.2]
        exact hsing a₀ ha₀ b hb.1)
    have h₂ := ih A₀ B'
      (by intro a ha; rw [mem_filter] at ha; exact hsubG' a (hA a ha.1) ha.2)
      (by intro b hb; obtain ⟨b₀, hb₀, rfl⟩ := mem_image.1 hb; exact hsubG b₀ (hB b₀ hb₀))
      (by
        intro a ha b hb
        obtain ⟨b₀, hb₀, rfl⟩ := mem_image.1 hb
        rw [mem_filter] at ha
        rw [inter_comm, erase_inter b₀ a ha.2, inter_comm]
        exact hsing a ha.1 b₀ hb₀)
    set D := (A ×ˢ B).filter (fun p => Disjoint p.1 p.2)
    -- pairs sent to the first rectangle, and the others
    let p₁ : Finset α × Finset α → Prop := fun p => e ∈ p.1 ∨ (e ∉ p.2 ∧ insert e p.1 ∉ A)
    have hsplit := card_filter_add_card_filter_not (s := D) p₁
    have c₁ : (D.filter p₁).card ≤ ((A' ×ˢ B₀).filter (fun p => Disjoint p.1 p.2)).card := by
      apply card_le_card_of_injOn (fun p => (p.1.erase e, p.2))
      · intro p hp
        simp only [coe_filter, Set.mem_ofPred_eq, mem_filter, mem_product, D, p₁] at hp
        obtain ⟨⟨⟨ha, hb⟩, hdis⟩, hp⟩ := hp
        simp only [coe_filter, Set.mem_ofPred_eq, mem_filter, mem_product, A', B₀, mem_image]
        refine ⟨⟨⟨p.1, ha, rfl⟩, hb, ?_⟩, ?_⟩
        · rcases hp with h | h
          · exact fun h' => Finset.disjoint_left.1 hdis h h'
          · exact h.1
        · exact Finset.disjoint_of_subset_left (erase_subset _ _) hdis
      · intro p hp p' hp' hpp
        simp only [coe_filter, Set.mem_ofPred_eq, mem_filter, mem_product, D, p₁] at hp hp'
        simp only [Prod.mk.injEq] at hpp
        obtain ⟨h1, h2⟩ := hpp
        refine Prod.ext ?_ h2
        rcases hp.2 with h | h <;> rcases hp'.2 with h' | h'
        · rw [← insert_erase h, h1, insert_erase h']
        · exfalso
          have : p'.1 = p.1.erase e := by rw [h1, erase_eq_of_notMem]; intro hc; exact h'.2 (by
            rw [insert_eq_of_mem hc]; exact hp'.1.1.1)
          apply h'.2
          rw [this, insert_erase h]
          exact hp.1.1.1
        · exfalso
          have : p.1 = p'.1.erase e := by rw [← h1, erase_eq_of_notMem]; intro hc; exact h.2 (by
            rw [insert_eq_of_mem hc]; exact hp.1.1.1)
          apply h.2
          rw [this, insert_erase h']
          exact hp'.1.1.1
        · by_cases hc : e ∈ p.1
          · exact absurd (by rw [insert_eq_of_mem hc]; exact hp.1.1.1) h.2
          · by_cases hc' : e ∈ p'.1
            · exact absurd (by rw [insert_eq_of_mem hc']; exact hp'.1.1.1) h'.2
            · rwa [erase_eq_of_notMem hc, erase_eq_of_notMem hc'] at h1
    have c₂ : (D.filter (fun p => ¬ p₁ p)).card ≤
        ((A₀ ×ˢ B').filter (fun p => Disjoint p.1 p.2)).card := by
      apply card_le_card_of_injOn (fun p => (p.1, p.2.erase e))
      · intro p hp
        simp only [coe_filter, Set.mem_ofPred_eq, mem_filter, mem_product, D, p₁, not_or,
          not_and, not_not] at hp
        obtain ⟨⟨⟨ha, hb⟩, hdis⟩, hea, _⟩ := hp
        simp only [coe_filter, Set.mem_ofPred_eq, mem_filter, mem_product, A₀, B', mem_image]
        exact ⟨⟨⟨ha, hea⟩, p.2, hb, rfl⟩, Finset.disjoint_of_subset_right (erase_subset _ _) hdis⟩
      · intro p hp p' hp' hpp
        simp only [coe_filter, Set.mem_ofPred_eq, mem_filter, mem_product, D, p₁, not_or,
          not_and, not_not] at hp hp'
        simp only [Prod.mk.injEq] at hpp
        obtain ⟨h1, h2⟩ := hpp
        refine Prod.ext h1 ?_
        -- if `e` lies in exactly one of the two second components we get a singleton
        have key : ∀ (a b b' : Finset α), a ∈ A → b ∈ B → Disjoint a b → e ∉ a → e ∈ b →
            insert e a ∈ A → False := by
          intro a b b' _ hb hdis hea heb hins
          apply hsing _ hins b hb
          have : insert e a ∩ b = {e} := by
            ext x
            simp only [mem_inter, mem_insert, mem_singleton]
            constructor
            · rintro ⟨h | h, h'⟩
              · exact h
              · exact absurd h' (Finset.disjoint_left.1 hdis h)
            · rintro rfl; exact ⟨Or.inl rfl, heb⟩
          rw [this, card_singleton]
        by_cases hb : e ∈ p.2 <;> by_cases hb' : e ∈ p'.2
        · rw [← insert_erase hb, h2, insert_erase hb']
        · exfalso
          exact key p.1 p.2 p.2 hp.1.1.1 hp.1.1.2 hp.1.2 hp.2.1
            hb (h1 ▸ hp'.2.2 hb')
        · exfalso
          exact key p'.1 p'.2 p'.2 hp'.1.1.1 hp'.1.1.2 hp'.1.2 hp'.2.1
            hb' (h1 ▸ hp.2.2 hb)
        · rwa [erase_eq_of_notMem hb, erase_eq_of_notMem hb'] at h2
    rw [card_insert_of_notMem he, pow_succ]
    omega

end Witness

end IntersectionProtocol
