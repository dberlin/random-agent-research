import Mathlib

/-!
# Vector protocol trees and the weighted leaf inequality (Theorem 1)

Vectors are real functions on a finite index type `κ`, with `ip u v = ∑ k, u k * v k` and
`nsq u = ∑ k, u k ^ 2`. A `VTree X Y κ` is a finite binary tree whose nodes carry Alice's vectors
`a : X → κ → ℝ` and Bob's vectors `b : Y → κ → ℝ`; leaves also carry a real weight `c`.
`Valid` is the protocol condition of the paper: at an Alice node `a x` is the sum of the two
children's vectors, which are orthogonal for each `x`, and both children copy `b`; Bob's nodes are
symmetric.

* `Fact T α β`: an explicit factorization `T x y = ∑ i, U x i * V y i` with row bounds
  `∑ i, U x i ^ 2 ≤ α x` and `∑ i, V y i ^ 2 ≤ β y`.
* `weighted_fact` (the induction of Theorem 1): for a valid tree, the weighted leaf sum
  `∑_ℓ c_ℓ ⟨a_ℓ(x), b_ℓ(y)⟩` has a factorization with bounds `‖a(x)‖²` and `(∑_ℓ c_ℓ²) ‖b(y)‖²`,
  where `a, b` are the root vectors.
* `theorem1`: with unit root vectors, the bounds are `1` and `∑_ℓ c_ℓ²`.
* `lsum_eq` (conservation): the unweighted leaf sum equals the root inner product.
* `energy_eq` (identity (3.1)): `∑_ℓ (∑_x μ_x ‖a_ℓ(x)‖²)(∑_y ν_y ‖b_ℓ(y)‖²)` equals the same product
  at the root.
* `sign_fact` (lower bound of Theorem 2): if every leaf of weight `c = ±1` vanishes wherever
  `c ≠ S(x,y)`, the sign matrix `S` factors with bounds `1` and the number of leaves.
-/

namespace Gamma2Protocols

open Finset

section Vectors

variable {κ : Type*} [Fintype κ]

/-- Inner product of coordinate vectors. -/
def ip (u v : κ → ℝ) : ℝ := ∑ k, u k * v k

/-- Squared Euclidean norm. -/
def nsq (u : κ → ℝ) : ℝ := ∑ k, u k ^ 2

lemma nsq_nonneg (u : κ → ℝ) : 0 ≤ nsq u := Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma ip_comm (u v : κ → ℝ) : ip u v = ip v u := by
  simp [ip, mul_comm]

lemma ip_add_left (u u' v : κ → ℝ) : ip (u + u') v = ip u v + ip u' v := by
  simp [ip, add_mul, Finset.sum_add_distrib]

lemma ip_add_right (u v v' : κ → ℝ) : ip u (v + v') = ip u v + ip u v' := by
  simp [ip, mul_add, Finset.sum_add_distrib]

lemma ip_self (u : κ → ℝ) : ip u u = nsq u := by
  simp [ip, nsq, sq]

/-- Pythagoras for an orthogonal pair. -/
lemma nsq_add_of_orth (u v : κ → ℝ) (h : ip u v = 0) : nsq (u + v) = nsq u + nsq v := by
  rw [← ip_self, ip_add_left, ip_add_right, ip_add_right, ip_self, ip_self, h, ip_comm v u, h]
  ring

end Vectors

section Factorizations

variable {X Y : Type*}

/-- An explicit factorization of `T` with row bounds `α` (left) and `β` (right). -/
def Fact (T : X → Y → ℝ) (α : X → ℝ) (β : Y → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (U : X → ι → ℝ) (V : Y → ι → ℝ),
    (∀ x y, T x y = ∑ i, U x i * V y i) ∧ (∀ x, ∑ i, U x i ^ 2 ≤ α x) ∧
      (∀ y, ∑ i, V y i ^ 2 ≤ β y)

lemma Fact.mono {T : X → Y → ℝ} {α α' : X → ℝ} {β β' : Y → ℝ} (h : Fact T α β)
    (hα : ∀ x, α x ≤ α' x) (hβ : ∀ y, β y ≤ β' y) : Fact T α' β' := by
  obtain ⟨ι, hι, U, V, hT, hU, hV⟩ := h
  exact ⟨ι, hι, U, V, hT, fun x => (hU x).trans (hα x), fun y => (hV y).trans (hβ y)⟩

lemma Fact.congr {T T' : X → Y → ℝ} {α : X → ℝ} {β : Y → ℝ} (h : Fact T α β)
    (hT : ∀ x y, T x y = T' x y) : Fact T' α β := by
  obtain ⟨ι, hι, U, V, hTU, hU, hV⟩ := h
  exact ⟨ι, hι, U, V, fun x y => (hT x y).symm.trans (hTU x y), hU, hV⟩

/-- The zero matrix factors with any nonnegative bounds. -/
lemma fact_zero {α : X → ℝ} {β : Y → ℝ} (hα : ∀ x, 0 ≤ α x) (hβ : ∀ y, 0 ≤ β y) :
    Fact (fun _ _ => 0) α β :=
  ⟨Empty, inferInstance, fun _ e => e.elim, fun _ e => e.elim, fun _ _ => by simp,
    fun x => by simpa using hα x, fun y => by simpa using hβ y⟩

/-- **Direct sums** add matrices and bounds. -/
lemma Fact.add {T T' : X → Y → ℝ} {α α' : X → ℝ} {β β' : Y → ℝ} (h : Fact T α β)
    (h' : Fact T' α' β') : Fact (fun x y => T x y + T' x y) (fun x => α x + α' x)
      (fun y => β y + β' y) := by
  obtain ⟨ι, hι, U, V, hT, hU, hV⟩ := h
  obtain ⟨ι', hι', U', V', hT', hU', hV'⟩ := h'
  refine ⟨ι ⊕ ι', inferInstance, fun x => Sum.elim (U x) (U' x), fun y => Sum.elim (V y) (V' y),
    fun x y => ?_, fun x => ?_, fun y => ?_⟩
  · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]; rw [hT, hT']
  · rw [Fintype.sum_sum_type]; exact add_le_add (hU x) (hU' x)
  · rw [Fintype.sum_sum_type]; exact add_le_add (hV y) (hV' y)

/-- **Asymmetric rescaling**: multiply the left factors by `θ` and the right ones by `θ⁻¹`. -/
lemma Fact.rescale {T : X → Y → ℝ} {α : X → ℝ} {β : Y → ℝ} (h : Fact T α β) {θ : ℝ}
    (hθ : 0 < θ) : Fact T (fun x => θ ^ 2 * α x) (fun y => β y / θ ^ 2) := by
  obtain ⟨ι, hι, U, V, hT, hU, hV⟩ := h
  refine ⟨ι, hι, fun x i => θ * U x i, fun y i => θ⁻¹ * V y i, fun x y => ?_, fun x => ?_,
    fun y => ?_⟩
  · rw [hT]; refine Finset.sum_congr rfl (fun i _ => ?_); field_simp
  · simp_rw [mul_pow]; rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hU x) (by positivity)
  · simp_rw [mul_pow]; rw [← Finset.mul_sum, inv_pow, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hV y) (by positivity)

/-- Normalization at Bob's nodes: a child with weight mass `s₁ ≤ s`, `s > 0`, is rescaled so that
its left bound becomes `(s₁/s) α` and its right bound `s β`. A child of mass zero has zero matrix. -/
lemma Fact.normalize {T : X → Y → ℝ} {α : X → ℝ} {β : Y → ℝ} {s₁ s : ℝ} (hs : 0 < s)
    (hs₁ : 0 ≤ s₁) (hα : ∀ x, 0 ≤ α x) (hβ : ∀ y, 0 ≤ β y)
    (hz : s₁ = 0 → ∀ x y, T x y = 0) (h : Fact T α (fun y => s₁ * β y)) :
    Fact T (fun x => s₁ / s * α x) (fun y => s * β y) := by
  rcases hs₁.lt_or_eq with hpos | hzero
  · have hθ : 0 < Real.sqrt (s₁ / s) := Real.sqrt_pos.mpr (div_pos hpos hs)
    have h2 := h.rescale hθ
    rw [Real.sq_sqrt (div_pos hpos hs).le] at h2
    refine h2.mono (fun x => le_rfl) (fun y => le_of_eq ?_)
    field_simp
  · subst hzero
    refine (fact_zero (α := fun x => 0 / s * α x) (fun x => by simp)
      (fun y => mul_nonneg hs.le (hβ y))).congr (fun x y => (hz rfl x y).symm)

end Factorizations

/-- A finite binary protocol tree carrying vectors at every node and a weight at every leaf. -/
inductive VTree (X Y κ : Type*) where
  | leaf (c : ℝ) (a : X → κ → ℝ) (b : Y → κ → ℝ)
  | alice (a : X → κ → ℝ) (b : Y → κ → ℝ) (l r : VTree X Y κ)
  | bob (a : X → κ → ℝ) (b : Y → κ → ℝ) (l r : VTree X Y κ)

namespace VTree

variable {X Y : Type*} {κ : Type} [Fintype κ]

/-- Alice's vectors at the top node. -/
def a : VTree X Y κ → X → κ → ℝ
  | leaf _ a _ => a
  | alice a _ _ _ => a
  | bob a _ _ _ => a

/-- Bob's vectors at the top node. -/
def b : VTree X Y κ → Y → κ → ℝ
  | leaf _ _ b => b
  | alice _ b _ _ => b
  | bob _ b _ _ => b

@[simp] lemma a_leaf (c : ℝ) (a : X → κ → ℝ) (b : Y → κ → ℝ) : (leaf c a b).a = a := rfl
@[simp] lemma a_alice (a : X → κ → ℝ) (b : Y → κ → ℝ) (l r : VTree X Y κ) :
    (alice a b l r).a = a := rfl
@[simp] lemma a_bob (a : X → κ → ℝ) (b : Y → κ → ℝ) (l r : VTree X Y κ) :
    (bob a b l r).a = a := rfl
@[simp] lemma b_leaf (c : ℝ) (a : X → κ → ℝ) (b : Y → κ → ℝ) : (leaf c a b).b = b := rfl
@[simp] lemma b_alice (a : X → κ → ℝ) (b : Y → κ → ℝ) (l r : VTree X Y κ) :
    (alice a b l r).b = b := rfl
@[simp] lemma b_bob (a : X → κ → ℝ) (b : Y → κ → ℝ) (l r : VTree X Y κ) :
    (bob a b l r).b = b := rfl

/-- The protocol constraints: orthogonal splits by the speaker, copies by the other player. -/
def Valid : VTree X Y κ → Prop
  | leaf _ _ _ => True
  | alice a b l r => (∀ x, a x = l.a x + r.a x) ∧ (∀ x, ip (l.a x) (r.a x) = 0) ∧
      (∀ y, l.b y = b y ∧ r.b y = b y) ∧ l.Valid ∧ r.Valid
  | bob a b l r => (∀ y, b y = l.b y + r.b y) ∧ (∀ y, ip (l.b y) (r.b y) = 0) ∧
      (∀ x, l.a x = a x ∧ r.a x = a x) ∧ l.Valid ∧ r.Valid

/-- The weighted leaf sum `∑_ℓ c_ℓ M_ℓ(x,y)`, `M_ℓ(x,y) = ⟨a_ℓ(x), b_ℓ(y)⟩`. -/
def wsum : VTree X Y κ → X → Y → ℝ
  | leaf c a b => fun x y => c * ip (a x) (b y)
  | alice _ _ l r => fun x y => l.wsum x y + r.wsum x y
  | bob _ _ l r => fun x y => l.wsum x y + r.wsum x y

/-- The unweighted leaf sum `∑_ℓ M_ℓ(x,y)`. -/
def lsum : VTree X Y κ → X → Y → ℝ
  | leaf _ a b => fun x y => ip (a x) (b y)
  | alice _ _ l r => fun x y => l.lsum x y + r.lsum x y
  | bob _ _ l r => fun x y => l.lsum x y + r.lsum x y

/-- The sum of the squared leaf weights `∑_ℓ c_ℓ²`. -/
def sqw : VTree X Y κ → ℝ
  | leaf c _ _ => c ^ 2
  | alice _ _ l r => l.sqw + r.sqw
  | bob _ _ l r => l.sqw + r.sqw

/-- The number of leaves. -/
def leaves : VTree X Y κ → ℕ
  | leaf _ _ _ => 1
  | alice _ _ l r => l.leaves + r.leaves
  | bob _ _ l r => l.leaves + r.leaves

lemma sqw_nonneg : ∀ t : VTree X Y κ, 0 ≤ t.sqw
  | leaf c _ _ => sq_nonneg c
  | alice _ _ l r => add_nonneg l.sqw_nonneg r.sqw_nonneg
  | bob _ _ l r => add_nonneg l.sqw_nonneg r.sqw_nonneg

lemma wsum_of_sqw_zero : ∀ t : VTree X Y κ, t.sqw = 0 → ∀ x y, t.wsum x y = 0
  | leaf c _ _, h, x, y => by
      have : c = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
      simp [wsum, this]
  | alice _ _ l r, h, x, y => by
      have hl := l.sqw_nonneg; have hr := r.sqw_nonneg
      simp only [sqw] at h
      simp only [wsum, l.wsum_of_sqw_zero (by linarith) x y, r.wsum_of_sqw_zero (by linarith) x y,
        add_zero]
  | bob _ _ l r, h, x, y => by
      have hl := l.sqw_nonneg; have hr := r.sqw_nonneg
      simp only [sqw] at h
      simp only [wsum, l.wsum_of_sqw_zero (by linarith) x y, r.wsum_of_sqw_zero (by linarith) x y,
        add_zero]

/-- **The induction of Theorem 1.** For a valid tree the weighted leaf sum factors with left
bound `‖a(x)‖²` and right bound `(∑ c_ℓ²) ‖b(y)‖²` (root vectors `a, b`). -/
theorem weighted_fact : ∀ t : VTree X Y κ, t.Valid →
    Fact t.wsum (fun x => nsq (t.a x)) (fun y => t.sqw * nsq (t.b y))
  | leaf c a b, _ => by
      refine ⟨κ, inferInstance, a, fun y k => c * b y k, fun x y => ?_, fun x => le_rfl,
        fun y => le_of_eq ?_⟩
      · simp only [wsum, ip, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun k _ => by ring)
      · simp only [sqw, b_leaf, nsq, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun k _ => by ring)
  | alice a b l r, ⟨hsum, horth, hcopy, hl, hr⟩ => by
      have h := (l.weighted_fact hl).add (r.weighted_fact hr)
      refine h.mono (fun x => le_of_eq ?_) (fun y => le_of_eq ?_)
      · simp only [a_alice, a_bob]; rw [hsum x, nsq_add_of_orth _ _ (horth x)]
      · simp only [b_alice, b_bob, sqw]; rw [(hcopy y).1, (hcopy y).2]; ring
  | bob a b l r, ⟨hsum, horth, hcopy, hl, hr⟩ => by
      have hL := l.weighted_fact hl
      have hR := r.weighted_fact hr
      simp only [(hcopy _).1] at hL
      simp only [(hcopy _).2] at hR
      by_cases hs : l.sqw + r.sqw = 0
      · have h0l : l.sqw = 0 := by linarith [l.sqw_nonneg, r.sqw_nonneg]
        have h0r : r.sqw = 0 := by linarith [l.sqw_nonneg, r.sqw_nonneg]
        refine (fact_zero (fun x => nsq_nonneg _) (fun y => by simp [sqw, hs])).congr
          (fun x y => ?_)
        simp [wsum, l.wsum_of_sqw_zero h0l x y, r.wsum_of_sqw_zero h0r x y]
      · have hpos : 0 < l.sqw + r.sqw :=
          lt_of_le_of_ne (add_nonneg l.sqw_nonneg r.sqw_nonneg) (Ne.symm hs)
        have nL := hL.normalize hpos l.sqw_nonneg (fun x => nsq_nonneg _) (fun y => nsq_nonneg _)
          (l.wsum_of_sqw_zero)
        have nR := hR.normalize hpos r.sqw_nonneg (fun x => nsq_nonneg _) (fun y => nsq_nonneg _)
          (r.wsum_of_sqw_zero)
        refine (nL.add nR).mono (fun x => le_of_eq ?_) (fun y => le_of_eq ?_)
        · simp only [a_alice, a_bob]; field_simp
        · simp only [b_alice, b_bob, sqw]; rw [hsum y, nsq_add_of_orth _ _ (horth y)]; ring

/-- **Theorem 1.** If all root vectors equal one unit vector `e`, the weighted leaf sum
`∑_ℓ c_ℓ M_ℓ` factors with left rows of squared norm at most `1` and right rows of squared norm at
most `∑_ℓ c_ℓ²`; hence `γ₂(∑_ℓ c_ℓ M_ℓ)² ≤ ∑_ℓ c_ℓ²`. -/
theorem theorem1 (t : VTree X Y κ) (ht : t.Valid) (e : κ → ℝ) (he : nsq e = 1)
    (ha : ∀ x, t.a x = e) (hb : ∀ y, t.b y = e) :
    Fact t.wsum (fun _ => 1) (fun _ => t.sqw) := by
  refine (t.weighted_fact ht).mono (fun x => ?_) (fun y => ?_)
  · rw [ha, he]
  · rw [hb, he, mul_one]

/-- **Conservation**: the leaf matrices sum to the root matrix. -/
theorem lsum_eq : ∀ t : VTree X Y κ, t.Valid → ∀ x y, t.lsum x y = ip (t.a x) (t.b y)
  | leaf _ _ _, _, x, y => rfl
  | alice a b l r, ⟨hsum, _, hcopy, hl, hr⟩, x, y => by
      simp only [lsum, a_alice, b_alice, a_bob, b_bob, l.lsum_eq hl, r.lsum_eq hr, (hcopy y).1, (hcopy y).2,
        hsum x, ip_add_left]
  | bob a b l r, ⟨hsum, _, hcopy, hl, hr⟩, x, y => by
      simp only [lsum, a_alice, b_alice, a_bob, b_bob, l.lsum_eq hl, r.lsum_eq hr, (hcopy x).1, (hcopy x).2,
        hsum y, ip_add_right]

/-- The leaf sum of the energies `(∑_x μ_x ‖a_ℓ(x)‖²)(∑_y ν_y ‖b_ℓ(y)‖²)`. -/
def energy [Fintype X] [Fintype Y] (μ : X → ℝ) (ν : Y → ℝ) : VTree X Y κ → ℝ
  | leaf _ a b => (∑ x, μ x * nsq (a x)) * (∑ y, ν y * nsq (b y))
  | alice _ _ l r => l.energy μ ν + r.energy μ ν
  | bob _ _ l r => l.energy μ ν + r.energy μ ν

/-- **The energy identity**: the leaf energies sum to the root energy. -/
theorem energy_eq [Fintype X] [Fintype Y] (μ : X → ℝ) (ν : Y → ℝ) :
    ∀ t : VTree X Y κ, t.Valid →
      t.energy μ ν = (∑ x, μ x * nsq (t.a x)) * (∑ y, ν y * nsq (t.b y))
  | leaf _ _ _, _ => rfl
  | alice a b l r, ⟨hsum, horth, hcopy, hl, hr⟩ => by
      simp only [energy, l.energy_eq μ ν hl, r.energy_eq μ ν hr, a_alice, b_alice, a_bob, b_bob, (hcopy _).1,
        (hcopy _).2]
      simp_rw [hsum, nsq_add_of_orth _ _ (horth _), mul_add, Finset.sum_add_distrib]
      ring
  | bob a b l r, ⟨hsum, horth, hcopy, hl, hr⟩ => by
      simp only [energy, l.energy_eq μ ν hl, r.energy_eq μ ν hr, a_alice, b_alice, a_bob, b_bob, (hcopy _).1,
        (hcopy _).2]
      simp_rw [hsum, nsq_add_of_orth _ _ (horth _), mul_add, Finset.sum_add_distrib]
      ring

/-- Every leaf has weight `±1` and vanishes wherever its weight differs from `S(x,y)`. -/
def SignLeaves (S : X → Y → ℝ) : VTree X Y κ → Prop
  | leaf c a b => (c = 1 ∨ c = -1) ∧ ∀ x y, c ≠ S x y → ip (a x) (b y) = 0
  | alice _ _ l r => l.SignLeaves S ∧ r.SignLeaves S
  | bob _ _ l r => l.SignLeaves S ∧ r.SignLeaves S

lemma wsum_of_signLeaves (S : X → Y → ℝ) :
    ∀ t : VTree X Y κ, t.SignLeaves S → ∀ x y, t.wsum x y = S x y * t.lsum x y
  | leaf c a b, ⟨_, h⟩, x, y => by
      simp only [wsum, lsum]
      by_cases hc : c = S x y
      · rw [hc]
      · rw [h x y hc, mul_zero, mul_zero]
  | alice _ _ l r, ⟨hl, hr⟩, x, y => by
      simp only [wsum, lsum, l.wsum_of_signLeaves S hl, r.wsum_of_signLeaves S hr]; ring
  | bob _ _ l r, ⟨hl, hr⟩, x, y => by
      simp only [wsum, lsum, l.wsum_of_signLeaves S hl, r.wsum_of_signLeaves S hr]; ring

lemma sqw_of_signLeaves (S : X → Y → ℝ) :
    ∀ t : VTree X Y κ, t.SignLeaves S → t.sqw = t.leaves
  | leaf c _ _, ⟨hc, _⟩ => by rcases hc with rfl | rfl <;> norm_num [sqw, leaves]
  | alice _ _ l r, ⟨hl, hr⟩ => by
      simp only [sqw, leaves, l.sqw_of_signLeaves S hl, r.sqw_of_signLeaves S hr]; push_cast; ring
  | bob _ _ l r, ⟨hl, hr⟩ => by
      simp only [sqw, leaves, l.sqw_of_signLeaves S hl, r.sqw_of_signLeaves S hr]; push_cast; ring

/-- **The lower bound of Theorem 2.** A valid tree with unit root whose leaves compute the sign
matrix `S` (each leaf of output sign `c` vanishes where `S ≠ c`) gives a factorization of `S`
with left bound `1` and right bound the number of leaves: `γ₂(S)² ≤ #leaves`. -/
theorem sign_fact (S : X → Y → ℝ) (t : VTree X Y κ) (ht : t.Valid) (e : κ → ℝ)
    (he : nsq e = 1) (ha : ∀ x, t.a x = e) (hb : ∀ y, t.b y = e) (hS : t.SignLeaves S) :
    Fact S (fun _ => 1) (fun _ => (t.leaves : ℝ)) := by
  have h := t.theorem1 ht e he ha hb
  rw [sqw_of_signLeaves S t hS] at h
  refine h.congr (fun x y => ?_)
  rw [wsum_of_signLeaves S t hS, lsum_eq t ht, ha, hb, ip_self, he, mul_one]

end VTree

end Gamma2Protocols
