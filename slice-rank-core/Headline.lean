module

public import Upper
public import Family
public import Copies
public import Sharp
public import NestedPatterns
public import SectionDecode
public import TraceLift
public import OrderGrowth
public import RigidForce
public import SlackTheorem

/-! The headline theorems of the paper, each as one statement.

Every "sharp order" claim is stated as a pair: an upper bound valid for every
family of tensors, and a family of tensors for which every admissible box
obeys the matching lower bound. All constants are explicit or existential
and independent of the number `s` of tensors, the threshold `q` and the field.
Half-integral exponents are cleared by squaring: `twicePower n = 2 p_n`. -/
@[expose] public section
noncomputable section
namespace SliceCore.Headline
open Classical Block Block.Rectangular Block.Joint Block.Joint.TwoList

/-! ### Slice rank -/

/-- Theorem 1. The one-variable factors of all minimum slice decompositions
span at most `binom(k+r-1,r)` dimensions on each axis, `r+1` the order. -/
theorem slice_common_spaces {I F : Type} [Field F] [Fintype I] {k : ℕ}
    {A : I → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {T : (∀ i, A i) → F} (rank : Rect.HasRank T k) (s : I) :
    Module.finrank F (Rect.common T k s) ≤
      Nat.choose (k + (Fintype.card I - 1) - 1) (Fintype.card I - 1) :=
  common_spaces rank s

/-- Theorem 2. One box of sides `s binom(q+r-1,r)` preserves all direction
lists shorter than `q` and the slice rank truncated at `q`, for all
combinations over all field extensions. -/
theorem slice_restrictions {I J F : Type} [Field F] [Fintype I] [Nonempty I] [Fintype J]
    {A : I → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (T : J → (∀ i, A i) → F) (q : ℕ) :
    ∃ S : ∀ i, Finset (A i),
      (∀ i, (S i).card ≤ Fintype.card J *
        Nat.choose (q + (Fintype.card I - 1) - 1) (Fintype.card I - 1)) ∧
      ∀ (E : Type) [Field E] (g : F →+* E) (a : J → E),
      let U := fun x => ∑ j, a j * g (T j x)
      (∀ l < q, ∀ slot : Fin l → I, Rect.Feasible U slot ↔ Rect.Feasible (Rect.keep S U) slot) ∧
      min q (Rect.rank (Rect.keep S U)) = min q (Rect.rank U) :=
  Rect.family T q

/-- The sharp order `s binom(k+r-1,r)` for slice rank (Theorems 1–3), in order
`r+1 ≥ 3` at every rank `k ≥ r+1` over every field and for every family size.

* Upper bound: every family of `|J|` tensors has a box of sides
  `|J| binom(k+r-1,r) ≤ |J| k^r` preserving the rank truncated at `k` of all
  combinations.
* Lower bound: there are `b ≥ k^r/(4r)^r` and `|J|` tensors all of whose nonzero
  combinations have slice rank `k`, such that every box keeping rank at least
  `k` for these combinations has last side at least `|J| b`. The same `b` bounds
  from below the dimension of the common factor space of a single tensor. -/
theorem slice_sharp_order (F : Type) [Field F] (r k : ℕ) (hr : 2 ≤ r) (hk : r+1 ≤ k)
    (J : Type) [Fintype J] :
    (∀ (V : Type) [Fintype V] [Nonempty V] (T : J → (Fin (r+1) → V) → F),
      ∃ S : Fin (r+1) → Finset V,
        (∀ i, (S i).card ≤ Fintype.card J * Nat.choose (k+r-1) r) ∧
        ∀ a : J → F, min k (value (restrictBox (fun x => ∑ j, a j * T j x) S)) =
          min k (value (fun x => ∑ j, a j * T j x))) ∧
    Nat.choose (k+r-1) r ≤ k^r ∧
    ∃ b : ℕ, k^r ≤ (4*r)^r * b ∧ Hard F r k b ∧
      ∃ (V : Type) (_ : Fintype V) (T : J → (Fin (r+1) → V) → F),
        (∀ a : J → F, a ≠ 0 → value (fun x => ∑ j, a j * T j x) = k) ∧
        ∀ S : Fin (r+1) → Finset V,
          (∀ a : J → F, a ≠ 0 → k ≤ value (restrictBox (fun x => ∑ j, a j * T j x) S)) →
          Fintype.card J * b ≤ (S (Fin.last r)).card := by
  obtain ⟨le, b, hard, big⟩ := sharp_order F r k hr hk
  refine ⟨?_, le, b, big, hard, hard.copies J⟩
  intro V _ _ T
  obtain ⟨S, size, pres⟩ := Rect.family (A := fun _ : Fin (r+1) => V) T k
  refine ⟨S, fun i => ?_, fun a => ?_⟩
  · simpa [bound] using size i
  · have h := (pres F (RingHom.id F) a).2
    have e (U : (Fin (r+1) → V) → F) :
        restrictBox U S = Rect.keep (A := fun _ : Fin (r+1) => V) S U := by
      funext x
      by_cases hx : ∀ i, x i ∈ S i <;> simp [restrictBox, Rect.keep, hx]
    rw [e]
    simpa [value] using h

/-! ### Partition families -/

/-- Theorem 7 with nesting. One increasing sequence of boxes, of sides linear in
the number of tensors and polynomial in the threshold `q`, preserves every list
of fewer than `q` partitions and every partition-family rank truncated at `q`,
for all combinations over all field extensions. -/
theorem nested_boxes {I J F : Type} [Field F] [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {X : I → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (T : J → (∀ i, X i) → F) (hi : 2 ≤ Fintype.card I) :
    ∃ S : ℕ → ∀ i, Finset (X i), Monotone S ∧ ∀ q,
      (∀ i, (S q i).card ≤ Fintype.card J * cost q (Fintype.card I - 1)) ∧
      (∀ i, (S q i).card ≤ Fintype.card J *
        q ^ ((Fintype.card I - 1) * degree (Fintype.card I - 1))) ∧
      Stable T q (S q) ∧ ∀ (E : Type) [Field E] (g : F →+* E) (c : J → E)
        (R : Set (Pattern I)) (hr : R.Nonempty),
        let U := fun x => ∑ j, c j * g (T j x)
        min q (rank hr (Rect.keep (S q) U)) = min q (rank hr U) := by
  obtain ⟨S, mono, h⟩ := nested T hi
  refine ⟨S, mono, fun q => ?_⟩
  obtain ⟨size, stable, ranks⟩ := h q
  exact ⟨size, fun i => (size i).trans (Nat.mul_le_mul_left _ (cost_recurrence _ _)),
    stable, ranks⟩

/-- The exponent of Theorems 22 and 23: `twicePower n = 2 p_n` where
`p_n = b_1 + ... + b_n`, `2b = 2, 2, 3, 4` and `b_{j+2} = 2 b_j` afterwards. -/
theorem exponent_formula :
    (∀ n, twicePower n = ∑ i ∈ Finset.range n, increment i) ∧
    increment 0 = 2 ∧ increment 1 = 2 ∧ increment 2 = 3 ∧ increment 3 = 4 ∧
    ∀ i, increment (i+4) = 2 * increment (i+2) :=
  ⟨power_sum, rfl, rfl, rfl, rfl, increment_double⟩

/-- Theorems 12, 22 and 23: the sharp order `Θ_n(s q^{p_n})` for extending every
supplied decomposition with fewer than `q` terms, in every order `n+1 ≥ 4`.

* Upper bound: for every family on `n+1` axes there is a box whose sides `b`
  satisfy `b² ≤ (s n!)² (8 n^{2n} q)^{2p_n}` and from which every decomposition
  with fewer than `q` terms, of every combination over every extension field,
  extends with all supplied block factors unchanged on their retained blocks.
* Lower bound (`Forcing`): for all large `q` and all `s ≥ 1` there are `s`
  zero–one tensors and two lists of fewer than `q` bipartitions such that every
  box with this extension property for the two lists is the entire box, and
  its output side `b` satisfies `s² q^{2p_n} ≤ (4K)^{2p_n} b²`. -/
theorem extension_sharp (n : ℕ) (hn : 3 ≤ n) :
    (∀ {I J F : Type} [Field F] [Fintype I] [Fintype J] {X : I → Type}
      [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] (T : J → (∀ i, X i) → F),
      Fintype.card I = n+1 → ∀ q : ℕ, 0 < q →
      ∃ S : ∀ i, Finset (X i),
        (∀ i, (S i).card ^ 2 ≤
          (Fintype.card J * n.factorial)^2 * (8 * (n^n)^2 * q) ^ twicePower n) ∧
        (∀ (E : Type) [Field E] (g : F →+* E) (c : J → E) (l : ℕ), l < q →
          ∀ p : Fin l → Pattern I, Extends S (fun x => ∑ j, c j * g (T j x)) p) ∧
        ∀ j (l : ℕ), l < q → ∀ p : Fin l → Pattern I, Extends S (T j) p) ∧
    ∃ K q₀ : ℕ, 0 < K ∧ ∀ q ≥ q₀, ∀ s : ℕ, 0 < s → Forcing n q s K := by
  refine ⟨?_, extension_lower n hn⟩
  intro I J F _ _ _ X _ _ T hI q hq
  obtain ⟨S, _, size, lift⟩ := trace_lift T q hq
  have all : ∀ (E : Type) [Field E] (g : F →+* E) (c : J → E) (l : ℕ), l < q →
      ∀ p : Fin l → Pattern I, Extends S (fun x => ∑ j, c j * g (T j x)) p := by
    intro E _ g c l hl p a dep rep
    obtain ⟨u, hu, total, pins, _⟩ := lift E g c l hl p a dep rep
    exact ⟨u, hu, total, pins⟩
  refine ⟨S, fun i => ?_, all, ?_⟩
  · have hc : Fintype.card I - 1 = n := by omega
    have h := size i
    rw [hc] at h
    exact (Nat.pow_le_pow_left h 2).trans
      (family_cost_square (Fintype.card J) q n hq (by omega))
  · intro j l hl p
    let c : J → F := fun k => if k = j then 1 else 0
    have eq : (fun x => ∑ k, c k * RingHom.id F (T k x)) = T j := by
      funext x; simp [c, ite_mul]
    have h := all F (RingHom.id F) c l hl p
    rwa [eq] at h

/-! ### Minimum ranks in order four -/

/-- Theorems 24 and 25 at slack zero: the sharp side length `Θ(s q³)` for
preserving minimum partition ranks in order four.

* Upper bound: every family on four axes has increasing boxes of sides at most
  `C s q³` preserving every partition-family rank truncated at `q`, for all
  combinations over all field extensions.
* Lower bound: over every field, for `q ≥ 5` there are `s` tensors on four
  axes of ordinary partition rank `q-1` such that every box preserving the
  ordinary partition rank truncated at `q` of the individual tensors has output
  side at least `s q³/40000`. -/
theorem order_four_minimum_ranks :
    (∀ {I J F : Type} [Field F] [Fintype I] [Nonempty I] [Fintype J] {X : I → Type}
      [∀ i, Fintype (X i)] (T : J → (∀ i, X i) → F), Fintype.card I = 4 →
      ∃ S : ℕ → ∀ i, Finset (X i), Monotone S ∧ ∀ q,
        (∀ i, (S q i).card ≤ 2 * 4^8 * Slack.slackConstant 3 * (Fintype.card J * q^3)) ∧
        ∀ (E : Type) [Field E] (g : F →+* E) (c : J → E)
          (R : Set (Pattern I)) (hr : R.Nonempty),
          let U := fun x => ∑ j, c j * g (T j x)
          min q (rank hr (Rect.keep (S q) U)) = min q (rank hr U)) ∧
    ∀ (F J : Type) [Field F] [Fintype J] (q : ℕ), 5 ≤ q →
      ∃ t p : ℕ,
        (∀ j : J, rank MonomialCover.available
          (MonomialCover.Example.data F (le_refl 3) t p j) = q-1) ∧
        ∀ S : ∀ i, Finset (MonomialCover.Example.Alphabet J 3 t p i),
          (∀ j, min q (rank MonomialCover.available
              (Rect.keep S (MonomialCover.Example.data F (le_refl 3) t p j))) =
            min q (rank MonomialCover.available
              (MonomialCover.Example.data F (le_refl 3) t p j))) →
          Fintype.card J * q^3 ≤ 40000 * (S none).card := by
  constructor
  · intro I J F _ _ _ _ X _ T h4
    obtain ⟨⟨D, good, nest⟩, _⟩ := Slack.order_four_sharp T h4
    refine ⟨fun q => (D q 0).letters, fun q r hqr => ?_, fun q => ⟨fun i => ?_, ?_⟩⟩
    · exact (nest q 0 r 0 hqr le_rfl).1.coords
    · have h := (good q 0).2 i
      have e : Slack.fourScale (Fintype.card J) q 0 = Fintype.card J * q^3 * 2 := by
        simp [Slack.fourScale]
      rw [e] at h
      calc
        _ ≤ 4^8 * Slack.slackConstant 3 * (Fintype.card J * q^3 * 2) := h
        _ = _ := by ring
    · intro E _ g c R hr
      exact ((good q 0).1 E g c R hr).1
  · intro F J _ _ q hq
    obtain ⟨t, p, ranks, boxes, _⟩ :=
      MonomialCover.Example.bounded_slack F J q 0 hq (by decide)
    refine ⟨t, p, ranks, fun S h => ?_⟩
    have b := boxes S h
    have e : Nat.sqrt (1 + min 0 q) + 1 = 2 := by simp
    rw [e] at b
    omega

/-- Theorems 24 and 25 with slack: the sharp order-four side length
`Θ(s q³ √(1+min(e,q)))` for extending supplied decompositions at most `e`
terms above the family minimum. `Slack.Preserves` is the full conclusion of
Theorem 24; `Slack.FourLower` gives, on the same four-axis tensors, the lower
bound for boxes passing the tests `Slack.GroundTests` (implied by `Preserves`,
see `Slack.Preserves.groundTests`) and for a common space of output factors. -/
theorem order_four_slack {I J F : Type} [Field F] [Fintype I] [Nonempty I] [Fintype J]
    {X : I → Type} [∀ i, Fintype (X i)] (T : J → (∀ i, X i) → F) (h4 : Fintype.card I = 4) :
    (∃ D : ℕ → ℕ → Slack.Box F X,
      (∀ q e, Slack.Preserves T q e (D q e) ∧ Slack.GroundTests T q e (D q e).letters ∧
        ∀ i, ((D q e).letters i).card ≤
          4^8 * Slack.slackConstant 3 * Slack.fourScale (Fintype.card J) q e) ∧
      ∀ q e r f, q ≤ r → e ≤ f → Slack.Compatible (D q e) (D r f) ∧
        ∀ (E : Type) [Field E] (g : F →+* E),
          Slack.Compatible ((D q e).toField g) ((D r f).toField g)) ∧
    ∀ q e, 100 ≤ q → Slack.FourLower F J q e := by
  obtain ⟨⟨D, good, nest⟩, lower⟩ := Slack.order_four_sharp T h4
  exact ⟨⟨D, fun q e => ⟨(good q e).1, (good q e).1.groundTests, (good q e).2⟩, nest⟩, lower⟩

/-- Theorem 24 in every order `n+1 ≥ 4`: the saving of a factor `√q` for minimum
ranks, with the squared side bound
`16^{2p_n+1} (C s)² q^{2p_n-1} (1+min(e,q))`. -/
theorem near_minimum_boxes {I J F : Type} [Field F] [Fintype I] [Nonempty I] [Fintype J]
    {X : I → Type} [∀ i, Fintype (X i)] (T : J → (∀ i, X i) → F)
    (hn : 3 ≤ Fintype.card I - 1) :
    ∃ D : ℕ → ℕ → Slack.Box F X,
      (∀ q e, Slack.Preserves T q e (D q e) ∧ ∀ i,
        ((D q e).letters i).card ^ 2 ≤
          16 ^ (twicePower (Fintype.card I - 1) + 1) *
            (Slack.slackConstant (Fintype.card I - 1) * Fintype.card J)^2 *
            q^(twicePower (Fintype.card I - 1) - 1) * (1 + min e q)) ∧
      ∀ q e r f, q ≤ r → e ≤ f → Slack.Compatible (D q e) (D r f) ∧
        ∀ (E : Type) [Field E] (g : F →+* E),
          Slack.Compatible ((D q e).toField g) ((D r f).toField g) :=
  Slack.near_minimum T hn

#print axioms slice_common_spaces
#print axioms slice_restrictions
#print axioms slice_sharp_order
#print axioms nested_boxes
#print axioms exponent_formula
#print axioms extension_sharp
#print axioms order_four_minimum_ranks
#print axioms order_four_slack
#print axioms near_minimum_boxes
end SliceCore.Headline
