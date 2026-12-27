module

public import ClockCompress

@[expose] public section

/-! # Bit cost of Theorem 3

`compress_bit_cost`: the instrumented compressor returns the list of `ProductPanel.compress` and
is charged at most `(N + ⌈1/ρ⌉)^(2100 * 2^d)` bit operations, where `N = inputSize ..` is the
explicit input length defined below. -/
namespace ThresholdCounting
open Counted Finset


lemma List.mem_le_sum_map {P : Type} (l : List P) (f : P → ℕ) {p : P} (hp : p ∈ l) :
    f p ≤ (l.map f).sum := by
  induction l with
  | nil => simp at hp
  | cons q qs ih =>
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hp with rfl | h
    · exact Nat.le_add_right _ _
    · exact (ih h).trans (Nat.le_add_left _ _)

lemma List.length_le_sum_map {P : Type} (l : List P) (g : P → ℕ) :
    l.length ≤ (l.map fun p => 1 + g p).sum := by
  induction l with
  | nil => simp
  | cons q qs ih => rw [List.map_cons, List.sum_cons, List.length_cons]; omega

lemma List.sum_filter_le {P : Type} (l : List P) (f : P → ℕ) (c : P → Bool) :
    ((l.filter c).map f).sum ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons q qs ih =>
    rw [List.filter_cons]
    split
    · rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]; omega
    · rw [List.map_cons, List.sum_cons]; omega

namespace ProductPanel
variable {I : Type} {A : I → Type} [Fintype I] [DecidableEq I] [∀ i, DecidableEq (A i)]
  [∀ i, Fintype (A i)] {U : Type}

/-- Largest binary payload (both parts) of an entry of the factor. -/
def factorBits (t : RationalFactor A) : ℕ :=
  univ.sup fun x : Word A => scalarBits (t.eval x).1 + scalarBits (t.eval x).2

/-- A lookup in an explicit table reads the scope coordinates, charged the sum of their alphabet
sizes (at least the logarithm of the number of entries), and then the entry, charged its binary
length. -/
def lookupCost (letters : ∀ i, Roster (A i)) (order : Order I) (t : RationalFactor A)
    (x : Word A) : ℕ :=
  ((order.items.filter (· ∈ t.scope)).map fun i => (letters i).items.length).sum +
    (scalarBits (t.eval x).1 + scalarBits (t.eval x).2) + 1

/-- A pure table as an instrumented factor. -/
def CFactor.ofTable (letters : ∀ i, Roster (A i)) (order : Order I) (t : RationalFactor A) :
    CFactor A :=
  ⟨t.scope, fun x => ⟨t.eval x, lookupCost letters order t x⟩⟩

omit [Fintype I] [∀ i, DecidableEq (A i)] [∀ i, Fintype (A i)] in
lemma erase_ofTable (letters : ∀ i, Roster (A i)) (order : Order I) (l : Test A) :
    erase (l.map (CFactor.ofTable letters order)) = l := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    simp only [erase, List.map_cons, List.map_map] at ih ⊢
    rw [ih]; rfl

/-- The input length `N` of Theorem 3: number of coordinates; one unit plus the binary length of
each probability; one unit per test and, per factor, one unit plus its scope size plus the
largest binary payload of its entries; the binary length of `ρ`; and `2`. This is at most the
length of any explicit encoding of the input (tables written out entry by entry). -/
def inputSize (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (order : Order I)
    (us : Roster U) (tests : U → Test A) (ρ : ℚ) : ℕ :=
  order.items.length +
    (order.items.map fun i => ((letters i).items.map fun a => 1 + scalarBits (w i a)).sum).sum +
    (us.items.map fun u => 1 + ((tests u).map fun t => 1 + (t.scope.card + factorBits t)).sum).sum +
    scalarBits ρ + 2

section facts
variable (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (order : Order I)
  (us : Roster U) (tests : U → Test A) (ρ : ℚ)

omit [(i : I) → DecidableEq (A i)] in
lemma inputSize_two : 2 ≤ inputSize w letters order us tests ρ := Nat.le_add_left _ _

omit [(i : I) → DecidableEq (A i)] in
lemma inputSize_order : Fintype.card I ≤ inputSize w letters order us tests ρ := by
  rw [← order.length]; unfold inputSize; omega

omit [(i : I) → DecidableEq (A i)] in
lemma inputSize_letters (i : I) :
    (letters i).items.length ≤ inputSize w letters order us tests ρ := by
  have h1 := List.length_le_sum_map (letters i).items (fun a => scalarBits (w i a))
  have h2 := List.mem_le_sum_map order.items
    (fun i => ((letters i).items.map fun a => 1 + scalarBits (w i a)).sum) (order.all i)
  unfold inputSize; omega

omit [(i : I) → DecidableEq (A i)] in
lemma inputSize_weight (i : I) (a : A i) :
    scalarBits (w i a) ≤ inputSize w letters order us tests ρ := by
  have h1 := List.mem_le_sum_map (letters i).items (fun a => 1 + scalarBits (w i a))
    ((letters i).all a)
  have h2 := List.mem_le_sum_map order.items
    (fun i => ((letters i).items.map fun a => 1 + scalarBits (w i a)).sum) (order.all i)
  unfold inputSize; omega

omit [(i : I) → DecidableEq (A i)] in
lemma inputSize_tests : us.items.length ≤ inputSize w letters order us tests ρ := by
  have h1 := List.length_le_sum_map us.items
    (fun u => ((tests u).map fun t => 1 + (t.scope.card + factorBits t)).sum)
  unfold inputSize; omega

omit [(i : I) → DecidableEq (A i)] in
lemma inputSize_test (u : U) :
    (tests u).length + ((tests u).map fun t => factorBits t).sum ≤
      inputSize w letters order us tests ρ := by
  have h1 := List.mem_le_sum_map us.items
    (fun u => 1 + ((tests u).map fun t => 1 + (t.scope.card + factorBits t)).sum) (us.all u)
  have h2 : (tests u).length + ((tests u).map fun t => factorBits t).sum ≤
      ((tests u).map fun t => 1 + (t.scope.card + factorBits t)).sum := by
    induction tests u with
    | nil => simp
    | cons t l ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
  unfold inputSize; omega

omit [(i : I) → DecidableEq (A i)] in
lemma inputSize_rho : scalarBits ρ ≤ inputSize w letters order us tests ρ := by
  unfold inputSize; omega

omit [(i : I) → DecidableEq (A i)] in
lemma ofTable_bdd (u : U) :
    Bdd ((tests u).map (CFactor.ofTable letters order))
      (inputSize w letters order us tests ρ) (2 * inputSize w letters order us tests ρ + 1)
      (inputSize w letters order us tests ρ) := by
  have h0 := inputSize_test w letters order us tests ρ u
  have hb : ∀ t ∈ tests u, ∀ x : Word A, scalarBits (t.eval x).1 + scalarBits (t.eval x).2 ≤
      inputSize w letters order us tests ρ := fun t ht x => by
    have h1 : scalarBits (t.eval x).1 + scalarBits (t.eval x).2 ≤ factorBits t :=
      Finset.le_sup (f := fun x : Word A => scalarBits (t.eval x).1 + scalarBits (t.eval x).2)
        (mem_univ x)
    have h2 := List.mem_le_sum_map (tests u) (fun t => factorBits t) ht
    omega
  refine ⟨by rw [List.length_map]; omega, fun s hs x => ?_, fun s hs x => ?_⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    have h1 := hb t ht x
    have h2 := List.sum_filter_le order.items (fun i => (letters i).items.length)
      (fun i => decide (i ∈ t.scope))
    have h3 : (order.items.map fun i => (letters i).items.length).sum ≤
        inputSize w letters order us tests ρ := by
      have : ∀ l : List I, (l.map fun i => (letters i).items.length).sum ≤
          (l.map fun i => ((letters i).items.map fun a => 1 + scalarBits (w i a)).sum).sum := by
        intro l
        induction l with
        | nil => simp
        | cons i l ih =>
          have := List.length_le_sum_map (letters i).items (fun a => scalarBits (w i a))
          simp only [List.map_cons, List.sum_cons]; omega
      have := this order.items
      unfold inputSize; omega
    change lookupCost letters order t x ≤ _
    unfold lookupCost
    omega
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    exact hb t ht x

end facts

lemma root_T {N c : ℕ} (hN : 2 ≤ N) : 32 * (N+3)^3 * c ≤ (N + c)^15 := by
  have hX : 2 ≤ N + c := by omega
  have h32 : 32 ≤ (N + c)^5 := (by decide : 32 = 2^5) ▸ Nat.pow_le_pow_left hX 5
  have h3 : N + 3 ≤ (N + c)^3 := by
    have : N + 3 ≤ N^3 := by nlinarith [Nat.pow_le_pow_left hN 2]
    exact this.trans (Nat.pow_le_pow_left (Nat.le_add_right _ _) 3)
  calc 32 * (N+3)^3 * c ≤ (N + c)^5 * ((N + c)^3)^3 * (N + c) :=
        Nat.mul_le_mul (Nat.mul_le_mul h32 (Nat.pow_le_pow_left h3 3)) (Nat.le_add_left _ _)
    _ = _ := by ring

/-- **Theorem 3, bit cost.** For every input, the instrumented program returns exactly the list
of `compress`, and its total bit charge is at most `(N + ⌈1/ρ⌉)^(2100 · 2^d)`. -/
theorem compress_bit_cost (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (order : Order I)
    (d : ℕ) (ρ : ℚ) (hp : 0 < ρ) (us : Roster U) (tests : U → Test A) :
    (ccompress w letters order d ρ hp us
        (fun u => (tests u).map (CFactor.ofTable letters order))).val =
      (compress w letters order d ρ hp us tests).1 ∧
    (ccompress w letters order d ρ hp us
        (fun u => (tests u).map (CFactor.ofTable letters order))).cost ≤
      (inputSize w letters order us tests ρ + ⌈1/ρ⌉₊) ^ (2100 * 2^d) := by
  constructor
  · rw [ccompress_val]
    simp only [erase_ofTable]
  set N := inputSize w letters order us tests ρ with hN
  have hN2 : 2 ≤ N := inputSize_two w letters order us tests ρ
  have hc : 1 ≤ ⌈1/ρ⌉₊ := Nat.ceil_pos.mpr (by positivity)
  set T := 32 * (N+3)^3 * ⌈1/ρ⌉₊ with hT
  have hTN : 32 * (N+3)^3 ≤ T := Nat.le_mul_of_pos_right _ hc
  have hN3 : N + 3 ≤ (N+3)^3 := by nlinarith [Nat.pow_le_pow_left (show 1 ≤ N+3 by omega) 2]
  have hN32 : (N + 3)^2 ≤ (N+3)^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have hn := inputSize_order w letters order us tests ρ
  have hh := inputSize_tests w letters order us tests ρ
  have h := ccompress_cost_aux w letters order (W := N) (alpha := N) (R := N)
    (fun i a => Fits.ofBits (inputSize_weight w letters order us tests ρ i a))
    (fun i => inputSize_letters w letters order us tests ρ i) d T ρ hp us
    (fun u => (tests u).map (CFactor.ofTable letters order)) N (2 * N + 1) N
    (fun u => ofTable_bdd w letters order us tests ρ u)
    (Fits.ofBits (inputSize_rho w letters order us tests ρ))
    (by
      rw [hT]
      refine Nat.mul_le_mul_right _ ?_
      rw [mul_assoc]
      refine Nat.mul_le_mul_left _ ?_
      calc (Fintype.card I + 1)^2 * (us.items.length + 1) ≤ (N+3)^2 * (N+3) :=
            Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (by omega)
        _ = _ := by ring)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by
      have : pinB (Fintype.card I) ≤ (N+3)^2 := by
        unfold pinB; nlinarith
      omega)
  refine h.trans ?_
  have h1 : 1 ≤ N + ⌈1/ρ⌉₊ := by omega
  calc T ^ (KK * (2^(d+1) - 1)) ≤ ((N + ⌈1/ρ⌉₊)^15) ^ (KK * (2^(d+1) - 1)) :=
        Nat.pow_le_pow_left (root_T hN2) _
    _ = (N + ⌈1/ρ⌉₊) ^ (15 * (KK * (2^(d+1) - 1))) := by rw [← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right h1 (by
        have : 2^(d+1) - 1 ≤ 2 * 2^d := by rw [pow_succ]; omega
        calc 15 * (KK * (2^(d+1) - 1)) ≤ 15 * (KK * (2 * 2^d)) := by gcongr
          _ = 2100 * 2^d := by simp only [KK]; ring)

end ProductPanel
end ThresholdCounting
