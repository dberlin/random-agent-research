module

public import PrimeLookup

@[expose] public section

namespace PrimeLookup

open Finset
noncomputable section

/-- Input wires count literal occurrences, not just the distinct coordinates read. -/
def BottomWire.pinCount {I : Type} [Fintype I] {b : ℕ} (w : BottomWire I b) : ℕ :=
  w.table.length + ∑ i, (w.addr i).length

namespace Chunks

variable {I : Type} {b D : ℕ}

/-- Give one extra coordinate to each of the first `b % D` chunks. -/
def width (b : ℕ) (j : Fin D) : ℕ := b / D + if j.val < b % D then 1 else 0

theorem balanced (b : ℕ) (j k : Fin D) : width b j ≤ width b k + 1 := by
  unfold width
  split_ifs <;> omega

theorem width_le (b : ℕ) (j : Fin D) : width b j ≤ b ⌈/⌉ D := by
  rw [Nat.ceilDiv_eq_add_pred_div, Nat.le_div_iff_mul_le (Nat.zero_lt_of_lt j.isLt)]
  have h := Nat.div_add_mod b D
  unfold width
  rw [add_mul, mul_comm (b / D)]
  split <;> simp only [one_mul, zero_mul] <;> omega

theorem sum_width (b : ℕ) (hD : 0 < D) : ∑ j : Fin D, width b j = b := by
  have hf : (range D).filter (fun j => j < b % D) = range (b % D) := by
    ext j
    simp only [mem_filter, mem_range]
    exact and_iff_right_of_imp fun h => h.trans (Nat.mod_lt b hD)
  unfold width
  rw [sum_add_distrib, Fin.sum_univ_eq_sum_range (fun j => if j < b % D then 1 else 0),
    ← sum_filter, hf]
  simpa using Nat.div_add_mod b D

/-- A bijection makes the chunk positions disjoint and exhaustive. -/
def coord (b : ℕ) (hD : 0 < D) : (Σ j : Fin D, Fin (width b j)) ≃ Fin b :=
  Fintype.equivOfCardEq (by simp [Fintype.card_sigma, sum_width b hD])

def part (hD : 0 < D) (u : Fin b → Bool) (j : Fin D) : Fin (width b j) → Bool :=
  fun k => u (coord b hD ⟨j, k⟩)

theorem part_ext (hD : 0 < D) {u v : Fin b → Bool}
    (h : ∀ j, part hD u j = part hD v j) : u = v := by
  funext a
  obtain ⟨⟨j, k⟩, rfl⟩ := (coord b hD).surjective a
  exact congrFun (h j) k

/-- A table wire per word and one indicator per address, chunk and value.
For width zero there is exactly one function from `Fin 0` to `Bool`. -/
abbrev Signal (I : Type) (b D : ℕ) :=
  (Fin b → Bool) ⊕ (I × (Σ j : Fin D, Fin (width b j) → Bool))

def term (hD : 0 < D) (i : I) (u : Fin b → Bool) : Option (Fin D) → Signal I b D
  | none => .inl u
  | some j => .inr (i, ⟨j, part hD u j⟩)

def identity (_ : Signal I b D) (z : Unit → Bool) : Bool := z ()

theorem lower (q : ℕ) (g : Signal I b D) : LowerSignal q (identity g) := .skip

variable [DecidableEq I]

def indicator (hD : 0 < D) (i : I) (j : Fin D) (v : Fin (width b j) → Bool) :
    BottomWire I b :=
  ⟨Function.update (fun _ => []) i (List.ofFn fun k => (coord b hD ⟨j, k⟩, v k)), [], false⟩

def wire (hD : 0 < D) (e : Σ _ : Signal I b D, Unit) : BottomWire I b :=
  match e.1 with
  | .inl u => BottomWire.unaryTable (u, true)
  | .inr (i, ⟨j, v⟩) => indicator hD i j v

def bits (hD : 0 < D) (y : (Fin b → Bool) → Bool) (x : I → Fin b → Bool)
    (g : Signal I b D) : Bool := identity g (fun a => (wire hD ⟨g, a⟩).eval y x)

theorem eval_indicator (hD : 0 < D) (y : (Fin b → Bool) → Bool) (x : I → Fin b → Bool)
    (i : I) (j : Fin D) (v : Fin (width b j) → Bool) :
    (indicator hD i j v).eval y x = decide (part hD (x i) j = v) := by
  have h : (∀ l, BottomWire.holds ((indicator hD i j v).addr l) (x l)) ↔
      part hD (x i) j = v := by
    constructor
    · intro hall
      funext k
      have hi := hall i
      simp only [indicator, Function.update_self] at hi
      exact hi _ (List.mem_ofFn.mpr ⟨k, rfl⟩)
    · intro hv l
      by_cases hl : l = i
      · subst l
        simp only [indicator, Function.update_self]
        intro p hp
        obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hp
        exact congrFun hv k
      simp [indicator, BottomWire.holds, Function.update_of_ne hl]
  simp only [BottomWire.eval, h]
  simp [BottomWire.signed, BottomWire.tableBit, indicator, BottomWire.holds]

theorem product (hD : 0 < D) (y : (Fin b → Bool) → Bool) (x : I → Fin b → Bool)
    (i : I) (u : Fin b → Bool) :
    (∏ a, (bits hD y x (term hD i u a)).toNat) = if x i = u then (y u).toNat else 0 := by
  rw [Fintype.prod_option]
  have ht : bits hD y x (term hD i u none) = y u := by
    simp [bits, identity, term, wire, BottomWire.eval_unaryTable]
  have hj (j : Fin D) : bits hD y x (term hD i u (some j)) =
      decide (part hD (x i) j = part hD u j) := eval_indicator hD y x i j _
  rw [ht]
  by_cases hx : x i = u
  · simp [hj, hx]
  · obtain ⟨j, hj'⟩ := not_forall.mp (mt (part_ext hD) hx)
    rw [ite_eq_right hx, prod_eq_zero (mem_univ j) (by simp [hj, hj']), mul_zero]

theorem sum_product (hD : 0 < D) (y : (Fin b → Bool) → Bool) (x : I → Fin b → Bool)
    (i : I) : (∑ u, ∏ a, (bits hD y x (term hD i u a)).toNat) = (y (x i)).toNat := by
  simp only [product]
  simp

theorem cast_product {R : Type*} [CommSemiring R] (hD : 0 < D)
    (y : (Fin b → Bool) → Bool) (x : I → Fin b → Bool) (i : I) (u : Fin b → Bool) :
    (∏ a, ((bits hD y x (term hD i u a)).toNat : R)) =
      if x i = u then ((y u).toNat : R) else 0 := by
  rw [← Nat.cast_prod, product]
  split <;> simp

theorem cast_sum_product {R : Type*} [CommSemiring R] (hD : 0 < D)
    (y : (Fin b → Bool) → Bool) (x : I → Fin b → Bool) (i : I) :
    (∑ u, ∏ a, ((bits hD y x (term hD i u a)).toNat : R)) = ((y (x i)).toNat : R) := by
  simp only [← Nat.cast_prod, ← Nat.cast_sum, sum_product]

variable [Fintype I]

theorem wireCount (I : Type) [Fintype I] (b D : ℕ) :
    Fintype.card (Σ _ : Signal I b D, Unit) =
      2 ^ b + Fintype.card I * ∑ j : Fin D, 2 ^ width b j := by
  simp [Signal, Fintype.card_sigma]

theorem wireCount_le (I : Type) [Fintype I] (b D : ℕ) :
    Fintype.card (Σ _ : Signal I b D, Unit) ≤
      2 ^ b + Fintype.card I * D * 2 ^ (b ⌈/⌉ D) := by
  rw [wireCount, mul_assoc]
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  simpa using sum_le_sum (s := univ) (fun j _ => Nat.pow_le_pow_right
    (show 0 < 2 by decide) (width_le b (j : Fin D)))

theorem indicator_pins (hD : 0 < D) (i : I) (j : Fin D) (v : Fin (width b j) → Bool) :
    (indicator hD i j v).pinCount = width b j := by
  unfold BottomWire.pinCount
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp [indicator]
  · intro l _ hl
    simp [indicator, Function.update_of_ne hl]

theorem inputCount (I : Type) [Fintype I] [DecidableEq I] (b : ℕ) (hD : 0 < D) :
    (∑ e : Σ _ : Signal I b D, Unit, (wire hD e).pinCount) =
      2 ^ b + Fintype.card I * ∑ j : Fin D, width b j * 2 ^ width b j := by
  have ht (u : Fin b → Bool) :
      (BottomWire.unaryTable (I := I) (u, true)).pinCount = 1 := by
    simp [BottomWire.pinCount, BottomWire.unaryTable]
  rw [Fintype.sum_sigma, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [Fintype.sum_sigma, wire, ht, indicator_pins, mul_comm]

end Chunks
end
end PrimeLookup
