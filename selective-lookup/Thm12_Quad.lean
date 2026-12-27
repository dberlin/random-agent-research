module

public import Thm12_Net

/-!
# Theorem 12: the bit is quadratic in the addresses

For a typed net the value of an address gate of the two linear layers is a
linear form in the address bits (`Net5.addr_linear`), so the output, an XOR of
ANDs "table gate AND two address gates", is a quadratic polynomial over `F₂`
in the address bits: `Net5.quadraticInAddr`.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped Classical

noncomputable section

namespace Thm12

open Thm6 (xorL)

variable {b B : ℕ}

@[simp] theorem bitZ_false : bitZ false = 0 := rfl

@[simp] theorem bitZ_true : bitZ true = 1 := rfl

theorem bitZ_xor (a c : Bool) : bitZ (xor a c) = bitZ a + bitZ c := by
  cases a <;> cases c <;> simp [bitZ]
  decide

theorem bitZ_and (a c : Bool) : bitZ (a && c) = bitZ a * bitZ c := by
  cases a <;> cases c <;> simp [bitZ]

theorem bitZ_xorL_range (n : ℕ) (f : ℕ → Bool) :
    bitZ (xorL ((List.range n).map f)) = ∑ i ∈ range n, bitZ (f i) := by
  induction n with
  | zero => simp [Thm6.xorL]
  | succ n ih =>
    rw [List.range_succ, List.map_append, sum_range_succ, ← ih]
    simp only [List.map_cons, List.map_nil]
    induction (List.range n).map f with
    | nil => simp [Thm6.xorL]
    | cons a L ihL =>
      simp only [List.cons_append, Thm6.xorL_cons, bitZ_xor, ihL]
      ring

/-- The `p`-th standard address vector. -/
def eOf (p : Fin B × Fin b) : Fin B → Word b := fun i j => decide ((i, j) = p)

/-- The all-zero address. -/
def zeroAddr : Fin B → Word b := fun _ _ => false

namespace Net5

variable (N : Net5 b B)

theorem val_addr_add {l : ℕ} (hl : l ≤ 2) (i : ℕ) (u v : Fin B → Word b) :
    N.val (zeroTable, fun i j => xor (u i j) (v i j)) l i =
      xor (N.val (zeroTable, u) l i) (N.val (zeroTable, v) l i) := by
  have e : ((zeroTable, fun i j => xor (u i j) (v i j)) : LookupInput b B) =
      xorInput (zeroTable, u) (zeroTable, v) := by
    unfold xorInput
    refine Prod.ext ?_ rfl
    funext w
    simp [zeroTable]
  rw [e, N.val_xorInput _ _ l hl i]

theorem val_zeroAddr {l : ℕ} (hl : l ≤ 2) (i : ℕ) :
    N.val ((zeroTable : Word b → Bool), (zeroAddr : Fin B → Word b)) l i = false := by
  have h := N.val_addr_add hl i zeroAddr zeroAddr
  have e : (fun i j => xor (zeroAddr i j) (zeroAddr i j)) = (zeroAddr : Fin B → Word b) := by
    funext i j
    simp [zeroAddr]
  rw [e] at h
  cases hc : N.val ((zeroTable : Word b → Bool), (zeroAddr : Fin B → Word b)) l i
  · rfl
  · rw [hc] at h
    simp at h

/-- An address gate of the linear layers is a linear form in the address bits. -/
theorem addr_linear {l : ℕ} (hl : l ≤ 2) (i : ℕ) (x : Fin B → Word b) :
    bitZ (N.val (zeroTable, x) l i) =
      ∑ p : Fin B × Fin b, bitZ (x p.1 p.2) * bitZ (N.val (zeroTable, eOf p) l i) := by
  set xR : Finset (Fin B × Fin b) → (Fin B → Word b) :=
    fun S i j => x i j && decide ((i, j) ∈ S) with hxR
  have key : ∀ S : Finset (Fin B × Fin b), bitZ (N.val (zeroTable, xR S) l i) =
      ∑ p ∈ S, bitZ (x p.1 p.2) * bitZ (N.val (zeroTable, eOf p) l i) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have e : xR ∅ = (zeroAddr : Fin B → Word b) := by
        funext i j
        simp [hxR, zeroAddr]
      rw [e, N.val_zeroAddr hl i]
      simp
    | insert p S hp ih =>
      obtain ⟨p1, p2⟩ := p
      have esplit : xR (insert (p1, p2) S) =
          fun i j => xor ((fun i j => x i j && decide ((i, j) = (p1, p2))) i j) (xR S i j) := by
        funext i' j'
        simp only [hxR, mem_insert]
        by_cases h1 : (i', j') = (p1, p2)
        · have h2 : ((p1, p2) ∈ S) = False := by
            simp only [eq_iff_iff, iff_false]
            exact hp
          simp [h1, h2]
        · by_cases h2 : (i', j') ∈ S <;> simp [h1, h2]
      rw [esplit, N.val_addr_add hl i, bitZ_xor, ih, sum_insert hp]
      congr 1
      by_cases hxp : x p1 p2 = true
      · have e : (fun i j => x i j && decide ((i, j) = (p1, p2))) =
            (eOf (p1, p2) : Fin B → Word b) := by
          funext i' j'
          by_cases h1 : (i', j') = (p1, p2)
          · rw [Prod.mk.injEq] at h1
            obtain ⟨rfl, rfl⟩ := h1
            simp [eOf, hxp]
          · simp [eOf, h1]
        rw [e]
        simp only [hxp, bitZ_true, one_mul]
      · have hxp' : x p1 p2 = false := by
          cases hc : x p1 p2
          · rfl
          · exact absurd hc hxp
        have e : (fun i j => x i j && decide ((i, j) = (p1, p2))) =
            (zeroAddr : Fin B → Word b) := by
          funext i' j'
          by_cases h1 : (i', j') = (p1, p2)
          · rw [Prod.mk.injEq] at h1
            obtain ⟨rfl, rfl⟩ := h1
            simp [zeroAddr, hxp']
          · simp [zeroAddr, h1]
        rw [e, N.val_zeroAddr hl i]
        simp [hxp']
  have e : xR univ = x := by
    funext i j
    simp [hxR]
  have := key univ
  rwa [e] at this

/-- **The bit is of degree at most two in the addresses.** -/
theorem quadraticInAddr (hN : N.WF) (hT : N.Typed) : QuadraticInAddr N.circuit := by
  intro Y
  classical
  choose s₀ s₁ s₂ hsrc ht ha₁ ha₂ hval using fun i (hi : i < N.width 3) =>
    N.val_and_typed hT hi
  set A := (range (N.width 3)).attach with hA
  set F : {i // i ∈ range (N.width 3)} → (Fin B × Fin b) → (Fin B × Fin b) → ZMod 2 :=
    fun i p q => bitZ (N.val (Y, zeroAddr) 2 (s₀ i.1 (mem_range.mp i.2))) *
      bitZ (N.val (zeroTable, eOf p) 2 (s₁ i.1 (mem_range.mp i.2))) *
      bitZ (N.val (zeroTable, eOf q) 2 (s₂ i.1 (mem_range.mp i.2))) with hF
  refine ⟨0, fun _ => 0, fun p q => ∑ i ∈ A, F i p q, fun x => ?_⟩
  rw [N.circuit_eval hN, N.val_out, bitZ_xorL_range]
  simp only [zero_add, zero_mul, sum_const_zero, add_zero]
  rw [← sum_attach (range (N.width 3)) fun i => bitZ (N.val (Y, x) 3 i), ← hA]
  have e1 : ∀ p q : Fin B × Fin b,
      (∑ i ∈ A, F i p q) * bitZ (x p.1 p.2) * bitZ (x q.1 q.2) =
        ∑ i ∈ A, F i p q * bitZ (x p.1 p.2) * bitZ (x q.1 q.2) := by
    intro p q
    rw [sum_mul, sum_mul]
  rw [sum_congr rfl fun p (_ : p ∈ (univ : Finset (Fin B × Fin b))) =>
    sum_congr rfl fun q (_ : q ∈ (univ : Finset (Fin B × Fin b))) => e1 p q]
  rw [sum_congr rfl fun p (_ : p ∈ (univ : Finset (Fin B × Fin b))) =>
    Finset.sum_comm (s := (univ : Finset (Fin B × Fin b))) (t := A)
      (f := fun q i => F i p q * bitZ (x p.1 p.2) * bitZ (x q.1 q.2))]
  rw [Finset.sum_comm (s := (univ : Finset (Fin B × Fin b))) (t := A)
    (f := fun p i => ∑ q : Fin B × Fin b, F i p q * bitZ (x p.1 p.2) * bitZ (x q.1 q.2))]
  refine sum_congr rfl fun i _ => ?_
  have hi : i.1 < N.width 3 := mem_range.mp i.2
  rw [hval i.1 hi Y x, bitZ_and, bitZ_and, ht i.1 hi Y x zeroAddr,
    N.addr_linear (by norm_num) (s₁ i.1 hi) x, N.addr_linear (by norm_num) (s₂ i.1 hi) x,
    mul_assoc, Finset.sum_mul_sum, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun q _ => ?_
  simp only [hF]
  ring

end Net5

end Thm12

end

end SelectiveLookup
