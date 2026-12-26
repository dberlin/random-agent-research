module

public import LookupAsymptotic
public import LookupDirect
public import LookupDecode
public import LookupSynthesis

@[expose] public section

namespace PrimeLookup

open Finset

/-- One copy of the fixed product gadget for every address and table word. -/
abbrev LookupTerms (I : Type) (b p : ℕ) (a : ℕ+) (s : ℕ) :=
  I × (Fin b → Bool) × ProductTerm p a s

variable {p s D : ℕ} {a : ℕ+} {es : List ℕ+}

/-- Exact lookup at positive profile degree. The layer-two inputs are the
actual chunk and table wires; each has exactly one outgoing occurrence from
layer one. The bound for the remaining circuit charges unshared gate trees
and every parallel copy of an edge to the output. -/
theorem chunkedLookup (hp : p.Prime) (hD : 0 < D)
    (hd : lookupDegree p (a :: es) s = D)
    (I : Type) [DecidableEq I] [Fintype I] (b : ℕ)
    (target : ZMod p → ℝ) (htarget : ∀ z, |target z| = 1) :
    ∃ (test : ZMod (p ^ (s + 1)) → ℝ) (wt : LookupTerms I b p a s → ℤ)
      (f : LookupTerms I b p a s → (Chunks.Signal I b D → Bool) → Bool),
      (∀ z, |test z| = 1) ∧ (∀ j, 0 ≤ wt j) ∧
      (∀ j, UpperSignal p (Chunks.Signal I b D) (a :: es) (f j)) ∧
      (∀ j, ResidueTree p (Chunks.Signal I b D) (a :: es) (f j)
        (j.2.2.card * (groupWires p es + 1))) ∧
      (∑ j, (j.2.2.card * (groupWires p es + 1) + (wt j).natAbs)) ≤
        Fintype.card I * 2 ^ b * productWireCap p a es s ∧
      ∀ y x, physicalOutput (p := p) (e := s + 1) (I := I) (b := b) (Chunks.wire hD) Chunks.identity test wt univ 0 f y x =
        target (∑ i : I, if y (x i) then (1 : ZMod p) else 0) := by
  have hL : Fintype.card (Option (Fin D)) = upperT p (a :: es) + s * upperL p (a :: es) := by
    rw [Fintype.card_option, Fintype.card_fin]
    unfold lookupDegree at hd
    omega
  obtain ⟨w, g, hw, hg, tree, cost, hprod⟩ :=
    upper_product_synthesis (α := Chunks.Signal I b D) hp a es s hL
  obtain ⟨test, ht, htest⟩ := outputDecoder_sum hp s target htarget
  let wt := fun j : LookupTerms I b p a s => w j.2.2
  let f := fun j : LookupTerms I b p a s => g (Chunks.term hD j.1 j.2.1) j.2.2
  refine ⟨test, wt, f, ht, fun j => (hw j.2.2).1, fun j => hg _ _, fun j => tree _ _, ?_, ?_⟩
  · simp only [LookupTerms, wt, Fintype.sum_prod_type]
    simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      smul_eq_mul, ← mul_assoc]
    exact Nat.mul_le_mul_left _ cost
  intro y x
  let X := Chunks.bits hD y x
  have hterm (i : I) (u : Fin b → Bool) :=
    product_sum_zmod (p := p) (s := s) w (fun T => g (Chunks.term hD i u) T X)
      (fun l => X (Chunks.term hD i u l)) (hprod (Chunks.term hD i u) X)
  unfold physicalOutput
  rw [Int.cast_zero, zero_add]
  change test (∑ j : LookupTerms I b p a s, (wt j : ZMod (p ^ (s + 1))) * (f j X).toNat) = _
  simp only [LookupTerms, wt, f, Fintype.sum_prod_type, hterm, ← Finset.mul_sum]
  simp only [X, Chunks.cast_sum_product]
  simpa only [Nat.cast_sum] using htest (fun i : I => y (x i))

end PrimeLookup
