module
public import SharedSummaries.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

noncomputable section
namespace SharedSummaries
open Finset Module
open scoped Classical

/-- The two inputs of each AND are arbitrary affine combinations of the
raw word and earlier AND outputs. The final affine layer is shared, has
arbitrary fan-out, and contributes nothing to the AND count. -/
structure AndCircuit (b k : ℕ) where
  raw : Fin k → Bool → Word (2*b) →ₗ[Bit] Bit
  bias : Fin k → Bool → Bit
  taps : ∀ i : Fin k, Bool → Word i.val →ₗ[Bit] Bit
  gate : Fin k → Word (2*b) → Bit
  valid : ∀ i x, gate i x =
    (bias i false + raw i false x + taps i false (fun j => gate (Fin.castLT j (Nat.lt_trans j.isLt i.isLt)) x)) *
    (bias i true + raw i true x + taps i true (fun j => gate (Fin.castLT j (Nat.lt_trans j.isLt i.isLt)) x))
  offset : Word b
  direct : Word (2*b) →ₗ[Bit] Word b
  output : Word k →ₗ[Bit] Word b

namespace AndCircuit
variable {b k : ℕ} (C : AndCircuit b k)

def eval (x : Word (2*b)) : Word b :=
  C.offset + C.direct x + C.output (fun j => C.gate j x)

abbrev Readings (s : ℕ) := Fin s × Bool → Bit

def forms {s : ℕ} (hs : s ≤ k) : Word (2*b) →ₗ[Bit] Readings s :=
  LinearMap.pi (fun i : Fin s × Bool => C.raw (Fin.castLE hs i.1) i.2)

theorem gates_equal {s : ℕ} (hs : s ≤ k) (x y : Word (2*b))
    (h : C.forms hs x = C.forms hs y) (i : Fin k) (hi : i.val < s) : C.gate i x = C.gate i y := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have earlier : (fun j : Fin i.val => C.gate (Fin.castLT j (Nat.lt_trans j.isLt i.isLt)) x) =
        (fun j : Fin i.val => C.gate (Fin.castLT j (Nat.lt_trans j.isLt i.isLt)) y) := by
      funext j; exact ih _ j.isLt (Nat.lt_trans j.isLt hi)
    have eq (t : Bool) : C.raw i t x = C.raw i t y := congrFun h (⟨i.val,hi⟩,t)
    rw [C.valid i x,C.valid i y,earlier,eq,eq]

def late (k s : ℕ) : Word (k-s) →ₗ[Bit] Word k where
  toFun v i := if hi : s ≤ i.val then v ⟨i.val-s, by omega⟩ else 0
  map_add' x y := by funext i; by_cases hi : s ≤ i.val <;> simp [hi]
  map_smul' a x := by funext i; by_cases hi : s ≤ i.val <;> simp [hi]

theorem late_range {s : ℕ} (x : Word k) (hx : ∀ i, i.val < s → x i = 0) :
    x ∈ LinearMap.range (late k s) := by
  refine ⟨fun j => x ⟨j.val+s,by omega⟩, ?_⟩
  funext i
  by_cases hi : s ≤ i.val
  · simp [late,hi,Nat.sub_add_cancel hi]
  · simp [late,hi,hx i (by omega)]

/-- Quotient the output by all columns associated with the final k−s
nonlinear gates. Retain the full quotient, even if columns were dependent. -/
theorem eliminate {s : ℕ} (hs : s ≤ k) :
    ∃ (m : ℕ) (P : Word b →ₗ[Bit] Word m), b-(k-s) ≤ m ∧ Function.Surjective P ∧
      ∀ (x d : Word (2*b)), C.forms hs d = 0 →
        P (C.eval (x+d)) = P (C.eval x) + P (C.direct d) := by
  let H := LinearMap.range (C.output.comp (late k s))
  let m := finrank Bit (Word b ⧸ H)
  let e : (Word b ⧸ H) ≃ₗ[Bit] Word m := LinearEquiv.ofFinrankEq _ _ (by rw [finrank_pi, Fintype.card_fin])
  let P := e.toLinearMap.comp H.mkQ
  have hr : finrank Bit H ≤ k-s := by
    simpa only [Word,finrank_pi,Fintype.card_fin] using (C.output.comp (late k s)).finrank_range_le
  have he : m + finrank Bit H = b := by
    simpa only [Word,finrank_pi,Fintype.card_fin] using H.finrank_quotient_add_finrank
  refine ⟨m,P,by omega,e.surjective.comp H.mkQ_surjective,?_⟩
  intro x d hd
  have hxy : C.forms hs (x+d) = C.forms hs x := by rw [map_add,hd,add_zero]
  let a := fun i => C.gate i (x+d)
  let a' := fun i => C.gate i x
  have hrange : C.output (a-a') ∈ H := by
    obtain ⟨w,hw⟩ := late_range (s := s) (a-a') (by
      intro i hi; exact sub_eq_zero.mpr (C.gates_equal hs _ _ hxy i hi))
    exact ⟨w,by simp [hw]⟩
  have hz : P (C.output (a-a')) = 0 := by
    change e (Submodule.Quotient.mk _) = 0
    rw [(Submodule.Quotient.mk_eq_zero H).mpr hrange,map_zero]
  rw [map_sub,map_sub,sub_eq_zero] at hz
  change P (C.offset + C.direct (x+d) + C.output a) = P (C.offset + C.direct x + C.output a') + _
  simp only [map_add,hz]; abel

#print axioms eliminate
end AndCircuit
end SharedSummaries
