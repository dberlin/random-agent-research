module

public import FormulaComposition.EntropyGrid
public import FormulaComposition.EntropyBucket
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace FormulaComposition.Entropy
open Finset Real Filter FormulaComposition.Count
open scoped Classical
noncomputable section

variable {u : ℕ}

abbrev Bin := Fin 4000000000000

def rate (i : Bin) := (i.val : ℝ) / 10^12

def Scissors (i : Bin) (c a : Hole 2 u) (d : Tree 2 u) :=
  (c.leavesCtx : ℝ) * price 2 u ≤ rate i ∧
  (a.leavesCtx : ℝ) * price 2 u ≤ 3-2/10^11-rate i ∧
  (d.leaves : ℝ) * price 2 u ≤ 5/10^11 ∧
  (c.leavesCtx : ℝ) * price 2 u ≤ 2-9/10^11 ∧
  ((a.plug d).leaves : ℝ) * price 2 u ≤ 2-1/10^10

def Trim (P : Piece 2 u) := ∃ (i : Bin) (c a : Hole 2 u) (d : Tree 2 u),
  P = sub (c.plug (a.plug d)) ∧ Scissors i c a d

def Peak (P : Piece 2 u) := ∃ (g : Bool) (c : Hole 2 u) (a b : Tree 2 u),
  P = sub (c.plug (.gate g a b)) ∧
  (c.leavesCtx : ℝ) * price 2 u ≤ 1+2/10^10 ∧
  (a.leaves : ℝ) * price 2 u ≤ 1+2/10^10 ∧
  (b.leaves : ℝ) * price 2 u ≤ 1+2/10^10

theorem trim_cut (c : Hole 2 u) (a : Tree 2 u) (hv : price 2 u < 1/10^12)
    (h : ((c.plug a).leaves : ℝ) * price 2 u ≤ 3 + 1/10^18)
    (h1 : 1+1/10^10 < (a.leaves : ℝ) * price 2 u)
    (h2 : (a.leaves : ℝ) * price 2 u < 2-1/10^10) : Trim (sub (c.plug a)) := by
  have hp := price_pos 2 u
  rw [Context.leaves_plug,Nat.cast_add,add_mul] at h
  obtain ⟨w,g,p,q,rfl,hs,ha,hb⟩ := split_tree a (25/10^12) _ hp (by linarith) (by linarith)
  have ht : 0 ≤ c.leavesCtx * price 2 u := by positivity
  let n := ⌊(c.leavesCtx : ℝ) * price 2 u * 10^12⌋₊
  have hn : (n:ℝ) ≤ (c.leavesCtx : ℝ) * price 2 u * 10^12 := Nat.floor_le (by positivity)
  have hm : (c.leavesCtx : ℝ) * price 2 u * 10^12 < n + 1 := Nat.lt_floor_add_one _
  have hn' : n + 1 < 4000000000000 := by
    have hh : (n : ℝ) + 1 < 4000000000000 := by linarith
    exact_mod_cast hh
  refine ⟨⟨n+1,hn'⟩,c,w,.gate g p q,rfl,?_⟩
  unfold Scissors rate
  simp only [Context.leaves_plug,Formula.leaves_gate,Nat.cast_add,Nat.cast_one,add_mul] at *
  constructor
  · linarith
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem decompose (t : Tree 2 u) (hv : price 2 u < 1/10^12)
    (h0 : 2 ≤ t.leaves * price 2 u) (h : t.leaves * price 2 u ≤ 3+1/10^18) :
    Trim (sub t) ∨ Peak (sub t) := by
  obtain ⟨c,g,a,b,rfl,hs,ha,hb⟩ := split_tree t (2-1/10^10) _ (price_pos 2 u)
    (by linarith) (by linarith)
  by_cases hl : 1+1/10^10 < a.leaves * price 2 u
  · left
    obtain ⟨w,_,he⟩ := child_cut c g a b
    rw [← he] at h ⊢; exact trim_cut w a hv h hl ha
  by_cases hr : 1+1/10^10 < b.leaves * price 2 u
  · left
    obtain ⟨w,_,he⟩ := child_cut c g b a
    rw [← bind_ctx,gate_swap,bind_ctx,← he]
    apply trim_cut w b hv _ hr hb
    rw [he]
    simp only [Context.leaves_plug,Formula.leaves_gate,Nat.cast_add] at h ⊢
    linarith
  right
  refine ⟨g,c,a,b,rfl,?_,by linarith,by linarith⟩
  simp only [Context.leaves_plug,Formula.leaves_gate,Nat.cast_add,add_mul] at h hs
  linarith

end
end FormulaComposition.Entropy

#print axioms FormulaComposition.Entropy.decompose
