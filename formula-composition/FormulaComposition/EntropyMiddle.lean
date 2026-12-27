module

public import FormulaComposition.EntropyFiber
public import FormulaComposition.CountEight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace FormulaComposition.Entropy
open Finset Real Filter FormulaComposition.Count Blocks
open scoped Classical
noncomputable section

variable {u : ℕ} {R : Source u} {δ p q : ℝ}

structure Walls (R : Source u) (δ p q : ℝ) : Prop where
  good : Good (u^2) (cap 3 u) (price 3 u) (1/10^21) R
  sc : Scale u (u^2) δ p q
  two : Resistant R 2 p (size (3+1/10^19) u)

theorem Walls.side (s : Walls R δ p q) (hu : 2 ≤ u)
    (c : Hole 3 u) (g : Bool) (a b : Tree 3 u)
    (h : Near R δ univ (Count.bind force (ctx c) (Count.bind (test g) (sub a) (sub b))))
    (hl : c.leavesCtx + a.leaves + b.leaves ≤ cap 3 u) (ha : a.leaves * price 3 u < 3+1/10^19) :
    3 - 1/10^21 ≤ c.leavesCtx * price 3 u + b.leaves * price 3 u := by
  obtain ⟨w,hw,he⟩ := child_cut c g a b
  rw [bind_gate,bind_ctx,← he,← bind_ctx] at h
  by_contra! hs
  obtain ⟨i,hi⟩ := s.good.missing (by omega) (can_ctx w) (by rw [hw,Nat.cast_add,add_mul]; exact hs)
  have hn : Near R p (univ.erase i) (sub a) := h.pass (mem_univ i)
    (fun _ hj => ⟨mem_univ _,(mem_erase.mp hj).1⟩) s.sc.first hi force (fun _ => rfl)
  have hh := s.two _ (by simp) _ hn
  exact (not_lt.mpr (ha.le.trans (size_price_ge (by decide) hu (by norm_num))))
    (mul_lt_mul_of_pos_right hh (price_pos 3 u))

def Middle (i : Fin 3) (g : Bool) (R : Source u) :=
  ∃ (C A B : Piece 3 u), Price (1+2/10^10) C ∧ Price (2+1/10^12) A ∧ Price (2+1/10^12) B ∧
    Pins (u^2) R A i ∧ Pins (u^2) R B i ∧
    ∀ x, Count.bind force C (Count.bind (test g) A B) x false = xorValue R x

theorem middle_exists (s : Walls R δ p q) (hu : 2 ≤ u) (hv : price 3 u < 1)
    (ht : size (5+1/10^26) u * price 3 u < 5+1/10^21)
    (h : Easy R (size (5+1/10^26) u)) : ∃ z : Fin 3 × Bool, Middle z.1 z.2 R := by
  obtain ⟨f,hf,he⟩ := h
  let t := f.toNNF
  have he' (x) : sub t x false = xorValue R x := by
    simpa only [sub,t,RawFormula.eval_toNNF] using he x
  have hn : Near R δ univ (sub t) := by
    refine ⟨id,fun x => xor false (xorValue R x),fun i _ => live_xor R false i,?_⟩
    simpa [he',prob,expUnif] using s.sc.nonneg
  have hl : t.leaves ≤ cap 3 u := under_cap hu ((show (t.leaves:ℝ) ≤ size (5+1/10^26) u by
    simpa only [t,RawFormula.leaves_toNNF] using hf).trans (size_mono hu (by norm_num)))
  have hsize : t.leaves * price 3 u < 5+1/10^21 := by
    unfold t; rw [RawFormula.leaves_toNNF]; exact (mul_le_mul_of_nonneg_right hf (price_pos 3 u).le).trans_lt ht
  have lo := s.good.structure_bound s.sc (price_pos 3 u) (by norm_num; linarith) t hl hn.all
  obtain ⟨c,g,a,b,hplug,hmin,ha,hb⟩ := split_tree t (3+1/10^19) _ (price_pos 3 u)
    (by linarith) (by norm_num at lo; linarith)
  rw [← hplug,Context.leaves_plug,Formula.leaves_gate,← Nat.add_assoc] at hl hsize
  push_cast at hsize
  simp only [add_mul] at hsize hmin
  rw [← hplug,← bind_ctx,← bind_gate] at hn
  have hswap := hn
  rw [bind_gate,gate_swap,← bind_gate] at hswap
  have ha' := s.side hu c g a b hn hl ha
  have hb' := s.side hu c g b a hswap (by omega) hb
  have aa := s.good.missing (by omega) (can_sub a) (by norm_num; linarith)
  have bb := s.good.missing (by omega) (can_sub b) (by norm_num; linarith)
  have hc : c.leavesCtx * price 3 u < (↑(3:ℕ) : ℝ) - 1 - 1/10^21 := by norm_num; linarith
  obtain ⟨J,hJ,hA,hB,hAB⟩ := Count.shared s.sc hn.all hswap.all
    (s.good.missingTwo (by omega) (can_ctx c) hc) aa bb
  have hcost := s.good _ (by omega) _ (by omega) J ∅ _ _ (some (test g)) (can_sub a) (can_sub b) hA hB hAB
  have hj : (J.card : ℝ) ≤ 2 := by exact_mod_cast hJ
  norm_num at hcost
  have hx : ∃ i, i ∉ J := by
    by_contra! hh
    have hi := card_le_card (show univ ⊆ J from fun i _ => hh i)
    simp at hi; omega
  obtain ⟨i,hi⟩ := hx
  refine ⟨(i,g),ctx c,sub a,sub b,⟨_,can_ctx _,by linarith⟩,⟨_,can_sub _,by linarith⟩,
    ⟨_,can_sub _,by linarith⟩,hA i hi,hB i hi,?_⟩
  intro x; rw [bind_gate,bind_ctx,hplug,he']

end
end FormulaComposition.Entropy

#print axioms FormulaComposition.Entropy.middle_exists
