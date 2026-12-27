module

public import FormulaComposition.CountRestriction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace FormulaComposition.Count

open Function Finset Blocks Filter Real
open scoped Classical
noncomputable section

variable {k u d L : ℕ} {R : Tables k (Bits u)} {δ p q v e ε r t : ℝ}

theorem Near.relax {I : Finset (Fin k)} {A : Piece k u} (h : Near R δ I A) (hδ : δ ≤ p) : Near R p I A := by
  obtain ⟨F, T, hl, he⟩ := h
  exact ⟨F, T, hl, he.trans hδ⟩

theorem Near.all {A : Piece k u} (h : Near R δ univ A) : Fits R δ A := by
  obtain ⟨F, T, hl, he⟩ := h
  exact fun _ _ => ⟨F,T,fun i _ => hl i (mem_univ _),he⟩

theorem size_price_ge (hk : 1 ≤ k) (hu : 2 ≤ u) (hr : 0 ≤ r) : r ≤ size r u * price k u := by
  have hp : 0 < log (u : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < u))
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ht : 0 < (u : ℝ) := by positivity
  have hh := log_le_log ht (show (u : ℝ) ≤ alpha k u by unfold alpha; nlinarith)
  have hi : size r u * price k u = r * log (alpha k u) / log u := by
    unfold size price info logb; field_simp
  rw [hi, le_div_iff₀ hp]
  exact mul_le_mul_of_nonneg_left hh hr

structure Shield (R : Tables k (Bits u)) (δ p q e r t : ℝ) : Prop where
  good : Good (u^2) (cap k u) (price k u) e R
  sc : Scale u (u^2) δ p q
  one : Resistant R (k-1) p (size r u)
  two : Resistant R (k-2) q (size t u)

private theorem Shield.side (s : Shield R δ p q e r t) (hu : 2 ≤ u) (hk : 1 ≤ k)
    (hr : 0 ≤ r) (c : Hole k u) (g : Bool) (a b : Tree k u)
    (h : Near R δ univ (bind force (ctx c) (bind (test g) (sub a) (sub b))))
    (hl : c.leavesCtx + a.leaves + b.leaves ≤ cap k u) (ha : a.leaves * price k u < r) :
    (k : ℝ) - e ≤ c.leavesCtx * price k u + b.leaves * price k u := by
  obtain ⟨w, hw, he⟩ := child_cut c g a b
  rw [bind_gate, bind_ctx, ← he, ← bind_ctx] at h
  by_contra! hsmall
  obtain ⟨i, hi⟩ := s.good.missing (by omega) (can_ctx w) (by rw [hw, Nat.cast_add, add_mul]; exact hsmall)
  have hn : Near R p (univ.erase i) (sub a) := h.pass (mem_univ i)
    (fun j hj => ⟨mem_univ _, (mem_erase.mp hj).1⟩) s.sc.first hi force (fun _ => rfl)
  have hh := s.one _ (by simp) _ hn
  exact (not_lt.mpr (ha.le.trans (size_price_ge hk hu hr))) (mul_lt_mul_of_pos_right hh (price_pos k u))

private theorem Shield.central (s : Shield R δ p q e r t) (hu : 2 ≤ u) (hk : 1 ≤ k)
    (ht : 0 ≤ t) (c : Hole k u) (g : Bool) (a b : Tree k u)
    (h : Near R δ univ (bind force (ctx c) (bind (test g) (sub a) (sub b))))
    (hl : c.leavesCtx + a.leaves + b.leaves ≤ cap k u)
    (hc : c.leavesCtx * price k u < (k : ℝ) - 1 - e) (hb : b.leaves * price k u < t) :
    (k : ℝ) - e ≤ a.leaves * price k u := by
  by_contra! ha
  obtain ⟨j,hj⟩ := s.good.missing (by omega) (can_sub a) ha
  obtain ⟨i,l,hil,hi,hl'⟩ := s.good.missingTwo (by omega) (can_ctx c) hc
  have hchoice : ∃ z, j ≠ z ∧ ¬Pins (u^2) R (ctx c) z := by
    by_cases hji : j = i
    · subst i; exact ⟨l,hil,hl'⟩
    · exact ⟨i,hji,hi⟩
  obtain ⟨z,hz,hz'⟩ := hchoice
  have hn : Near R p (univ.erase z) (bind (test g) (sub a) (sub b)) := h.pass (mem_univ z)
    (fun _ hm => ⟨mem_univ _, (mem_erase.mp hm).1⟩) s.sc.first hz' force (fun _ => rfl)
  have hm : Near R q ((univ.erase z).erase j) (sub b) := hn.pass (show j ∈ univ.erase z by simp [hz])
    (fun _ hh => ⟨(mem_erase.mp hh).2, (mem_erase.mp hh).1⟩) s.sc.second hj (test g) (fun _ => rfl)
  have hh := s.two _ (by rw [card_erase_of_mem (by simp [hz]), card_erase_of_mem (mem_univ z),
    card_univ, Fintype.card_fin]; omega) _ hm
  exact (not_lt.mpr (hb.le.trans (size_price_ge hk hu ht))) (mul_lt_mul_of_pos_right hh (price_pos k u))

/-- Split at the lower bound on a once-restricted formula. A child cannot
compute even that restriction. Once the two complementary cuts are charged,
neither child can compute a twice-restricted formula. -/
theorem Shield.jump (s : Shield R δ p q e (2 * k - 3 - ε/2) (2 * k - 5 - ε/2))
    (hu : 2 ≤ u) (hk : 5 ≤ k) (he : 0 < ε) (he' : ε < 1) (hel : e = ε / 8)
    (hv : price k u < 1) (a : Tree k u) (hl : a.leaves ≤ cap k u)
    (h : Near R δ univ (sub a)) : 2 * (k : ℝ) - 3 * ε / 4 ≤ a.leaves * price k u := by
  by_contra! hsmall
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have lo := s.good.structure_bound s.sc (price_pos k u) (by linarith) a hl h.all
  obtain ⟨c,g,a,b,rfl,hmin,ha,hb⟩ := split_tree a (2 * k - 3 - ε/2) _ (price_pos k u)
    (by linarith) (by linarith)
  rw [Context.leaves_plug, Formula.leaves_gate, ← Nat.add_assoc] at hl hsmall
  push_cast at hsmall
  simp only [add_mul] at hsmall hmin
  rw [← bind_ctx, ← bind_gate] at h
  have hswap := h
  rw [bind_gate, gate_swap, ← bind_gate] at hswap
  have ha' := s.side hu (by omega) (by linarith) c g a b h hl ha
  have hb' := s.side hu (by omega) (by linarith) c g b a hswap (by omega) hb
  have ha'' := s.central hu (by omega) (by linarith) c g a b h hl (by linarith) (by linarith)
  linarith

end
end FormulaComposition.Count

#print axioms FormulaComposition.Count.Shield.jump
