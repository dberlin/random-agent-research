module

public import FormulaComposition.EntropyLines
public import FormulaComposition.EntropySketch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace FormulaComposition.Entropy
open Finset Real FormulaComposition.Count
open scoped Classical
noncomputable section

variable {Ω α ι : Type} [Fintype ι] [Nonempty ι]

structure Cert (M : Mask ι) (X : Row ι) (U : Part ι) (n : ℕ) : Prop where
  accurate : Accurate X U
  painted : ∃ V ∈ paints M n, ∃ E : Row ι, prob (fun i => E i = true) ≤ 1 / n ∧
    ∀ i, U i = if E i then none else V i

def censor (M : Mask ι) (P : ι → Prop) : Mask ι := fun i j => if P j then M i j else none

omit [Nonempty ι] in
theorem paints_subset (M : Mask ι) (P : ι → Prop) (n : ℕ) :
    paints (censor M P) n ⊆ paints M n := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih =>
    simp only [paints]
    intro a ha
    rcases mem_union.mp ha with ha | ha
    · exact mem_union.mpr (.inl (ih ha))
    obtain ⟨⟨⟨j,b⟩,v⟩,hv,rfl⟩ := mem_image.mp ha
    have hh := ih (mem_product.mp hv).2
    by_cases h : P j
    · exact mem_union.mpr (.inr (mem_image.mpr ⟨((j,b),v),mem_product.mpr ⟨mem_univ _,hh⟩,
        by simp [censor,h]⟩))
    exact mem_union.mpr (.inl (by simpa [censor,h] using hh))

theorem cert_exists (M : Mask ι) (X Y : Row ι) (P : ι → Prop)
    (n : ℕ) (hn : 1 ≤ n) : ∃ U, Cert M X U n ∧
    Outside (censor M P) U ≤ 2 / n + n * avg (wrong (censor M P) X Y) := by
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨V,hv,he,hop⟩ := greedy (censor M P) X Y n hp n le_rfl
  let E (i : ι) := decide (V i ≠ none ∧ V i ≠ some (X i))
  let U (i : ι) := if E i then none else V i
  have he' : prob (fun i => E i = true) ≤ 1 / n := by simpa [E] using he
  refine ⟨U,⟨?_,V,paints_subset M P n hv,E,he',fun _ => rfl⟩,?_⟩
  · intro i v hi
    change (if E i then none else V i) = some v at hi
    split at hi
    · contradiction
    next h =>
      by_contra hne
      exact h (decide_eq_true (by simp [hi,Ne.symm hne]))
  · have hu : Outside (censor M P) U ≤ Outside (censor M P) V + avg (fun i _ => E i = true) := by
      apply avg_split
      intro i j h
      by_cases hi : E i = true
      · exact .inr hi
      exact .inl ⟨by simpa [U,hi] using h.1,h.2⟩
    have hb : avg (fun i _ => E i = true) ≤ 1 / n := by
      unfold avg; rw [expUnif_const]; exact he'
    unfold Outside at *
    rw [show (2:ℝ)/n = 1/n + 1/n by ring]
    linarith

theorem cert_price (s : Finset Ω) (M : Ω → Mask ι) (X : Ω → Row ι) (U : Ω → Part ι)
    {n : ℕ} (hn : 10^50 ≤ n) (hn' : n ≤ 10^300) (h : Large ι)
    (hc : ∀ x ∈ s, Cert (M x) (X x) (U x) n) : cost s M U ≤ volume s ι / 10^37 := by
  have ht (x : Ω) : ∃ V : Part ι, ∃ E : Row ι, x ∈ s → V ∈ paints (M x) n ∧
      prob (fun i => E i = true) ≤ 1 / n ∧ ∀ i, U x i = if E i then none else V i := by
    by_cases hx : x ∈ s
    · obtain ⟨V,hv,E,he,hu⟩ := (hc x hx).painted
      exact ⟨V,E,fun _ => ⟨hv,he,hu⟩⟩
    exact ⟨fun _ => none,fun _ => false,fun h' => (hx h').elim⟩
  choose V E hv using ht
  have hi := H_options s M V (fun m => paints m n) (fun x hx => (hv x hx).1)
    (r := (Fintype.card ι : ℝ) / 10^40) (by
      intro m
      have h0 : (paints m n).Nonempty := ⟨fun _ => none,paints_mono m (Nat.zero_le n) (by simp [paints])⟩
      have hh := log_le_log (Nat.cast_pos.mpr (card_pos.mpr h0))
        (Nat.cast_le.mpr (paints_card m n) : ((paints m n).card : ℝ) ≤ _)
      push_cast at hh; rw [log_pow] at hh
      exact hh.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast hn' : (n : ℝ) ≤ 10^300)
        (log_nonneg (le_add_of_nonneg_right (by positivity)))).trans h))
  have hh : Knows s (join (join M V) E) U := by
    intro x hx y hy he
    obtain ⟨⟨_,hv'⟩,he'⟩ : (M x = M y ∧ V x = V y) ∧ E x = E y := by simpa [join] using he
    funext i
    rw [(hv x hx).2.2 i,(hv y hy).2.2 i,hv',he']
  have hn0 : (10:ℝ)^50 ≤ n := by exact_mod_cast hn
  have hb := H_sparse s E (ε := 1/10^50) (fun x hx => (hv x hx).2.1.trans
    (one_div_le_one_div_of_le (by positivity) hn0))
  have hk := cost_chain s M (join M V) U
  have hj := cost_add s M M V
  rw [cost_self] at hj
  have hl := (cost_out hh).trans (cost_lt _ _ _)
  unfold volume cost at *
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) s.card) (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))]

end
end FormulaComposition.Entropy

#print axioms FormulaComposition.Entropy.cert_price
