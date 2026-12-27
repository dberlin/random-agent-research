import DimCoset

/-!
# The greedy basis of the span of the Walsh support (framework for Theorems 10–12)

Scanning a finite set `T` by decreasing weight `c` and retaining an element when it increases
the span produces a linearly independent `B ⊆ T` such that for every threshold `t` the retained
elements of weight `> t` span everything in `T` of weight `> t` (`greedy_exists`).

`greedy_dual` packages this for `T = wsupp f`, `c = |coeff f ·|`, together with dual vectors:
`B` is a basis of `span (wsupp f)`, `dot a (b a') = δ` on `B`, and for every `t ≥ 0` the dual
vector `b a'` of a retained label of magnitude `≤ t` is orthogonal to every frequency of
magnitude `> t`, i.e. lies in `W(t)^⊥`.  Hence the retained labels of magnitude `≤ t` are
independent modulo `W(t)`, and `#{a ∈ B : |f̂(a)| > t} = dim W(t)`.

`enumerate` turns a finite set with dual vectors into a `Dual` family indexed by `Fin _`.
-/

namespace AffineCoverRank.Dim
open Finset TwoShift Flats
noncomputable section
variable {n : ℕ}

/-- Greedy selection by decreasing weight. -/
theorem greedy_exists (c : Cube n → ℝ) (T : Finset (Cube n)) :
    ∃ B : Finset (Cube n), B ⊆ T ∧ LinearIndepOn (ZMod 2) id (B : Set (Cube n)) ∧
      ∀ t : ℝ, Submodule.span (ZMod 2) {u | u ∈ T ∧ t < c u} ≤
        Submodule.span (ZMod 2) {u | u ∈ B ∧ t < c u} := by
  induction T using Finset.induction_on_min_value c with
  | empty => exact ⟨∅, Subset.refl _, by simp, fun t => by simp⟩
  | insert a s has hmin ih =>
    obtain ⟨B, hBs, hind, hspan⟩ := ih
    by_cases ha : a ∈ Submodule.span (ZMod 2) (B : Set (Cube n))
    · refine ⟨B, hBs.trans (subset_insert _ _), hind, fun t => ?_⟩
      rw [Submodule.span_le]
      rintro u ⟨hu, ht⟩
      rcases mem_insert.mp hu with rfl | hu
      · refine Submodule.span_mono ?_ ha
        intro x hx
        exact ⟨hx, ht.trans_le (hmin x (hBs hx))⟩
      · exact hspan t (Submodule.subset_span ⟨hu, ht⟩)
    · refine ⟨insert a B, insert_subset_insert _ hBs, ?_, fun t => ?_⟩
      · rw [coe_insert]
        exact hind.insert (by simpa using ha)
      · rw [Submodule.span_le]
        rintro u ⟨hu, ht⟩
        rcases mem_insert.mp hu with rfl | hu
        · exact Submodule.subset_span ⟨mem_insert_self _ _, ht⟩
        · refine Submodule.span_mono ?_ (hspan t (Submodule.subset_span ⟨hu, ht⟩))
          rintro x ⟨hx, hxt⟩
          exact ⟨mem_insert_of_mem hx, hxt⟩

lemma zero_dot (v : Cube n) : dot 0 v = 0 := by simp [dot]

/-- A linearly independent finite set has dual vectors for the binary inner product. -/
theorem exists_dual {B : Finset (Cube n)} (hB : LinearIndepOn (ZMod 2) id (B : Set (Cube n))) :
    ∃ b : Cube n → Cube n, ∀ a ∈ B, ∀ a' ∈ B, dot a (b a') = if a = a' then 1 else 0 := by
  have ex (a' : Cube n) : ∃ v : Cube n, a' ∈ B → ∀ a ∈ B, dot a v = if a = a' then 1 else 0 := by
    by_cases ha' : a' ∈ B
    · let U : Space n := Submodule.span (ZMod 2) ((B : Set (Cube n)) \ {a'})
      have hnot : a' ∉ U := by
        have := hB.notMem_span (i := a') (by exact_mod_cast ha')
        simpa using this
      rw [← perp_perp U, mem_perp] at hnot
      push Not at hnot
      obtain ⟨v, hv, hne⟩ := hnot
      refine ⟨v, fun _ a ha => ?_⟩
      by_cases e : a = a'
      · subst e
        rw [ite_eq_left rfl]
        exact (zmod2_cases _).resolve_left hne
      · rw [ite_eq_right e, dot_comm]
        exact mem_perp.mp hv a (Submodule.subset_span ⟨by exact_mod_cast ha, e⟩)
    · exact ⟨0, fun h => (ha' h).elim⟩
  choose b hb using ex
  exact ⟨b, fun a ha a' ha' => hb a' ha' a ha⟩

/-- **Greedy basis with dual vectors.** -/
theorem greedy_dual (f : Cube n → ℝ) :
    ∃ (B : Finset (Cube n)) (b : Cube n → Cube n),
      B ⊆ wsupp f ∧
      B.card = Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (wsupp f : Set (Cube n))) ∧
      (∀ a ∈ B, ∀ a' ∈ B, dot a (b a') = if a = a' then 1 else 0) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ a' ∈ B, |coeff f a'| ≤ t →
        ∀ u, t < |coeff f u| → dot u (b a') = 0) ∧
      (∀ t : ℝ, 0 ≤ t → (B.filter fun a => t < |coeff f a|).card =
        Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {u | t < |coeff f u|})) := by
  obtain ⟨B, hBT, hind, hspan⟩ := greedy_exists (fun u => |coeff f u|) (wsupp f)
  obtain ⟨b, hb⟩ := exists_dual hind
  have supp (t : ℝ) (ht : 0 ≤ t) (u : Cube n) (hu : t < |coeff f u|) : u ∈ wsupp f := by
    refine mem_filter.mpr ⟨mem_univ _, fun e => ?_⟩
    rw [coeff, e, zero_div, abs_zero] at hu
    exact (ht.trans_lt hu).false
  have heavy (t : ℝ) (ht : 0 ≤ t) : Submodule.span (ZMod 2) {u | t < |coeff f u|} =
      Submodule.span (ZMod 2) ((B.filter fun a => t < |coeff f a|) : Set (Cube n)) := by
    apply le_antisymm
    · refine le_trans (Submodule.span_mono (show {u | t < |coeff f u|} ⊆
        {u | u ∈ wsupp f ∧ t < |coeff f u|} from fun u hu => ⟨supp t ht u hu, hu⟩)) ?_
      refine (hspan t).trans (Submodule.span_mono ?_)
      rintro u ⟨hu, hut⟩
      exact mem_coe.mpr (mem_filter.mpr ⟨hu, hut⟩)
    · exact Submodule.span_mono fun u hu => (mem_filter.mp (mem_coe.mp hu)).2
  refine ⟨B, b, hBT, ?_, hb, ?_, ?_⟩
  · have e : Submodule.span (ZMod 2) (wsupp f : Set (Cube n)) =
        Submodule.span (ZMod 2) (B : Set (Cube n)) := by
      apply le_antisymm
      · refine le_trans (Submodule.span_mono fun u hu => ?_) ((hspan (-1)).trans
          (Submodule.span_mono fun u hu => mem_coe.mpr hu.1))
        exact ⟨mem_coe.mp hu, by linarith [abs_nonneg (coeff f u)]⟩
      · exact Submodule.span_mono (by exact_mod_cast hBT)
    rw [e, finrank_span_finset_eq_card hind]
  · intro t ht a' ha' hle u hu
    have hmem : u ∈ Submodule.span (ZMod 2)
        ((B.filter fun a => t < |coeff f a|) : Set (Cube n)) := by
      rw [← heavy t ht]
      exact Submodule.subset_span hu
    clear hu
    induction hmem using Submodule.span_induction with
    | mem x hx =>
      have hx' := mem_filter.mp (mem_coe.mp hx)
      rw [hb x hx'.1 a' ha', ite_eq_right]
      rintro rfl
      exact (hle.trans_lt hx'.2).false
    | zero => exact zero_dot _
    | add x y _ _ hx hy => rw [dot_add_left, hx, hy, add_zero]
    | smul r x _ hx => rw [dot_smul, hx, mul_zero]
  · intro t ht
    rw [heavy t ht, finrank_span_finset_eq_card]
    exact hind.mono (by
      intro x hx
      exact mem_coe.mpr (mem_filter.mp (mem_coe.mp hx)).1)

/-- Enumerate a finite set with dual vectors as a `Dual` family. -/
theorem enumerate (T : Finset (Cube n)) (b : Cube n → Cube n)
    (h : ∀ a ∈ T, ∀ a' ∈ T, dot a (b a') = if a = a' then 1 else 0) :
    ∃ a' : Fin T.card → Cube n, Dual a' (fun i => b (a' i)) ∧ (∀ i, a' i ∈ T) ∧
      ∀ g : Cube n → ℝ, ∑ i, g (a' i) = ∑ u ∈ T, g u := by
  let e := T.equivFin
  refine ⟨fun i => (e.symm i).val, fun i j => ?_, fun i => (e.symm i).property, fun g => ?_⟩
  · rw [h _ (e.symm i).property _ (e.symm j).property]
    by_cases hij : i = j
    · subst hij; simp
    · rw [ite_eq_right hij, ite_eq_right]
      exact fun he => hij (e.symm.injective (Subtype.ext he))
  · rw [Equiv.sum_comp e.symm (fun u : T => g u.val), Finset.sum_coe_sort T g]

end
end AffineCoverRank.Dim
