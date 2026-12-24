module

public import Support
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Prod

@[expose] public section

namespace SliceCore

variable {I V F : Type} [Field F] {k : ℕ}

variable {G : Support I V}

section Elimination

variable [Fintype V]

/-- A test vector anchored at `v`, corrected only at pivots of at least its weight. -/
private structure Probe (D : Decomp (G.table F) k) (w : V → ℤ)
    (S : Finset (Fin k)) (C : Finset V) (v : V) (h : V → F) : Prop where
  diag : h v = 1
  clear : ∀ u ∉ C, u ≠ v → h u = 0
  low : ∀ u, w u < w v → h u = 0
  kill : ∀ j ∈ S, G.part v = D.slot j → (∑ u, h u * D.factor j u) = 0

/-- Process one slice at a time. Its largest-weight nonzero pairing gives a
single pivot that clears the pairing for all other anchors in that part. -/
private theorem probes (D : Decomp (G.table F) k) (w : V → ℤ) (S : Finset (Fin k)) :
    ∃ C : Finset V, C.card ≤ S.card ∧ ∀ v ∉ C, ∃ h, Probe D w S C v h := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨∅, le_rfl, fun v _ => ⟨fun u => if u = v then 1 else 0,
      ite_eq_left rfl, fun _ _ ne => ite_eq_right ne, ?_, by simp⟩⟩
    exact fun _ lt => ite_eq_right (ne_of_apply_ne w lt.ne)
  | @insert j S hj ih =>
    obtain ⟨C, hc, H⟩ := ih
    rw [Finset.card_insert_of_notMem hj]
    let a (h : V → F) := ∑ u, h u * D.factor j u
    let B := Finset.univ.filter fun v => v ∉ C ∧ G.part v = D.slot j ∧
      ∃ h, Probe D w S C v h ∧ a h ≠ 0
    by_cases hb : B.Nonempty
    · obtain ⟨p, hp, hmax⟩ := B.exists_max_image w hb
      obtain ⟨_, hpj, g, hg, hn⟩ := (Finset.mem_filter.mp hp).2
      refine ⟨insert p C, (Finset.card_insert_le p C).trans (Nat.succ_le_succ hc), ?_⟩
      intro v hv
      obtain ⟨hvp, hvc⟩ := not_or.mp (mt Finset.mem_insert.mpr hv)
      obtain ⟨h, hh⟩ := H v hvc
      by_cases bad : G.part v = D.slot j ∧ a h ≠ 0
      · have hle := hmax v (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hvc, bad.1, h, hh, bad.2⟩)
        let c := a h / a g
        refine ⟨fun u => h u - c * g u, ?_, ?_, ?_, ?_⟩
        · simp only [hh.diag, hg.clear v hvc hvp, mul_zero, sub_zero]
        · intro u hu huv
          obtain ⟨hup, huc⟩ := not_or.mp (mt Finset.mem_insert.mpr hu)
          rw [hh.clear u huc huv, hg.clear u huc hup, mul_zero, sub_zero]
        · intro u hu
          rw [hh.low u hu, hg.low u (lt_of_lt_of_le hu hle), mul_zero, sub_zero]
        · intro l hl hvl
          simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
          rcases Finset.mem_insert.mp hl with rfl | hl
          · exact sub_eq_zero.mpr (div_mul_cancel₀ _ hn).symm
          · have hpl := hpj.trans (bad.1.symm.trans hvl)
            rw [hh.kill l hl hvl, hg.kill l hl hpl, mul_zero, sub_zero]
      · refine ⟨h, hh.diag, ?_, hh.low, ?_⟩
        · exact fun u hu => hh.clear u fun huc => hu (Finset.mem_insert_of_mem huc)
        · intro l hl hvl
          rcases Finset.mem_insert.mp hl with rfl | hl
          · exact by_contra fun hn => bad ⟨hvl, hn⟩
          · exact hh.kill l hl hvl
    · refine ⟨C, hc.trans (Nat.le_succ _), fun v hv => ?_⟩
      obtain ⟨h, hh⟩ := H v hv
      refine ⟨h, hh.diag, hh.clear, hh.low, ?_⟩
      intro l hl hvl
      rcases Finset.mem_insert.mp hl with rfl | hl
      · exact by_contra fun hn => hb ⟨v, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hv, hvl, h, hh, hn⟩⟩
      · exact hh.kill l hl hvl

end Elimination

/-- Summing first in the labelled slot kills a slice: its partner and the
other test vectors are constant along that fibre. -/
private theorem slice_sum_zero [Fintype I] [DecidableEq I] [Fintype V]
    (D : Decomp (G.table F) k) (j : Fin k) (h : I → V → F) (v₀ : V)
    (hz : (∑ v, h (D.slot j) v * D.factor j v) = 0) :
    (∑ x : I → V, (∏ i, h i (x i)) * (D.factor j (x (D.slot j)) * D.rest j x)) = 0 := by
  classical
  let i := D.slot j
  rw [← (Equiv.funSplitAt i V).symm.sum_comp, Fintype.sum_prod_type_right]
  apply Finset.sum_eq_zero
  intro y _
  let t (v : V) := (Equiv.funSplitAt i V).symm (v, y)
  let P (v : V) := ∏ l ∈ Finset.univ.erase i, h l (t v l)
  have same (v : V) (l : I) (hl : l ≠ i) : t v l = t v₀ l := by
    simp only [t, Equiv.funSplitAt_symm_apply, dite_eq_right hl]
  have prod (v : V) : P v = P v₀ := by
    apply Finset.prod_congr rfl
    intro l hl
    rw [same v l (Finset.mem_erase.mp hl).1]
  calc
    _ = (∑ v, h i v * D.factor j v) * (P v₀ * D.rest j (t v₀)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro v _
      have ti : t v i = v := by simp [t]
      change (∏ l, h l (t v l)) * (D.factor j (t v i) * D.rest j (t v)) = _
      rw [← Finset.mul_prod_erase _ (fun l => h l (t v l)) (Finset.mem_univ i),
        ti, D.away j _ _ (same v), mul_mul_mul_comm, ← prod v]
    _ = 0 := by rw [hz, zero_mul]

/-- On an antichain support every slice decomposition pays for a vertex cover. -/
theorem Support.Ordered.exists_cover [Finite I] [Finite V] (hG : G.Ordered)
    (D : Decomp (G.table F) k) : ∃ C : Finset V, C.card ≤ k ∧ G.Covers C := by
  classical
  let _ := Fintype.ofFinite I
  let _ := Fintype.ofFinite V
  obtain ⟨w, hw⟩ := hG
  obtain ⟨C, hc, H⟩ := probes D w Finset.univ
  refine ⟨C, by simpa using hc, ?_⟩
  intro x hx
  by_contra hmiss
  have outside (i : I) : x i ∉ C := fun hi => hmiss ⟨i, hi⟩
  choose h hh using fun i => H (x i) (outside i)
  let P (y : I → V) := ∏ i, h i (y i)
  have isolated : (∑ y, P y * G.table F y) = 1 := by
    rw [Finset.sum_eq_single x]
    · have px : P x = 1 := Finset.prod_eq_one fun i _ => (hh i).diag
      simp [px, Support.table, hx]
    · intro y _ hyx
      by_cases hy : y ∈ G.edges
      · obtain ⟨i, hi⟩ := hw y hy x hx hyx
        have py : P y = 0 := Finset.prod_eq_zero (Finset.mem_univ i) ((hh i).low _ hi)
        rw [py, zero_mul]
      · simp [Support.table, hy]
    · simp
  have vanishes : (∑ y, P y * G.table F y) = 0 := by
    simp only [D.eq_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ => slice_sum_zero D j h (x (D.slot j))
      ((hh (D.slot j)).kill j (Finset.mem_univ _) (G.placed x hx _))
  exact one_ne_zero (isolated.symm.trans vanishes)

#print axioms Support.Ordered.exists_cover

end SliceCore
