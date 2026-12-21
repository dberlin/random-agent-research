import Mathlib
import Basic
import Numeric
import Split
import Induction

/-!
# Bands and the bound for bipartite graphs

For an offset `o < 8`, vertex `y` lies in band `⌊(K y + o) / 8⌋`. An edge survives if its two
endpoints lie in the same band. Inside one band `K` varies by at most `7`, so `levelB` bounds the
potential of the surviving edges of every band, and summing over the bands gives
`∑_{surviving} pf ∘ xe ≤ pot (21/2) v` (`sum_survive_le`).

An edge with `xe = 0` survives for all eight offsets and one with `xe = ±1` for at least seven, so
summing over the offsets each edge contributes at least `4 + 2 xe` (`edge_contrib`). Since
`∑ₑ xe e ≥ 0` when `t v ≤ 4 |E|`, this gives `4 |E| ≤ 8 pot (21/2) v` (`four_card_le`) and then
`t ≤ 2 log₂ v + 84` (`bipartite_bound`).
-/

namespace InducedMatchingCovers

open Finset Real

set_option linter.unusedSectionVars false

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
variable {E : Finset (α × β)} {t : ℕ} {M : Fin t → Finset (α × β)}

/-- Band of a vertex for the offset `o`. -/
noncomputable def band (M : Fin t → Finset (α × β)) (o : ℕ) (y : α ⊕ β) : ℕ := (K M y + o) / 8

/-- Edges whose endpoints lie in the same band for the offset `o`. -/
noncomputable def survivors (E : Finset (α × β)) (M : Fin t → Finset (α × β)) (o : ℕ) :
    Finset (α × β) :=
  E.filter (fun e => band M o (.inl e.1) = band M o (.inr e.2))

theorem sum_survive_le (hP : IsInducedPartition E M) (o : ℕ) :
    (survivors E M o).sum (fun e => pf (xe M e)) ≤ pot (21 / 2) (Fintype.card (α ⊕ β)) := by
  set J := (univ : Finset (α ⊕ β)).image (band M o)
  rw [← Finset.sum_fiberwise_of_maps_to (s := survivors E M o) (t := J)
    (g := fun e => band M o (.inl e.1)) (fun e _ => Finset.mem_image_of_mem _ (Finset.mem_univ _))]
  calc ∑ j ∈ J, ∑ e ∈ (survivors E M o).filter (fun e => band M o (.inl e.1) = j), pf (xe M e)
      ≤ ∑ j ∈ J, pot (21 / 2) ((univ : Finset (α ⊕ β)).filter (fun y => band M o y = j)).card := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        refine levelB hP _ _ ⟨?_, ?_⟩ ?_
        · exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
        · intro y hy z hz
          have hy' := (Finset.mem_filter.mp hy).2
          have hz' := (Finset.mem_filter.mp hz).2
          unfold band at hy' hz'
          omega
        · intro e he
          rw [Finset.mem_filter] at he
          have hs := (Finset.mem_filter.mp he.1).2
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          rw [← hs]; exact he.2
    _ ≤ pot (21 / 2) (∑ j ∈ J, ((univ : Finset (α ⊕ β)).filter (fun y => band M o y = j)).card) :=
        sum_pot_le _ _ _
    _ = pot (21 / 2) (Fintype.card (α ⊕ β)) := by
        rw [← Finset.card_eq_sum_card_fiberwise (fun y _ => Finset.mem_image_of_mem _ (Finset.mem_univ _)),
          Finset.card_univ]

lemma survive_count (k₁ k₂ : ℕ) (h : k₁ = k₂ + 1 ∨ k₂ = k₁ + 1) :
    7 ≤ ((Finset.range 8).filter (fun o => (k₁ + o) / 8 = (k₂ + o) / 8)).card := by
  rcases h with h | h
  · refine le_trans (card_offsets_ge k₂) (Finset.card_le_card ?_)
    intro o ho
    rw [Finset.mem_filter] at ho ⊢
    exact ⟨ho.1, by rw [h]; omega⟩
  · refine le_trans (card_offsets_ge k₁) (Finset.card_le_card ?_)
    intro o ho
    rw [Finset.mem_filter] at ho ⊢
    exact ⟨ho.1, by rw [h]; omega⟩

/-- Summed over the offsets, an edge contributes at least `4 + 2 xe`. -/
theorem edge_contrib (hP : IsInducedPartition E M) {e : α × β} (he : e ∈ E) :
    4 + 2 * (xe M e : ℝ) ≤
      pf (xe M e) * ((Finset.range 8).filter
        (fun o => band M o (.inl e.1) = band M o (.inr e.2))).card := by
  have hle := xe_le_one hP he
  unfold band
  by_cases h0 : xe M e = 0
  · have hk := K_eq_of_xe h0
    have : (Finset.range 8).filter (fun o => (K M (.inl e.1) + o) / 8 = (K M (.inr e.2) + o) / 8)
        = Finset.range 8 := Finset.filter_true_of_mem (fun o _ => by rw [hk])
    rw [this, h0]; norm_num [pf]
  by_cases h1 : xe M e = 1
  · have hk : K M (.inl e.1) = K M (.inr e.2) + 1 := by unfold xe at h1; omega
    have := survive_count _ _ (Or.inl hk)
    have hc : (7 : ℝ) ≤ ((Finset.range 8).filter
        (fun o => (K M (.inl e.1) + o) / 8 = (K M (.inr e.2) + o) / 8)).card := by exact_mod_cast this
    rw [h1]; norm_num [pf]; linarith
  by_cases h2 : xe M e = -1
  · have hk : K M (.inr e.2) = K M (.inl e.1) + 1 := by unfold xe at h2; omega
    have := survive_count _ _ (Or.inr hk)
    have hc : (7 : ℝ) ≤ ((Finset.range 8).filter
        (fun o => (K M (.inl e.1) + o) / 8 = (K M (.inr e.2) + o) / 8)).card := by exact_mod_cast this
    rw [h2]; norm_num [pf]; linarith
  · have hneg : xe M e ≤ -2 := by omega
    have : (xe M e : ℝ) ≤ -2 := by exact_mod_cast hneg
    have hpf : pf (xe M e) = 0 := by simp [pf, h0, h1, h2]
    rw [hpf, zero_mul]
    linarith

theorem four_card_le (hP : IsInducedPartition E M)
    (hsize : t * (Fintype.card α + Fintype.card β) ≤ 4 * E.card) :
    4 * (E.card : ℝ) ≤ 8 * pot (21 / 2) (Fintype.card (α ⊕ β)) := by
  have hx := sum_xe_nonneg hP hsize
  have hsum : ∑ o ∈ Finset.range 8, (survivors E M o).sum (fun e => pf (xe M e))
      ≤ 8 * pot (21 / 2) (Fintype.card (α ⊕ β)) := by
    have := Finset.sum_le_sum (fun o (_ : o ∈ Finset.range 8) => sum_survive_le hP o)
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  have hswap : ∑ o ∈ Finset.range 8, (survivors E M o).sum (fun e => pf (xe M e))
      = ∑ e ∈ E, pf (xe M e) * ((Finset.range 8).filter
          (fun o => band M o (.inl e.1) = band M o (.inr e.2))).card := by
    unfold survivors
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hlow : ∑ e ∈ E, (4 + 2 * (xe M e : ℝ)) ≤ ∑ e ∈ E, pf (xe M e) * ((Finset.range 8).filter
          (fun o => band M o (.inl e.1) = band M o (.inr e.2))).card :=
    Finset.sum_le_sum (fun e he => edge_contrib hP he)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hlow
  simp only [Finset.sum_const, nsmul_eq_mul] at hlow
  linarith

/-- The bound for bipartite graphs. -/
theorem bipartite_bound (hP : IsInducedPartition E M) (hpos : 0 < E.card)
    (hsize : t * (Fintype.card α + Fintype.card β) ≤ 4 * E.card) :
    (t : ℝ) ≤ 2 * logb 2 (Fintype.card α + Fintype.card β) + 84 := by
  have h4 := four_card_le hP hsize
  rw [Fintype.card_sum] at h4
  set v : ℕ := Fintype.card α + Fintype.card β with hv
  have hvpos : 0 < v := by
    obtain ⟨e, -⟩ := Finset.card_pos.mp hpos
    have : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨e.1⟩
    omega
  have hvr : (0 : ℝ) < v := by exact_mod_cast hvpos
  have hs : (t : ℝ) * v ≤ 4 * E.card := by exact_mod_cast hsize
  have hlog : 0 < log 2 := log_pos (by norm_num)
  unfold pot at h4
  have key : (t : ℝ) * v ≤ v * (2 * (log v / log 2) + 84) := by
    have : 8 * ((v : ℝ) * log v / (4 * log 2) + 21 / 2 * v) = v * (2 * (log v / log 2) + 84) := by
      field_simp; ring
    linarith
  have ht : (t : ℝ) ≤ 2 * (log v / log 2) + 84 := by
    have := le_of_mul_le_mul_left (by linarith [key] : (v : ℝ) * t ≤ v * (2 * (log v / log 2) + 84)) hvr
    exact this
  have hcast : ((v : ℕ) : ℝ) = (Fintype.card α : ℝ) + Fintype.card β := by simp [hv]
  rw [logb, ← hcast]
  exact ht

end InducedMatchingCovers
