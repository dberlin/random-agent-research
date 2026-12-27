module

public import Thm7_Reach

/-! # Simultaneous selection of bits with small combined neighborhoods -/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup.Thm7

open Finset
open scoped BigOperators Classical

noncomputable section

variable {b B d : ℕ}

/-- Include all expensive direct destinations and all expensive second-hop destinations. -/
def adj (C : Circuit b B d) (T : ℕ) (π₀ : PA b B) (i : Fin B) (j : Fin b) :
    Finset ↥(heavy C T) :=
  univ.filter fun g => ∃ e : PinIx C, survives (wireKills C) π₀ e ∧ touches (wireKills C) e i j ∧
    e.src ≠ none ∧ g.1 ∈ vicinity C e

theorem card_adj_le (C : Circuit b B d) {n : ℕ} (hs : Short C n) (T d₀ : ℕ) (hd₀ : 0 < d₀) (π₀ : PA b B)
    (i : Fin B) (j : Fin b) (hl : load (wireKills C) (price7 C d₀) π₀ i j < 1) :
    (adj C T π₀ i j).card ≤ d₀ * (n + 1) := by
  set W := univ.filter fun e : PinIx C =>
    survives (wireKills C) π₀ e ∧ touches (wireKills C) e i j ∧ e.src ≠ none with hW
  have hd : (0 : ℝ) < d₀ := by exact_mod_cast hd₀
  have hWl : (W.card : ℝ) / d₀ ≤ load (wireKills C) (price7 C d₀) π₀ i j := by
    unfold load
    calc (W.card : ℝ) / d₀ = ∑ _e ∈ W, (1 / (d₀ : ℝ)) := by
          rw [sum_const, nsmul_eq_mul, mul_one_div]
      _ = ∑ e ∈ W, price7 C d₀ e := Finset.sum_congr rfl fun e he => by
          simp [price7, (Finset.mem_filter.1 he).2.2.2]
      _ ≤ _ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun e _ _ => price7_nonneg C d₀ e
          intro e he
          have := (Finset.mem_filter.1 he).2
          exact Finset.mem_filter.2 ⟨mem_univ _, this.1, this.2.1⟩
  have hWc : W.card < d₀ := by
    have h1 : (W.card : ℝ) / d₀ < 1 := hWl.trans_lt hl
    rw [div_lt_one hd] at h1
    exact_mod_cast h1
  have hsub : (adj C T π₀ i j).map (Function.Embedding.subtype _) ⊆ W.biUnion (vicinity C) := by
    intro g hg
    obtain ⟨g', hg', rfl⟩ := mem_map.mp hg
    obtain ⟨e, he, ht, hsrc, hmem⟩ := (mem_filter.mp hg').2
    exact mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, he, ht, hsrc⟩, hmem⟩
  have h := (card_le_card hsub).trans card_biUnion_le
  rw [card_map] at h
  refine h.trans ((sum_le_sum (s := W) (fun e _ => card_vicinity C hs e)).trans ?_)
  rw [sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ hWc.le

theorem card_elig_short {r : ℕ} (C : Circuit b B d) (d₀ u v : ℕ) (ω : Sel r B) (φ X : Addr b B)
    {i : Fin B} (hi : i ∈ keptRows (wireKills C) (price7 C d₀) u v ω φ X) :
    u ≤ (elig C d₀ φ (pinPA φ X) i).card := by
  refine (le_card_free_of_kept (wireKills C) (price7 C d₀) hi).trans (Finset.card_le_card ?_)
  intro j hj
  have h := (mem_freeOf5 (wireKills C) (price7 C d₀)).1 (Finset.mem_filter.1 hj).2
  refine Finset.mem_filter.2 ⟨mem_univ _, h.2.1, lt_of_not_ge fun hc => h.2.2 ?_⟩
  exact (mem_marks (wireKills C) (price7 C d₀)).2 ⟨h.2.1, hc⟩

/-- Numerical conditions on the occurrence bound, dimension, and sampling rate. -/
structure ShortOK (p : SelPar) (n u : ℕ) : Prop where
  hd : 0 < p.d₀
  hu : 1 ≤ p.u₀
  hn : 2 ≤ p.Np
  hun : p.u₀ ≤ p.Np
  hsf : (p.d₀ * (n + 1)).factorial * p.Np ^ (p.d₀ * (n + 1) + 1) < u
  hF : (p.Np : ℝ)^p.u₀ * (1 - (1 / ((p.Q + 1 : ℕ) : ℝ))^(p.d₀ * (n + 1))) ^
    (p.Np + 1 - p.u₀) ≤ 1 / 8

/-- Sample over an arbitrary finite set of expensive gates. Only the union
of the cores and successful sample is needed for the splitting bound. -/
theorem short_sample {α : Type*} [Fintype α] (p : SelPar) {n u : ℕ} (h : ShortOK p n u)
    (K : Finset (Fin B)) (E : Fin B → Finset (Fin b)) (D : Fin B → Fin b → Finset α)
    (hE : ∀ i ∈ K, u ≤ (E i).card) (hD : ∀ i, ∀ j ∈ E i, (D i j).card ≤ p.d₀ * (n+1)) :
    ∃ F : Finset (Fin B × Fin b),
      (∀ ij ∈ F, ij.1 ∈ K ∧ ij.2 ∈ E ij.1) ∧
      (∀ i ∈ freeRows F, (univ.filter fun j => (i,j) ∈ F).card = p.u₀) ∧
      F.card ≤ p.u₀ * B ∧ ((K.card : ℝ) / 2 ≤ (freeRows F).card) ∧
      ∃ H : Finset α, (H.card : ℝ) ≤ p.d₀ * ((n : ℝ)+1) * B + 2 * (Fintype.card α / (p.Q+1 : ℕ)) ∧
        ∀ ij ∈ F, D ij.1 ij.2 ⊆ H := by
  let l := p.d₀ * (n+1)
  let I := fun i => (sfData p.Np (D i) (E i)).1
  let A := fun i => (sfData p.Np (D i) (E i)).2
  let P := fun i j => D i j \ A i
  have hI (i) (hi : i ∈ K) : (I i).card = p.Np ∧ IsSunflower (D i) (I i) (A i) :=
    sfData_spec p.Np l _ _ (hD i) (h.hsf.trans_le (hE i hi))
  have hsub (i) : I i ⊆ E i := sfData_sub _ _ _
  let f := smp p.Q K I P p.u₀ (1/8)
  let S := univ.filter fun x => f x = 0
  let good := fun i => goodPetals 0 (P i) (I i) f
  have hs : (S.card : ℝ) ≤ 2 * (Fintype.card α / (p.Q+1 : ℕ)) ∧
      ((K.filter fun i => (good i).card < p.u₀).card : ℝ) ≤ 2 * (K.card * (1/8)) := by
    refine smp_spec p.Q K I P l p.u₀ h.hu
      (fun i hi => pairDisj_petals _ _ _ (hI i hi).2)
      (fun i _ j hj => (card_le_card sdiff_subset).trans (hD i j (hsub i hj)))
      (fun i hi => by rw [(hI i hi).1]; exact h.hun) (by norm_num) ?_
    intro i hi; rw [(hI i hi).1, Fintype.card_fin]; exact_mod_cast h.hF
  let bits := fun i => pick p.u₀ (good i)
  let F := univ.filter fun ij : Fin B × Fin b => ij.1 ∈ K ∧ ij.2 ∈ bits ij.1
  have hF (ij) : ij ∈ F ↔ ij.1 ∈ K ∧ ij.2 ∈ bits ij.1 := by simp [F]
  have hK : freeRows F ⊆ K := by
    intro i hi
    obtain ⟨ij, hij, rfl⟩ := mem_image.mp hi
    exact ((hF ij).mp hij).1
  have hb' (i) (hi : i ∈ freeRows F) : (bits i).card = p.u₀ := by
    obtain ⟨ij, hij, rfl⟩ := mem_image.mp hi
    exact card_pick_of_nonempty _ _ ⟨ij.2, ((hF ij).mp hij).2⟩
  refine ⟨F, ?_, ?_, ?_, ?_, (K.biUnion A) ∪ S, ?_, ?_⟩
  · intro ij hij
    obtain ⟨h1, h2⟩ := (hF ij).mp hij
    exact ⟨h1, hsub _ (goodPetals_subset _ _ _ _ (pick_sub _ _ h2))⟩
  · intro i hi
    have he : (univ.filter fun j => (i, j) ∈ F) = bits i := by
      ext j; simp only [mem_filter, mem_univ, true_and, hF, hK hi]
    rw [he, hb' i hi]
  · have hsubF : F ⊆ (freeRows F).biUnion fun i => (bits i).image fun j => (i, j) := by
      intro ij hij
      exact mem_biUnion.mpr ⟨ij.1, mem_image.mpr ⟨ij,hij,rfl⟩,
        mem_image.mpr ⟨ij.2, ((hF ij).mp hij).2, rfl⟩⟩
    refine ((card_le_card hsubF).trans card_biUnion_le).trans ?_
    calc _ ≤ ∑ _i ∈ freeRows F, p.u₀ := sum_le_sum fun i hi => card_image_le.trans (hb' i hi).le
      _ ≤ _ := by rw [sum_const, smul_eq_mul, mul_comm]; exact Nat.mul_le_mul_left _ (by simpa using card_le_univ (freeRows F))
  · have hsubK : K ⊆ freeRows F ∪ K.filter (fun i => (good i).card < p.u₀) := by
      intro i hi
      by_cases hlt : (good i).card < p.u₀
      · exact mem_union_right _ (mem_filter.mpr ⟨hi,hlt⟩)
      obtain ⟨j,hj⟩ := pick_nonempty _ h.hu _ (not_lt.mp hlt)
      exact mem_union_left _ (mem_image.mpr ⟨(i,j), (hF _).mpr ⟨hi,hj⟩, rfl⟩)
    have hk : (K.card : ℝ) ≤ (freeRows F).card + ((K.filter fun i => (good i).card < p.u₀).card : ℝ) := by
      exact_mod_cast (card_le_card hsubK).trans (card_union_le _ _)
    linarith only [hk, hs.2, Nat.cast_nonneg (α := ℝ) K.card]
  · have hA : (K.biUnion A).card ≤ l * B := by
      refine card_biUnion_le.trans ?_
      calc _ ≤ ∑ _i ∈ K, l := by
              refine sum_le_sum fun i hi => ?_
              obtain ⟨j,hj,hc⟩ := core_subset _ _ _ (hI i hi).2 (by rw [(hI i hi).1]; exact h.hn)
              exact (card_le_card hc).trans (hD i j (hsub i hj))
        _ ≤ _ := by rw [sum_const, smul_eq_mul, mul_comm]; exact Nat.mul_le_mul_left _ (by simpa using card_le_univ K)
    have hA' : (((K.biUnion A) ∪ S).card : ℝ) ≤ p.d₀ * ((n : ℝ)+1) * B + S.card := by
      unfold l at hA; exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_right hA _)
    exact hA'.trans (add_le_add le_rfl hs.1)
  · intro ij hij g hg
    obtain ⟨hi,hj⟩ := (hF ij).mp hij
    by_cases hcore : g ∈ A ij.1
    · exact mem_union_left _ (mem_biUnion.mpr ⟨_, hi, hcore⟩)
    have hgood := (mem_goodPetals.mp (pick_sub _ _ hj)).2
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hgood g (mem_sdiff.mpr ⟨hg,hcore⟩)⟩)

end

end SelectiveLookup.Thm7
