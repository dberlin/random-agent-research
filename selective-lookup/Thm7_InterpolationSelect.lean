module

public import Thm7_InterpolationBand
public import Thm7_ShortSelect

/-! # Fractional restriction with enlarged sunflower width -/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup.Thm7.Interpolation

open Finset Filter
open scoped Classical BigOperators

noncomputable section

universe uG

variable {b B r n : ℕ}

structure Params extends SelPar where
  /-- The actual bottom cutoff, before allowing for second-layer neighbors. -/
  rate : ℕ

variable (C : Circuit b B 5) (p : Params)

/-- The sunflower of row `i`. -/
def sfOf (φ : Addr b B) (π₀ : PA b B) (i : Fin B) : Finset (Fin b) × Finset ↥(heavy C p.T) :=
  sfData p.Np (adj C p.T π₀ i) (elig C p.rate φ π₀ i)

/-- The petals of row `i`. -/
def petOf (φ : Addr b B) (π₀ : PA b B) (i : Fin B) (j : Fin b) : Finset ↥(heavy C p.T) :=
  adj C p.T π₀ i j \ (sfOf C p φ π₀ i).2

/-- The sample. -/
def smpOf (φ : Addr b B) (π₀ : PA b B) (K : Finset (Fin B)) : ↥(heavy C p.T) → Fin (p.Q + 1) :=
  smp p.Q K (fun i => (sfOf C p φ π₀ i).1) (petOf C p φ π₀) p.u₀ p.F

/-- The chosen bits of row `i`. -/
def chOf (φ : Addr b B) (π₀ : PA b B) (K : Finset (Fin B)) (i : Fin B) : Finset (Fin b) :=
  pick p.u₀ (goodPetals 0 (petOf C p φ π₀ i) (sfOf C p φ π₀ i).1 (smpOf C p φ π₀ K))

/-- The selection from the first-stage data. -/
def selFn (φ : Addr b B) (π₀ : PA b B) (K : Finset (Fin B)) : Finset (Fin B × Fin b) :=
  univ.filter fun ij => ij.1 ∈ K ∧ ij.2 ∈ chOf C p φ π₀ K ij.1

/-- The sampled gates (shared gate indices). -/
def hubS (φ : Addr b B) (π₀ : PA b B) (K : Finset (Fin B)) : Finset ℕ :=
  (univ.filter fun g => smpOf C p φ π₀ K g = 0).map (Function.Embedding.subtype _)

/-- **The selector.** -/
def sel7 (u v : ℕ) : Sel r B → Addr b B → Addr b B → Finset (Fin B × Fin b) :=
  fun ω φ X => selFn C p φ (pinPA φ X) (keptRows (wireKills C) (price7 C p.rate) u v ω φ X)

theorem mem_selFn {φ : Addr b B} {π₀ : PA b B} {K : Finset (Fin B)} {ij : Fin B × Fin b} :
    ij ∈ selFn C p φ π₀ K ↔ ij.1 ∈ K ∧ ij.2 ∈ chOf C p φ π₀ K ij.1 := by
  unfold selFn; simp

theorem sel7_congr (u v : ℕ) : SelCongr (sel7 (r := r) C p u v) := by
  intro ω φ X X' h
  unfold sel7
  rw [pinPA_congr h, keptRows_congr (wireKills C) (price7 C p.rate) u v ω h]

theorem chOf_sub_elig (φ : Addr b B) (π₀ : PA b B) (K : Finset (Fin B)) (i : Fin B) :
    chOf C p φ π₀ K i ⊆ elig C p.rate φ π₀ i := by
  refine (pick_sub _ _).trans ?_
  refine (goodPetals_subset _ _ _ _).trans ?_
  exact sfData_sub _ _ _

theorem sel7_sub (u v : ℕ) :
    SelSub (wireKills C) (price7 C p.rate) u v (sel7 (r := r) C p u v) := by
  intro ω φ X ij hij
  unfold sel7 at hij
  rw [mem_selFn] at hij
  have he := Finset.mem_filter.1 (chOf_sub_elig C p _ _ _ _ hij.2)
  rw [mem_freeOf5]
  refine ⟨hij.1, he.2.1, fun hm => ?_⟩
  rw [mem_marks] at hm
  linarith [hm.2, he.2.2]

theorem sel7_row (u v : ℕ) : SelRow2 p.u₀ (sel7 (r := r) C p u v) := by
  intro ω φ X i hi
  unfold freeRows at hi
  obtain ⟨ij, hij, rfl⟩ := Finset.mem_image.1 hi
  have hij' := (mem_selFn C p).1 hij
  have hne : (chOf C p φ (pinPA φ X) (keptRows (wireKills C) (price7 C p.rate) u v ω φ X)
      ij.1).Nonempty := ⟨ij.2, hij'.2⟩
  have hc := card_pick_of_nonempty _ _ hne
  unfold sel7
  have : (univ.filter fun j : Fin b => (ij.1, j) ∈ selFn C p φ (pinPA φ X)
      (keptRows (wireKills C) (price7 C p.rate) u v ω φ X)) =
      chOf C p φ (pinPA φ X) (keptRows (wireKills C) (price7 C p.rate) u v ω φ X) ij.1 := by
    ext j
    simp only [Finset.mem_filter, mem_univ, true_and, mem_selFn]
    exact ⟨fun h => h.2, fun h => ⟨hij'.1, h⟩⟩
  rw [this]
  unfold chOf at hc ⊢
  rw [hc]

/-- Every destination of a selected bit is a core gate of its row or sampled. -/
theorem dest_subset_of_sel {φ : Addr b B} {π₀ : PA b B} {K : Finset (Fin B)}
    {ij : Fin B × Fin b} (h : ij ∈ selFn C p φ π₀ K) :
    adj C p.T π₀ ij.1 ij.2 ⊆
      (sfOf C p φ π₀ ij.1).2 ∪ univ.filter fun g => smpOf C p φ π₀ K g = 0 := by
  have h' := (mem_selFn C p).1 h
  have hg := pick_sub _ _ h'.2
  have hall := (mem_goodPetals.1 hg).2
  intro g hgd
  by_cases hc : g ∈ (sfOf C p φ π₀ ij.1).2
  · exact Finset.mem_union_left _ hc
  · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨mem_univ _, hall g ?_⟩)
    unfold petOf
    exact Finset.mem_sdiff.2 ⟨hgd, hc⟩

/-! ## Quantitative facts under the parameter conditions -/

/-- The conditions on the first stage under which the sunflowers exist. -/
structure SelOK (φ : Addr b B) (π₀ : PA b B) (K : Finset (Fin B)) : Prop where
  hdeg : ∀ i j, load (wireKills C) (price7 C p.rate) π₀ i j < 1 →
    (adj C p.T π₀ i j).card ≤ p.d₀
  hu : 1 ≤ p.u₀
  hNp : 2 ≤ p.Np
  huNp : p.u₀ ≤ p.Np
  hF0 : 0 ≤ p.F
  hF : (p.Np : ℝ) ^ p.u₀ * (1 - (1 / ((p.Q + 1 : ℕ) : ℝ)) ^ p.d₀) ^ (p.Np + 1 - p.u₀) ≤ p.F
  helig : ∀ i ∈ K, p.d₀.factorial * p.Np ^ (p.d₀ + 1) < (elig C p.rate φ π₀ i).card

theorem sfOf_spec {φ : Addr b B} {π₀ : PA b B} {K : Finset (Fin B)} (hok : SelOK C p φ π₀ K)
    {i : Fin B} (hi : i ∈ K) :
    (sfOf C p φ π₀ i).1.card = p.Np ∧
      IsSunflower (adj C p.T π₀ i) (sfOf C p φ π₀ i).1 (sfOf C p φ π₀ i).2 :=
  sfData_spec p.Np p.d₀ _ _ (fun j hj => hok.hdeg i j
    (Finset.mem_filter.1 hj).2.2) (hok.helig i hi)

theorem smpOf_spec {φ : Addr b B} {π₀ : PA b B} {K : Finset (Fin B)} (hok : SelOK C p φ π₀ K) :
    ((univ.filter fun x => smpOf C p φ π₀ K x = 0).card : ℝ) ≤
        2 * ((heavy C p.T).card / (p.Q + 1 : ℕ)) ∧
      ((K.filter fun ρ => (goodPetals 0 (petOf C p φ π₀ ρ) (sfOf C p φ π₀ ρ).1
        (smpOf C p φ π₀ K)).card < p.u₀).card : ℝ) ≤ 2 * (K.card * p.F) := by
  have h := smp_spec (B := B) p.Q K (fun i => (sfOf C p φ π₀ i).1) (petOf C p φ π₀) p.d₀ p.u₀
    hok.hu
    (fun ρ hρ => by
      unfold petOf
      convert pairDisj_petals _ _ _ (sfOf_spec C p hok hρ).2)
    (fun ρ hρ j hj => (Finset.card_le_card Finset.sdiff_subset).trans
      (hok.hdeg ρ j
        (Finset.mem_filter.1 (sfData_sub _ _ _ hj)).2.2))
    (fun ρ hρ => by rw [(sfOf_spec C p hok hρ).1]; exact hok.huNp) hok.hF0
    (fun ρ hρ => by rw [(sfOf_spec C p hok hρ).1, Fintype.card_fin]; exact_mod_cast hok.hF)
  rw [Fintype.card_coe] at h
  exact h

/-- Few sampled gates. -/
theorem card_hubS_le {φ : Addr b B} {π₀ : PA b B} {K : Finset (Fin B)}
    (hok : SelOK C p φ π₀ K) :
    ((hubS C p φ π₀ K).card : ℝ) ≤ 2 * ((heavy C p.T).card / (p.Q + 1 : ℕ)) := by
  unfold hubS
  rw [Finset.card_map]
  exact (smpOf_spec C p hok).1

/-- Few dropped rows. -/
theorem card_drop_le {φ : Addr b B} {π₀ : PA b B} {K : Finset (Fin B)}
    (hok : SelOK C p φ π₀ K) :
    2 * ((K.card : ℝ) - (freeRows (selFn C p φ π₀ K)).card) ≤ 4 * p.F * K.card := by
  have hsub : K \ freeRows (selFn C p φ π₀ K) ⊆ K.filter fun ρ =>
      (goodPetals 0 (petOf C p φ π₀ ρ) (sfOf C p φ π₀ ρ).1 (smpOf C p φ π₀ K)).card < p.u₀ := by
    intro i hi
    obtain ⟨hiK, hiF⟩ := Finset.mem_sdiff.1 hi
    refine Finset.mem_filter.2 ⟨hiK, lt_of_not_ge fun hc => hiF ?_⟩
    obtain ⟨j, hj⟩ := pick_nonempty _ hok.hu _ hc
    exact Finset.mem_image.2 ⟨(i, j), (mem_selFn C p).2 ⟨hiK, hj⟩, rfl⟩
  have hFK : freeRows (selFn C p φ π₀ K) ⊆ K := by
    intro i hi
    obtain ⟨ij, hij, rfl⟩ := Finset.mem_image.1 hi
    exact ((mem_selFn C p).1 hij).1
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset hFK] at h1
  have h2 := (smpOf_spec C p hok).2
  have h3 : ((K.card - (freeRows (selFn C p φ π₀ K)).card : ℕ) : ℝ) =
      (K.card : ℝ) - (freeRows (selFn C p φ π₀ K)).card := by
    rw [Nat.cast_sub (Finset.card_le_card hFK)]
  have h4 : ((K.card - (freeRows (selFn C p φ π₀ K)).card : ℕ) : ℝ) ≤ 2 * (K.card * p.F) :=
    (Nat.cast_le.2 h1).trans h2
  rw [h3] at h4
  linarith

/-- Each core has at most `d₀` gates. -/
theorem card_core_le {φ : Addr b B} {π₀ : PA b B} {K : Finset (Fin B)}
    (hok : SelOK C p φ π₀ K) {i : Fin B} (hi : i ∈ K) :
    (sfOf C p φ π₀ i).2.card ≤ p.d₀ := by
  obtain ⟨hc, hs⟩ := sfOf_spec C p hok hi
  obtain ⟨j, hj, hK⟩ := core_subset _ _ _ hs (by rw [hc]; exact hok.hNp)
  exact (Finset.card_le_card hK).trans (hok.hdeg i j
    (Finset.mem_filter.1 (sfData_sub _ _ _ hj)).2.2)

theorem selOK_of (hs : Short C n) (hw : 2 * (n+1) * p.rate ≤ p.d₀) (u v : ℕ)
    (hd₀ : 0 < p.rate) (hu0 : 1 ≤ p.u₀) (hNp : 2 ≤ p.Np) (huNp : p.u₀ ≤ p.Np) (hF0 : 0 ≤ p.F)
    (hF : (p.Np : ℝ) ^ p.u₀ * (1 - (1 / ((p.Q + 1 : ℕ) : ℝ)) ^ p.d₀) ^ (p.Np + 1 - p.u₀) ≤ p.F)
    (hsf : p.d₀.factorial * p.Np ^ (p.d₀ + 1) < u) (ω : Sel r B) (φ X : Addr b B) :
    SelOK C p φ (pinPA φ X) (keptRows (wireKills C) (price7 C p.rate) u v ω φ X) := by
  refine ⟨?_,hu0,hNp,huNp,hF0,hF,fun _ hi => hsf.trans_le (card_elig_short C p.rate u v ω φ X hi)⟩
  intro i j h
  refine (card_adj_le C hs p.T p.rate hd₀ _ i j h).trans (le_trans ?_ hw)
  rw [show 2 * (n+1) * p.rate = 2 * (p.rate * (n+1)) by ring]
  omega

theorem card_selFn_le (φ : Addr b B) (π₀ : PA b B)
    (K : Finset (Fin B)) :
    (selFn C p φ π₀ K).card ≤ p.u₀ * (freeRows (selFn C p φ π₀ K)).card := by
  set F := selFn C p φ π₀ K
  have hsub : F ⊆ (freeRows F).biUnion fun i => (chOf C p φ π₀ K i).image fun j => (i, j) := by
    intro ij hij
    refine Finset.mem_biUnion.2 ⟨ij.1, Finset.mem_image.2 ⟨ij, hij, rfl⟩, ?_⟩
    exact Finset.mem_image.2 ⟨ij.2, ((mem_selFn C p).1 hij).2, rfl⟩
  refine (Finset.card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc ∑ i ∈ freeRows F, ((chOf C p φ π₀ K i).image fun j => (i, j)).card
      ≤ ∑ _i ∈ freeRows F, p.u₀ := Finset.sum_le_sum fun i hi => by
        refine Finset.card_image_le.trans (le_of_eq (card_pick_of_nonempty _ _ ?_))
        obtain ⟨ij, hij, rfl⟩ := Finset.mem_image.1 hi
        exact ⟨ij.2, ((mem_selFn C p).1 hij).2⟩
    _ = p.u₀ * (freeRows F).card := by rw [sum_const, smul_eq_mul, mul_comm]


end

end SelectiveLookup.Thm7.Interpolation
