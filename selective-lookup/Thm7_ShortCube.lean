module

public import Thm7_ShortSelect
public import Thm7_TrimTilt

/-! # A restriction certificate for the two short-neighborhood cases -/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup.Thm7

open Finset
open scoped BigOperators Classical

noncomputable section

variable {b B d : ℕ} (C : Circuit b B d) (p : SelPar) (n u v : ℕ)

def allRows (B : ℕ) : Sel 0 B := fun _ _ => false

def eligibleRows (φ X : Addr b B) :=
  keptRows (wireKills C) (price7 C p.d₀) u v (allRows B) φ X

theorem kept_many (φ X : Addr b B) {t nd : ℕ} (huv : u ≤ v)
    (hdef : (nd : ℝ) + t / ((v + 1 - u : ℕ) : ℝ) ≤ (B : ℝ) / 2)
    (hm : (marks (wireKills C) (price7 C p.d₀) φ X).card < t)
    (hl : (Good5.lowRows v φ).card < nd) :
    (B : ℝ) / 2 ≤ (eligibleRows C p u v φ X).card := by
  have h := (Good5.card_defRows_le _ _ huv hm hl).trans hdef
  have hun : (univ : Finset (Fin B)) ⊆ eligibleRows C p u v φ X ∪
      Good5.defRows (wireKills C) (price7 C p.d₀) u v φ X := by
    intro i _
    simp only [eligibleRows, keptRows, selRows, allRows, Good5.defRows, mem_union,
      mem_filter, mem_univ, true_and, implies_true]
    omega
  have hh := (card_le_card hun).trans (card_union_le _ _)
  rw [card_univ, Fintype.card_fin] at hh
  have hh' := Nat.cast_le (α := ℝ) |>.mpr hh
  rw [Nat.cast_add] at hh'
  linarith

structure Restriction (φ : Addr b B) (π : PA b B) (K : Finset (Fin B))
    (F : Finset (Fin B × Fin b)) : Prop where
  sub : ∀ ij ∈ F, ij.1 ∈ K ∧ ij.2 ∈ elig C p.d₀ φ π ij.1
  dim : ∀ i ∈ freeRows F, (univ.filter fun j => (i,j) ∈ F).card = p.u₀
  size : F.card ≤ p.u₀ * B
  rows : (K.card : ℝ)/2 ≤ (freeRows F).card
  hubs : ∃ H : Finset ↥(heavy C p.T), (H.card : ℝ) ≤
    p.d₀ * ((n : ℝ)+1) * B + 2 * ((heavy C p.T).card / (p.Q+1 : ℕ)) ∧
    ∀ ij ∈ F, adj C p.T π ij.1 ij.2 ⊆ H

theorem choose_short (hs : Short C n) (hok : ShortOK p n u) (φ : Addr b B) :
    ∃ f : Addr b B → Finset (Fin B × Fin b),
      (∀ X, Restriction C p n φ (pinPA φ X) (eligibleRows C p u v φ X) (f X)) ∧
      ∀ X Y, SameOff (flagBits φ) X Y → f Y = f X := by
  have hex (π : PA b B) (K : Finset (Fin B)) (hK : ∀ i ∈ K, u ≤ (elig C p.d₀ φ π i).card) :
      ∃ F, Restriction C p n φ π K F := by
    obtain ⟨F, h1, h2, h3, h4, H, h5, h6⟩ := short_sample p hok K (elig C p.d₀ φ π)
      (adj C p.T π) hK (fun i j hj => card_adj_le C hs p.T p.d₀ hok.hd π i j (mem_filter.mp hj).2.2)
    rw [Fintype.card_coe] at h5
    exact ⟨F, h1, h2, h3, h4, H, h5, h6⟩
  let f := fun π K hK => Classical.choose (hex π K hK)
  have he (X : Addr b B) : ∀ i ∈ eligibleRows C p u v φ X, u ≤ (elig C p.d₀ φ (pinPA φ X) i).card :=
    fun _ hi => card_elig_short C p.d₀ u v (allRows B) φ X hi
  refine ⟨fun X => f _ _ (he X), fun X => Classical.choose_spec (hex _ _ (he X)), ?_⟩
  intro X Y h
  have hK : eligibleRows C p u v φ Y = eligibleRows C p u v φ X :=
    keptRows_congr _ _ u v (allRows B) h
  exact by simp only [pinPA_congr h, hK]

variable {C p n}

theorem Restriction.flag {φ : Addr b B} {π : PA b B} {K F}
    (h : Restriction C p n φ π K F) : F ⊆ flagBits φ := by
  intro ij hij
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (h.sub ij hij).2).2.1⟩

/-- The log of the crude path family count. -/
theorem path_budget {q : ℕ} {D M N H U L : ℝ} {f l k h : ℕ}
    (hl : (l : ℝ) ≤ M) (hk : (k : ℝ) ≤ N) (hh : (h : ℝ) ≤ H) (hf : (f : ℝ) ≤ U)
    (hb : M * Real.log 2 + N * Real.log ((max 4 q : ℕ) : ℝ) + H * Real.log 2 +
        L + Real.log (q + 2) + U * Real.log 2 ≤ D) :
    (2 : ℝ)^l * (max 4 q : ℕ)^k * 2^h * (Real.exp L * (q + 2^f + 1)) ≤ Real.exp D := by
  have h2 := (Real.log_pos one_lt_two).le
  have hq : (1 : ℝ) ≤ ((max 4 q : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ max 4 q by omega)
  have h0 := Real.log_nonneg hq
  have h1 : (q : ℝ) + 2^f + 1 ≤ (q + 2) * 2^f := q_add_pow_le _ _
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (Real.exp_pos L).le)
    (by positivity : 0 ≤ (2 : ℝ)^l * (max 4 q : ℕ)^k * 2^h)).trans ?_
  rw [Depth4.pow_eq_exp (by norm_num : (0 : ℝ) < 2),
    Depth4.pow_eq_exp (by linarith : (0 : ℝ) < ((max 4 q : ℕ) : ℝ)),
    Depth4.pow_eq_exp (by norm_num : (0 : ℝ) < 2), Depth4.pow_eq_exp (by norm_num : (0 : ℝ) < 2),
    ← Real.exp_log (by positivity : 0 < (q : ℝ) + 2)]
  simp only [← Real.exp_add, Real.exp_le_exp]
  linarith only [hb, mul_le_mul_of_nonneg_right hl h2, mul_le_mul_of_nonneg_right hk h0,
    mul_le_mul_of_nonneg_right hh h2, mul_le_mul_of_nonneg_right hf h2]

set_option maxHeartbeats 900000 in
theorem short_cube {G : Type*} [AddCommGroup G] (u' : Addr b B → G) (v' : (Word b → Bool) → G)
    (w : G) (hC : C.WF) (q : ℕ) (hq : C.GroupOrderLe q) (hs : Short C n)
    {φ X : Addr b B} {K F} (h : Restriction C p n φ (pinPA φ X) K F)
    (hd : 0 < p.d₀) (hk : (B : ℝ)/4 ≤ (freeRows F).card)
    {R θ D H : ℝ} (hR : 0 < R) (hlog : 2 ≤ Real.log R) (ht : 4 ≤ θ) (hD0 : 0 ≤ D)
    (hD : 8 * D ≤ θ * B) (hscale : 4 * θ * R^4 * B ≤ 2^b)
    (hcap : ∀ i ∈ freeRows F, ∀ a, rowLaw F X i a ≤ R * (2 * (R * (B / (2 : ℝ)^b))))
    (hH : 3 * (p.d₀ * ((n : ℝ)+1) * B + 2 * ((heavy C p.T).card / (p.Q+1 : ℕ))) ≤ H)
    (hbud : (p.d₀ : ℝ) * p.u₀ * B * Real.log 2 +
      (1 + 2 * ((n : ℝ)+1) * p.T) * (p.d₀ * p.u₀ * (B : ℝ)) * Real.log ((max 4 q : ℕ) : ℝ) +
      H * Real.log 2 + C.outputCost + Real.log (q + 2) + p.u₀ * (B : ℝ) * Real.log 2 ≤ D) :
    sketchCubeCorr u' v' w C F X ≤ Real.exp (H * Real.log 2 + (2 - Real.log R) * (B/4)) *
      penalty (flagBits φ) F X R := by
  let π := selPA F X
  let S := freeRows F
  let Live := liveGates C π S
  have hFB : freeBits π S = F := freeBits_selPA _ _
  have hsurv : ∀ e, survives (wireKills C) π e → survives (wireKills C) (pinPA φ X) e := by
    intro e he i j z hz
    obtain ⟨hφ, hx⟩ := pinPA_eq_some hz
    have hn : (i,j) ∉ F := fun hm => hφ (mem_filter.mp (h.sub _ hm).2).2.1
    exact he i j z (by simp [π, selPA, hn, hx])
  have hload : ∀ i j, π i j = none → load (wireKills C) (price7 C p.d₀) π i j < 1 := by
    intro i j hn
    have hm : (i, j) ∈ F := by by_contra hc; simp [π, selPA, hc] at hn
    exact (load_mono _ _ (price7_nonneg C p.d₀) hsurv i j).trans_lt (mem_filter.mp (h.sub _ hm).2).2.2
  obtain ⟨Z, hz, hZ⟩ := h.hubs
  let A := Z.map (Function.Embedding.subtype _)
  have hcover : ∀ g ∈ visited C Live, g ∈ heavy C p.T → g ∈ A := by
    intro g hg hgt
    obtain ⟨e, he, hge⟩ := mem_biUnion.mp hg
    obtain ⟨s, hs', hsrc⟩ := (mem_filter.mp he).2
    obtain ⟨hsv, ij, hij, htouch⟩ := Wires4.live_wire C π S hs' hsrc
    rw [hFB] at hij
    exact mem_map.mpr ⟨⟨g,hgt⟩, hZ ij hij (mem_filter.mpr ⟨mem_univ _, e, hsurv e hsv,
      htouch, by rw [hsrc]; simp, hge⟩), rfl⟩
  have hU : (F.card : ℝ) ≤ p.u₀ * (B : ℝ) := by exact_mod_cast h.size
  have hN : ((bottomSet C Live).card : ℝ) ≤ p.d₀ * p.u₀ * (B : ℝ) := by
    have h1 := live_wires_le7 C p.d₀ hd π S hload
    rw [hFB] at h1
    rw [mul_assoc]; exact h1.trans (mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg _))
  have hl : (Live.card : ℝ) ≤ p.d₀ * p.u₀ * (B : ℝ) :=
    (Nat.cast_le.mpr (Wires4.card_live_le C π S)).trans hN
  have hKnown : (knownTotal C Live (fun _ => A) : ℝ) ≤
      (1 + 2 * ((n : ℝ)+1) * p.T) * (p.d₀ * p.u₀ * (B : ℝ)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hN (by positivity : 0 ≤ 1 + 2 * ((n : ℝ)+1) * p.T))
    exact_mod_cast known_short C hs hC Live A p.T hcover
  have hh : (hubTotal C (fun _ => A) : ℝ) ≤ H := by
    have h1 := split_le C hs A
    unfold A at h1; rw [card_map] at h1
    have h2 : (hubTotal C (fun _ => A) : ℝ) ≤ 3 * Z.card := by exact_mod_cast h1
    linarith only [h2, hz, hH]
  have hU' : ((freeBits π S).card : ℝ) ≤ p.u₀ * (B : ℝ) := by rw [hFB]; exact hU
  have hcounts := path_budget hl hKnown hh hU' hbud
  have hD' : 2 * D ≤ θ * (freeRows (freeBits π S)).card := by
    rw [hFB]; linarith only [hD, mul_le_mul_of_nonneg_left hk (by linarith : 0 ≤ θ)]
  have key := sketch_trim_bound u' v' w C hC q hq π X (selPA_agrees F X) S (fun _ => A)
    (flagBits φ) hR ht hD0 hD' hscale (by rw [hFB]; exact hcap) hcounts
  rw [hFB] at key
  refine key.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (penalty_pos _ _ _ hR.le).le)
  exact add_le_add (mul_le_mul_of_nonneg_right hh (Real.log_pos one_lt_two).le)
    (mul_le_mul_of_nonpos_left hk (by linarith))

end

end SelectiveLookup.Thm7
