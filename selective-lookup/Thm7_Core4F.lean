module

public import Thm7_Count4
public import Thm7_Sketch
public import Depth4Core

/-!
# Theorem 7 (iii): the depth-four sunflower restriction before the choice of parameters

`core4F` assembles, for a fixed total `w`:
* the good event with the sunflower selector (`exists_badS2` with `sel7`),
* the reduction of the sketch term to cubes (`term_le_bad_add`),
* the bound on one cube (`sketch_cube_le_l1`) with the hubs `Hub7` (sampled
  gates and gates of degree at least `hiTop`) and the bookkeeping of
  `Thm7_Count4`.

The result is the sum of the exceptional probabilities and a cube bound
`exp(hubB ln 2 + (μ/8) ln m + 18 μ² ln 2 / (λ m M) (1 + 2 / (λ m)))`, with
`μ = B / 2^r`, under a budget hypothesis `hbud` on the path count. Parameters
are chosen in a later file.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped BigOperators Classical

noncomputable section

namespace Thm7

variable {b B r : ℕ}

/-- The eligible bits contain the unmarked free bits of a kept row. -/
theorem card_elig_of_kept (C : Circuit b B 4) (d₀ u v : ℕ) (ω : Sel r B) (φ X : Addr b B)
    {i : Fin B} (hi : i ∈ keptRows (wireKills C) (price7 C d₀) u v ω φ X) :
    u ≤ (elig C d₀ φ (pinPA φ X) i).card := by
  refine (le_card_free_of_kept (wireKills C) (price7 C d₀) hi).trans (Finset.card_le_card ?_)
  intro j hj
  have h := (mem_freeOf5 (wireKills C) (price7 C d₀)).1 (Finset.mem_filter.1 hj).2
  refine Finset.mem_filter.2 ⟨mem_univ _, h.2.1, lt_of_not_ge fun hc => h.2.2 ?_⟩
  exact (mem_marks (wireKills C) (price7 C d₀)).2 ⟨h.2.1, hc⟩

/-- The parameter conditions give `SelOK` on every first stage. -/
theorem selOK_of (C : Circuit b B 4) (p : SelPar) (u v : ℕ) (hd₀ : 0 < p.d₀) (hu0 : 1 ≤ p.u₀)
    (hNp : 2 ≤ p.Np) (huNp : p.u₀ ≤ p.Np) (hF0 : 0 ≤ p.F)
    (hF : (p.Np : ℝ) ^ p.u₀ * (1 - (1 / ((p.Q + 1 : ℕ) : ℝ)) ^ p.d₀) ^ (p.Np + 1 - p.u₀) ≤ p.F)
    (hsf : p.d₀.factorial * p.Np ^ (p.d₀ + 1) < u) (ω : Sel r B) (φ X : Addr b B) :
    SelOK C p φ (pinPA φ X) (keptRows (wireKills C) (price7 C p.d₀) u v ω φ X) :=
  ⟨hd₀, hu0, hNp, huNp, hF0, hF, fun _ hi =>
    hsf.trans_le (card_elig_of_kept C p.d₀ u v ω φ X hi)⟩

/-- The selection has `u₀` bits in each selected row. -/
theorem card_selFn_le (C : Circuit b B 4) (p : SelPar) (φ : Addr b B) (π₀ : PA b B)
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

/-- The `L¹` error in the form `Γ k`. -/
theorem l1_good2 {b u : ℕ} {A c Γ κ k : ℝ} (hκ : 0 < κ) (hk1 : κ ≤ k) (hc : 0 ≤ c)
    (hΓ : A + c * Real.sqrt (2 ^ b / (κ * 2 ^ u)) ≤ Γ) :
    A * k + c * Real.sqrt (2 ^ b * k / 2 ^ u) ≤ Γ * k := by
  have hk0 : 0 < k := by linarith
  have e1 : (2 : ℝ) ^ b * k / 2 ^ u = k ^ 2 * (2 ^ b / (k * 2 ^ u)) := by
    field_simp
  have e2 : Real.sqrt ((2 : ℝ) ^ b * k / 2 ^ u) = k * Real.sqrt (2 ^ b / (k * 2 ^ u)) := by
    rw [e1, Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk0.le]
  have e3 : Real.sqrt ((2 : ℝ) ^ b / (k * 2 ^ u)) ≤ Real.sqrt (2 ^ b / (κ * 2 ^ u)) := by
    apply Real.sqrt_le_sqrt
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_right hk1 (by positivity)
  rw [e2]
  have h4 : c * (k * Real.sqrt ((2 : ℝ) ^ b / (k * 2 ^ u))) ≤
      k * (c * Real.sqrt (2 ^ b / (κ * 2 ^ u))) := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e3 hc) hk0.le
  have h5 := mul_le_mul_of_nonneg_right hΓ hk0.le
  nlinarith

theorem q_add_pow_le (q n : ℕ) : (q : ℝ) + 2 ^ n + 1 ≤ (q + 2) * 2 ^ n := by
  have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  nlinarith [mul_nonneg hq0 (sub_nonneg.2 h1)]

/-- The hub bound: sampled gates and gates of degree at least `hiTop`. -/
def hubB (C : Circuit b B 4) (p : SelPar) (hiTop : ℕ) : ℝ :=
  2 * ((expG C p.T p.lo).card / ((p.Q + 1 : ℕ) : ℝ)) + (C.outWires 1 : ℝ) / hiTop

/-- **The bound on one cube.** -/
theorem cube_good4F {G : Type*} [AddCommGroup G] (u' : Addr b B → G) (v' : (Word b → Bool) → G)
    (w : G) (C : Circuit b B 4) (hC : C.WF) (q : ℕ) (hq : C.GroupOrderLe q)
    (p : SelPar) (u v hiTop : ℕ) (hhi : 0 < hiTop) (hd₀ : 0 < p.d₀) (hu0 : 1 ≤ p.u₀)
    (hNp : 2 ≤ p.Np) (huNp : p.u₀ ≤ p.Np) (hF0 : 0 ≤ p.F)
    (hF : (p.Np : ℝ) ^ p.u₀ * (1 - (1 / ((p.Q + 1 : ℕ) : ℝ)) ^ p.d₀) ^ (p.Np + 1 - p.u₀) ≤ p.F)
    (hsf : p.d₀.factorial * p.Np ^ (p.d₀ + 1) < u) (ω : Sel r B) (φ X : Addr b B)
    {β Γ lam m D Lmax μ : ℝ} (hμ : 0 < μ) (hβ : 0 < β) (hlam : 0 < lam)
    (hm0 : 0 < m) (hm1 : m ≤ 1) (hD0 : 0 ≤ D)
    (hk1 : μ / 8 ≤ ((freeRows (sel7 C p u v ω φ X)).card : ℝ))
    (hk2 : ((freeRows (sel7 C p u v ω φ X)).card : ℝ) ≤ 3 * μ)
    (hL1 : ∑ a : Word b, |∑ i ∈ freeRows (sel7 C p u v ω φ X), rowLaw (sel7 C p u v ω φ X) X i a
        - ((freeRows (sel7 C p u v ω φ X)).card : ℝ) / 2 ^ b| ≤
          Γ * (freeRows (sel7 C p u v ω φ X)).card)
    (hD : D ≤ 2 ^ b * (Real.log 2 - (Real.exp (-2 * lam * (1 - β)) + Γ / β) - lam * (1 - m)))
    (hθ : 4 ≤ lam * m * 2 ^ b / (3 * μ))
    (hL : C.outputCost ≤ Lmax)
    (hbud : (p.d₀ : ℝ) * p.u₀ * (3 * μ) * Real.log 2
        + ((1 + (p.T : ℝ)) * (p.d₀ * p.u₀ * (3 * μ)) + p.lo * (p.d₀ * (3 * μ))
            + (bandMass C p.lo hiTop : ℝ)) * Real.log ((max 4 q : ℕ) : ℝ)
        + hubB C p hiTop * Real.log 2 + Lmax + Real.log (q + 2)
        + p.u₀ * (3 * μ) * Real.log 2 ≤ D) :
    sketchCubeCorr u' v' w C (sel7 C p u v ω φ X) X ≤
      Real.exp (hubB C p hiTop * Real.log 2 + μ / 8 * Real.log m
        + 18 * μ ^ 2 * Real.log 2 / (lam * m * 2 ^ b) * (1 + 2 / (lam * m))) := by
  set π₀ := pinPA φ X with hπ₀
  set K := keptRows (wireKills C) (price7 C p.d₀) u v ω φ X with hK
  set F := sel7 C p u v ω φ X with hFdef
  have hFsel : F = selFn C p φ π₀ K := rfl
  set π := selPA F X with hπ
  set R := freeRows F with hR
  have hFB : freeBits π R = F := freeBits_selPA F X
  have hok := selOK_of C p u v hd₀ hu0 hNp huNp hF0 hF hsf ω φ X
  set H1 := hubS C p φ π₀ K ∪ topHubs C hiTop with hH1
  have hk0 : (0 : ℝ) < (R.card : ℝ) := by linarith
  have hne : (freeRows (freeBits π R)).Nonempty := by
    rw [hFB]; exact Finset.card_pos.1 (by exact_mod_cast hk0)
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hQ4 : (4 : ℝ) ≤ ((max 4 q : ℕ) : ℝ) := by exact_mod_cast le_max_left 4 q
  have hQ0 : (0 : ℝ) < ((max 4 q : ℕ) : ℝ) := by linarith
  have hlogQ : 0 ≤ Real.log ((max 4 q : ℕ) : ℝ) := Real.log_nonneg (by linarith)
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  -- the selection is inside the flagged bits
  have hFflag : ∀ ij ∈ F, φ ij.1 ij.2 = true := fun ij hij =>
    ((mem_freeOf5 (wireKills C) (price7 C p.d₀)).1 (sel7_sub C p u v ω φ X hij)).2.1
  have hsurv : ∀ e, survives (wireKills C) π e → survives (wireKills C) π₀ e := by
    intro e h i j v' hv
    obtain ⟨hφ, hx⟩ := pinPA_eq_some hv
    have hnot : (i, j) ∉ F := fun hm => hφ (hFflag _ hm)
    have : π i j = some v' := by
      simp only [hπ, selPA, hnot, ↓reduceIte, hx]
    exact h i j v' this
  have hload : ∀ i j, π i j = none → load (wireKills C) (price7 C p.d₀) π i j < 1 := by
    intro i j hn
    have hm : (i, j) ∈ F := by
      by_contra hc
      simp only [hπ, selPA, hc, ↓reduceIte, reduceCtorEq] at hn
    have he := Finset.mem_filter.1 (chOf_sub_elig C p φ π₀ K i ((mem_selFn C p).1 hm).2)
    exact (load_mono (wireKills C) (price7 C p.d₀) (price7_nonneg C p.d₀) hsurv i j).trans_lt
      he.2.2
  -- counts
  have hFc : (F.card : ℝ) ≤ p.u₀ * (3 * μ) := by
    have h1 : (F.card : ℝ) ≤ p.u₀ * R.card := by exact_mod_cast card_selFn_le C p φ π₀ K
    exact h1.trans (mul_le_mul_of_nonneg_left hk2 (Nat.cast_nonneg _))
  set N := univ.filter fun e : PinIx C => ∃ s ∈ liveGates C π R, e.src = some s with hN
  have hNc : (N.card : ℝ) ≤ p.d₀ * p.u₀ * (3 * μ) := by
    have h1 := live_wires_le7 C p.d₀ hd₀ π R hload
    rw [hFB] at h1
    calc (N.card : ℝ) ≤ p.d₀ * F.card := h1
      _ ≤ p.d₀ * (p.u₀ * (3 * μ)) := mul_le_mul_of_nonneg_left hFc (Nat.cast_nonneg _)
      _ = p.d₀ * p.u₀ * (3 * μ) := by ring
  have hLive : ((liveGates C π R).card : ℝ) ≤ p.d₀ * p.u₀ * (3 * μ) :=
    (Nat.cast_le.2 (Wires4.card_live_le C π R)).trans hNc
  -- the cores of the selected rows
  set Core := R.biUnion fun i => (sfOf C p φ π₀ i).2.map (Function.Embedding.subtype _)
  have hRK : R ⊆ K := freeRows_sel_subset (wireKills C) (price7 C p.d₀) (sel7 C p u v)
    (sel7_sub C p u v) ω φ X
  have hCore : (Core.card : ℝ) ≤ p.d₀ * (3 * μ) := by
    have h1 : Core.card ≤ p.d₀ * R.card := by
      refine card_biUnion_le.trans ?_
      calc ∑ i ∈ R, ((sfOf C p φ π₀ i).2.map (Function.Embedding.subtype _)).card
          ≤ ∑ _i ∈ R, p.d₀ := Finset.sum_le_sum fun i hi => by
            rw [Finset.card_map]; exact card_core_le C p hok (hRK hi)
        _ = p.d₀ * R.card := by rw [sum_const, smul_eq_mul, mul_comm]
    calc (Core.card : ℝ) ≤ p.d₀ * R.card := by exact_mod_cast h1
      _ ≤ p.d₀ * (3 * μ) := mul_le_mul_of_nonneg_left hk2 (Nat.cast_nonneg _)
  have hreach : ∀ g, g < C.width 1 → g ∉ H1 →
      (∃ e : PinIx C, (e.1 : ℕ) = 1 ∧ (e.2.1 : ℕ) = g ∧ ∃ s ∈ liveGates C π R, e.src = some s) →
      p.T ≤ degTo C 1 g → degTo C 1 g < p.lo → g ∈ Core := by
    rintro g hgw hgH ⟨e, he1, he2, s, hs, hsrc⟩ hT hlo
    obtain ⟨hsv, ij, hij, ht⟩ := Wires4.live_wire C π R hs hsrc
    rw [hFB] at hij
    have hgexp : g ∈ expG C p.T p.lo :=
      Finset.mem_filter.2 ⟨Finset.mem_range.2 hgw, hT, hlo⟩
    have hd : (⟨g, hgexp⟩ : ↥(expG C p.T p.lo)) ∈ dest C p.T p.lo π₀ ij.1 ij.2 :=
      Finset.mem_filter.2 ⟨mem_univ _, e, he1, he2, by rw [hsrc]; simp, hsurv e hsv, ht⟩
    rcases Finset.mem_union.1 (dest_subset_of_sel C p hij hd) with h1 | h1
    · exact Finset.mem_biUnion.2 ⟨ij.1, Finset.mem_image.2 ⟨ij, hij, rfl⟩,
        Finset.mem_map.2 ⟨_, h1, rfl⟩⟩
    · exact absurd (Finset.mem_union_left _ (Finset.mem_map.2 ⟨_, h1, rfl⟩)) hgH
  have htop : ∀ g, g < C.width 1 → hiTop ≤ degTo C 1 g → g ∈ H1 := fun g hg hle =>
    Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 hg, hle⟩)
  have hKn0 := knownTotal_le7 C hC (liveGates C π R) H1 p.T p.lo hiTop Core hreach htop
  have hKn : (knownTotal C (liveGates C π R) (Hub7 H1) : ℝ) ≤
      (1 + (p.T : ℝ)) * (p.d₀ * p.u₀ * (3 * μ)) + p.lo * (p.d₀ * (3 * μ))
        + (bandMass C p.lo hiTop : ℝ) := by
    have h1 : (knownTotal C (liveGates C π R) (Hub7 H1) : ℝ) ≤
        N.card + p.T * N.card + p.lo * Core.card + bandMass C p.lo hiTop := by
      exact_mod_cast hKn0
    have h2 : (1 + (p.T : ℝ)) * N.card ≤ (1 + (p.T : ℝ)) * (p.d₀ * p.u₀ * (3 * μ)) :=
      mul_le_mul_of_nonneg_left hNc (by positivity)
    have h3 : (p.lo : ℝ) * Core.card ≤ p.lo * (p.d₀ * (3 * μ)) :=
      mul_le_mul_of_nonneg_left hCore (Nat.cast_nonneg _)
    linarith
  -- hubs
  have hHub : (hubTotal C (Hub7 H1) : ℝ) ≤ hubB C p hiTop := by
    have h1 : hubTotal C (Hub7 H1) ≤ (hubS C p φ π₀ K).card + (topHubs C hiTop).card :=
      (hubTotal_Hub7_le C H1).trans (Finset.card_union_le _ _)
    have h2 := card_hubS_le C p hok
    have h3 : ((topHubs C hiTop).card : ℝ) ≤ (C.outWires 1 : ℝ) / hiTop := by
      rw [le_div_iff₀ (by exact_mod_cast hhi)]
      exact_mod_cast card_topHubs_mul_le C hiTop
    have h1' : (hubTotal C (Hub7 H1) : ℝ) ≤
        ((hubS C p φ π₀ K).card : ℝ) + (topHubs C hiTop).card := by exact_mod_cast h1
    unfold hubB
    linarith
  have e1 : (2 : ℝ) ^ (liveGates C π R).card ≤
      Real.exp (p.d₀ * p.u₀ * (3 * μ) * Real.log 2) := by
    rw [Depth4.pow_eq_exp (by norm_num)]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hLive hlog2)
  have e2 : (((max 4 q : ℕ) : ℝ)) ^ knownTotal C (liveGates C π R) (Hub7 H1) ≤
      Real.exp (((1 + (p.T : ℝ)) * (p.d₀ * p.u₀ * (3 * μ)) + p.lo * (p.d₀ * (3 * μ))
        + (bandMass C p.lo hiTop : ℝ)) * Real.log ((max 4 q : ℕ) : ℝ)) := by
    rw [Depth4.pow_eq_exp hQ0]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hKn hlogQ)
  have e3 : (2 : ℝ) ^ hubTotal C (Hub7 H1) ≤ Real.exp (hubB C p hiTop * Real.log 2) := by
    rw [Depth4.pow_eq_exp (by norm_num)]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hHub hlog2)
  have e4 : Real.exp C.outputCost ≤ Real.exp Lmax := Real.exp_le_exp.2 hL
  have e5 : (q : ℝ) + 2 ^ F.card + 1 ≤
      Real.exp (Real.log (q + 2) + p.u₀ * (3 * μ) * Real.log 2) := by
    have h2 : (2 : ℝ) ^ F.card ≤ Real.exp (p.u₀ * (3 * μ) * Real.log 2) := by
      rw [Depth4.pow_eq_exp (by norm_num)]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hFc hlog2)
    rw [Real.exp_add, Real.exp_log (by linarith)]
    calc (q : ℝ) + 2 ^ F.card + 1 ≤ (q + 2) * 2 ^ F.card := q_add_pow_le q F.card
      _ ≤ (q + 2) * Real.exp (p.u₀ * (3 * μ) * Real.log 2) :=
          mul_le_mul_of_nonneg_left h2 (by linarith)
  have hP : (2 : ℝ) ^ (liveGates C π R).card *
      (max 4 q : ℕ) ^ knownTotal C (liveGates C π R) (Hub7 H1) *
        2 ^ hubTotal C (Hub7 H1) *
          (Real.exp C.outputCost * (q + 2 ^ (freeBits π R).card + 1)) ≤ Real.exp D := by
    rw [hFB]
    calc (2 : ℝ) ^ (liveGates C π R).card *
          (max 4 q : ℕ) ^ knownTotal C (liveGates C π R) (Hub7 H1) *
            2 ^ hubTotal C (Hub7 H1) *
              (Real.exp C.outputCost * (q + 2 ^ F.card + 1))
        ≤ Real.exp (p.d₀ * p.u₀ * (3 * μ) * Real.log 2) *
            Real.exp (((1 + (p.T : ℝ)) * (p.d₀ * p.u₀ * (3 * μ)) + p.lo * (p.d₀ * (3 * μ))
              + (bandMass C p.lo hiTop : ℝ)) * Real.log ((max 4 q : ℕ) : ℝ)) *
            Real.exp (hubB C p hiTop * Real.log 2) *
            (Real.exp Lmax * Real.exp (Real.log (q + 2) + p.u₀ * (3 * μ) * Real.log 2)) := by
          gcongr
      _ = Real.exp (p.d₀ * p.u₀ * (3 * μ) * Real.log 2
            + ((1 + (p.T : ℝ)) * (p.d₀ * p.u₀ * (3 * μ)) + p.lo * (p.d₀ * (3 * μ))
              + (bandMass C p.lo hiTop : ℝ)) * Real.log ((max 4 q : ℕ) : ℝ)
            + hubB C p hiTop * Real.log 2
            + (Lmax + (Real.log (q + 2) + p.u₀ * (3 * μ) * Real.log 2))) := by
          simp only [Real.exp_add]
      _ ≤ Real.exp D := Real.exp_le_exp.2 (by linarith)
  have hθ' : 4 ≤ lam * m * 2 ^ b / ((freeRows (freeBits π R)).card : ℝ) := by
    rw [hFB]
    refine hθ.trans ?_
    gcongr
  have hL1' : ∑ a : Word b, |∑ i ∈ freeRows (freeBits π R), rowLaw (freeBits π R) X i a
      - ((freeRows (freeBits π R)).card : ℝ) / 2 ^ b| ≤ Γ * (freeRows (freeBits π R)).card := by
    rw [hFB]; exact hL1
  have key := sketch_cube_le_l1 u' v' w C hC q hq π X (selPA_agrees F X) R (Hub7 H1) hne hlam
    hm0 hm1 hD0 hβ hL1' hD hθ' hP
  rw [hFB] at key
  refine key.trans ?_
  have hlogm : Real.log m ≤ 0 := Real.log_nonpos hm0.le hm1
  have e6 : m ^ R.card ≤ Real.exp (μ / 8 * Real.log m) := by
    rw [Depth4.pow_eq_exp hm0]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonpos_right hk1 hlogm)
  have hsq : 2 * (R.card : ℝ) ^ 2 ≤ 18 * μ ^ 2 := by
    have h9 : (R.card : ℝ) ^ 2 ≤ (3 * μ) ^ 2 := pow_le_pow_left₀ hk0.le hk2 2
    have h9' : (3 * μ) ^ 2 = 9 * μ ^ 2 := by ring
    linarith
  have hc : 0 < lam * m * 2 ^ b := by positivity
  have hd : 0 ≤ 1 + 2 / (lam * m) := by positivity
  have e7 : Real.exp (2 * (R.card : ℝ) ^ 2 * Real.log 2 / (lam * m * 2 ^ b) *
        (1 + 2 / (lam * m))) ≤
      Real.exp (18 * μ ^ 2 * Real.log 2 / (lam * m * 2 ^ b) * (1 + 2 / (lam * m))) := by
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ hd)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsq hlog2) hc.le
  have e8 : (2 : ℝ) ^ hubTotal C (Hub7 H1) * (m ^ R.card *
      Real.exp (2 * (R.card : ℝ) ^ 2 * Real.log 2 / (lam * m * 2 ^ b) * (1 + 2 / (lam * m)))) ≤
      Real.exp (hubB C p hiTop * Real.log 2) * (Real.exp (μ / 8 * Real.log m) *
        Real.exp (18 * μ ^ 2 * Real.log 2 / (lam * m * 2 ^ b) * (1 + 2 / (lam * m)))) :=
    mul_le_mul e3 (mul_le_mul e6 e7 (by positivity) (by positivity)) (by positivity)
      (by positivity)
  refine e8.trans (le_of_eq ?_)
  rw [Real.exp_add, Real.exp_add]
  ring

end Thm7

open Thm7 in
/-- **Theorem 7 (iii), before the choice of parameters.** The sketch term of a
depth-four circuit is at most the exceptional probabilities of the sunflower
restriction plus the bound on a good cube. -/
theorem core4F {b B : ℕ} {G : Type*} [AddCommGroup G] (u' : Addr b B → G)
    (v' : (Word b → Bool) → G) (w : G) (C : Circuit b B 4) (hC : C.WF) (q : ℕ)
    (hq : C.GroupOrderLe q) (p : SelPar) (r u v hiTop t nd : ℕ) (huv : u ≤ v)
    (hu0v : p.u₀ ≤ v) (hhi : 0 < hiTop) (hd₀ : 0 < p.d₀) (hu0 : 1 ≤ p.u₀)
    (hNp : 2 ≤ p.Np) (huNp : p.u₀ ≤ p.Np) (hF0 : 0 ≤ p.F) (hF1 : 4 * p.F ≤ 1)
    (hF : (p.Np : ℝ) ^ p.u₀ * (1 - (1 / ((p.Q + 1 : ℕ) : ℝ)) ^ p.d₀) ^ (p.Np + 1 - p.u₀) ≤ p.F)
    (hsf : p.d₀.factorial * p.Np ^ (p.d₀ + 1) < u)
    {δ γ β Γ lam m D Lmax : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hγ : 0 ≤ γ) (hβ : 0 < β)
    (hlam : 0 < lam) (hm0 : 0 < m) (hm1 : m ≤ 1) (hD0 : 0 ≤ D) (hB : 0 < B)
    (hdef : (nd : ℝ) + (t : ℝ) / ((v + 1 - u : ℕ) : ℝ) ≤ δ * B / 32)
    (hΓ : 25 * γ + 2 * δ + 2 * (4 * p.F) +
        6 * Real.sqrt (2 ^ b / ((B : ℝ) / 2 ^ r / 8 * 2 ^ p.u₀)) ≤ Γ)
    (hD : D ≤ 2 ^ b * (Real.log 2 - (Real.exp (-2 * lam * (1 - β)) + Γ / β) - lam * (1 - m)))
    (hθ : 4 ≤ lam * m * 2 ^ b / (3 * ((B : ℝ) / 2 ^ r)))
    (hL : C.outputCost ≤ Lmax)
    (hbud : (p.d₀ : ℝ) * p.u₀ * (3 * ((B : ℝ) / 2 ^ r)) * Real.log 2
        + ((1 + (p.T : ℝ)) * (p.d₀ * p.u₀ * (3 * ((B : ℝ) / 2 ^ r)))
            + p.lo * (p.d₀ * (3 * ((B : ℝ) / 2 ^ r)))
            + (bandMass C p.lo hiTop : ℝ)) * Real.log ((max 4 q : ℕ) : ℝ)
        + hubB C p hiTop * Real.log 2 + Lmax + Real.log (q + 2)
        + p.u₀ * (3 * ((B : ℝ) / 2 ^ r)) * Real.log 2 ≤ D) :
    term u' v' C w ≤
      Real.exp (∑ e, price7 C p.d₀ e) * ((3 + Real.exp (-1)) / 4) ^ t
        + 2 ^ B * (Real.exp v * ((1 + Real.exp (-1)) / 2) ^ b) ^ nd
        + Real.exp (-((B : ℝ) / 2 ^ r) / 8) + Real.exp (-((B : ℝ) / 2 ^ r))
        + Real.exp (-(δ * ((B : ℝ) / 2 ^ r)) / 16)
        + (Real.exp (-(γ ^ 2 * ((B : ℝ) / 2 ^ r)) / 32)
          + Real.exp (-(γ ^ 2 * ((B : ℝ) / 2 ^ r)) / 64))
        + Real.exp (hubB C p hiTop * Real.log 2 + (B : ℝ) / 2 ^ r / 8 * Real.log m
            + 18 * ((B : ℝ) / 2 ^ r) ^ 2 * Real.log 2 / (lam * m * 2 ^ b) *
              (1 + 2 / (lam * m))) := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hμ : 0 < (B : ℝ) / 2 ^ r := by positivity
  obtain ⟨Bad, hBad, hgood⟩ :=
    exists_badS2 (wireKills C) (price7 C p.d₀) (price7_nonneg C p.d₀) r huv hu0v
      (sel7 C p u v) (sel7_sub C p u v) (sel7_congr C p u v) (sel7_row C p u v)
      (ε := 4 * p.F) (by positivity) hF1
      (fun ω φ X => card_drop_le C p (selOK_of C p u v hd₀ hu0 hNp huNp hF0 hF hsf ω φ X))
      hδ hδ1 hγ t nd hdef
  have hcorr := term_le_bad_add u' v' w C
    (fun (ωφ : Sel r B × Addr b B) X => sel7 C p u v ωφ.1 ωφ.2 X)
    (fun ωφ => freeConsistent_sel (wireKills C) (price7 C p.d₀) (sel7 C p u v)
      (sel7_sub C p u v) (sel7_congr C p u v) ωφ.1 ωφ.2) Bad
    (τ := Real.exp (hubB C p hiTop * Real.log 2 + (B : ℝ) / 2 ^ r / 8 * Real.log m
            + 18 * ((B : ℝ) / 2 ^ r) ^ 2 * Real.log 2 / (lam * m * 2 ^ b) *
              (1 + 2 / (lam * m))))
    (Real.exp_pos _).le
    (fun ωφ X hnb => by
      obtain ⟨hk1, hk2, hl1⟩ := hgood ωφ.1 ωφ.2 X hnb
      exact cube_good4F u' v' w C hC q hq p u v hiTop hhi hd₀ hu0 hNp huNp hF0 hF hsf
        ωφ.1 ωφ.2 X hμ hβ hlam hm0 hm1 hD0 hk1 hk2
        (hl1.trans (l1_good2 (by positivity) hk1 (by norm_num) hΓ)) hD hθ hL hbud)
  linarith

end

end SelectiveLookup
