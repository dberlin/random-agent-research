module

public import Thm7_InterpolationSelect

/-! # Fractional sketch estimates with bounded reach -/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup.Thm7.Interpolation

open Finset Filter
open scoped Classical BigOperators

noncomputable section

universe uG

variable {b B r n : ℕ}

def totalSplits (C : Circuit b B 5) (p : Params) (hiTop : ℕ) : ℝ :=
  3 * (2 * ((heavy C p.T).card / ((p.Q + 1 : ℕ) : ℝ)) + (C.wires : ℝ) / hiTop)

/-- **The bound on one cube.** -/
theorem reach_cube {G : Type*} [AddCommGroup G] (u' : Addr b B → G) (v' : (Word b → Bool) → G)
    (w : G) (C : Circuit b B 5) (hC : C.WF) (q : ℕ) (hq : C.GroupOrderLe q)
    (p : Params) (hs : Short C n) (hw : 2 * (n+1) * p.rate ≤ p.d₀) (u v hiTop : ℕ) (hhi : 0 < hiTop) (hd₀ : 0 < p.rate) (hu0 : 1 ≤ p.u₀)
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
            + (band C p.lo hiTop : ℝ)) * Real.log ((max 4 q : ℕ) : ℝ)
        + totalSplits C p hiTop * Real.log 2 + Lmax + Real.log (q + 2)
        + p.u₀ * (3 * μ) * Real.log 2 ≤ D) :
    sketchCubeCorr u' v' w C (sel7 C p u v ω φ X) X ≤
      Real.exp (totalSplits C p hiTop * Real.log 2 + μ / 8 * Real.log m
        + 18 * μ ^ 2 * Real.log 2 / (lam * m * 2 ^ b) * (1 + 2 / (lam * m))) := by
  set π₀ := pinPA φ X with hπ₀
  set K := keptRows (wireKills C) (price7 C p.rate) u v ω φ X with hK
  set F := sel7 C p u v ω φ X with hFdef
  have hFsel : F = selFn C p φ π₀ K := rfl
  set π := selPA F X with hπ
  set R := freeRows F with hR
  have hFB : freeBits π R = F := freeBits_selPA F X
  have hok := selOK_of C p hs hw u v hd₀ hu0 hNp huNp hF0 hF hsf ω φ X
  set H1 := hubS C p φ π₀ K ∪ heavy C hiTop with hH1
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
    ((mem_freeOf5 (wireKills C) (price7 C p.rate)).1 (sel7_sub C p u v ω φ X hij)).2.1
  have hsurv : ∀ e, survives (wireKills C) π e → survives (wireKills C) π₀ e := by
    intro e h i j v' hv
    obtain ⟨hφ, hx⟩ := pinPA_eq_some hv
    have hnot : (i, j) ∉ F := fun hm => hφ (hFflag _ hm)
    have : π i j = some v' := by
      simp only [hπ, selPA, hnot, ↓reduceIte, hx]
    exact h i j v' this
  have hload : ∀ i j, π i j = none → load (wireKills C) (price7 C p.rate) π i j < 1 := by
    intro i j hn
    have hm : (i, j) ∈ F := by
      by_contra hc
      simp only [hπ, selPA, hc, ↓reduceIte, reduceCtorEq] at hn
    have he := Finset.mem_filter.1 (chOf_sub_elig C p φ π₀ K i ((mem_selFn C p).1 hm).2)
    exact (load_mono (wireKills C) (price7 C p.rate) (price7_nonneg C p.rate) hsurv i j).trans_lt
      he.2.2
  -- counts
  have hFc : (F.card : ℝ) ≤ p.u₀ * (3 * μ) := by
    have h1 : (F.card : ℝ) ≤ p.u₀ * R.card := by exact_mod_cast card_selFn_le C p φ π₀ K
    exact h1.trans (mul_le_mul_of_nonneg_left hk2 (Nat.cast_nonneg _))
  set N := univ.filter fun e : PinIx C => ∃ s ∈ liveGates C π R, e.src = some s with hN
  have hNl : (N.card : ℝ) ≤ p.rate * p.u₀ * (3 * μ) := by
    have h1 := live_wires_le7 C p.rate hd₀ π R hload
    rw [hFB] at h1
    calc (N.card : ℝ) ≤ p.rate * F.card := h1
      _ ≤ p.rate * (p.u₀ * (3 * μ)) := mul_le_mul_of_nonneg_left hFc (Nat.cast_nonneg _)
      _ = p.rate * p.u₀ * (3 * μ) := by ring
  have hNc : (N.card : ℝ) ≤ p.d₀ * p.u₀ * (3 * μ) := by
    have hrate : p.rate ≤ p.d₀ := (Nat.le_mul_of_pos_left p.rate (by positivity : 0 < 2 * (n+1))).trans hw
    exact hNl.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hrate) (Nat.cast_nonneg _)) (by positivity))
  have hLive : ((liveGates C π R).card : ℝ) ≤ p.d₀ * p.u₀ * (3 * μ) :=
    (Nat.cast_le.2 (Wires4.card_live_le C π R)).trans hNc
  -- the cores of the selected rows
  set Core := R.biUnion fun i => (sfOf C p φ π₀ i).2.map (Function.Embedding.subtype _)
  have hRK : R ⊆ K := freeRows_sel_subset (wireKills C) (price7 C p.rate) (sel7 C p u v)
    (sel7_sub C p u v) ω φ X
  have hcore (i : Fin B) (hi : i ∈ R) : (sfOf C p φ π₀ i).2.card ≤ p.rate * (n+1) := by
    obtain ⟨hc, hsf'⟩ := sfOf_spec C p hok (hRK hi)
    obtain ⟨j, hj, hK'⟩ := core_subset _ _ _ hsf' (by rw [hc]; exact hok.hNp)
    exact (card_le_card hK').trans (card_adj_le C hs p.T p.rate hd₀ π₀ i j
      (mem_filter.mp (sfData_sub _ _ _ hj)).2.2)
  have hCore : 2 * (Core.card : ℝ) ≤ p.d₀ * (3 * μ) := by
    have h1 : Core.card ≤ p.rate * (n+1) * R.card := by
      refine card_biUnion_le.trans ?_
      calc ∑ i ∈ R, ((sfOf C p φ π₀ i).2.map (Function.Embedding.subtype _)).card
          ≤ ∑ _i ∈ R, p.rate * (n+1) := sum_le_sum fun i hi => by rw [card_map]; exact hcore i hi
        _ = p.rate * (n+1) * R.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have h' : 2 * Core.card ≤ p.d₀ * R.card := by
      refine (Nat.mul_le_mul_left 2 h1).trans ?_
      rw [show 2 * (p.rate * (n+1) * R.card) = 2 * (n+1) * p.rate * R.card by ring]
      exact Nat.mul_le_mul_right _ hw
    exact le_trans (by exact_mod_cast h') (mul_le_mul_of_nonneg_left hk2 (Nat.cast_nonneg _))
  have hreach : ∀ g ∈ visited C (liveGates C π R), g ∈ heavy C p.T → g ∈ Core ∨ g ∈ H1 := by
    intro g hg hheavy
    obtain ⟨e,he,hg'⟩ := mem_biUnion.mp hg
    obtain ⟨s,hls,hsrc⟩ := (mem_filter.mp he).2
    obtain ⟨hsv, ij, hij, ht⟩ := Wires4.live_wire C π R hls hsrc
    rw [hFB] at hij
    have hd : (⟨g, hheavy⟩ : ↥(heavy C p.T)) ∈ adj C p.T π₀ ij.1 ij.2 :=
      mem_filter.mpr ⟨mem_univ _,e,hsurv e hsv,ht,by rw [hsrc]; simp,hg'⟩
    rcases mem_union.mp (dest_subset_of_sel C p hij hd) with h1 | h1
    · exact Or.inl (mem_biUnion.mpr ⟨ij.1, mem_image.mpr ⟨ij,hij,rfl⟩,mem_map.mpr ⟨_,h1,rfl⟩⟩)
    · exact Or.inr (mem_union_left _ (mem_map.mpr ⟨_,h1,rfl⟩))
  have hKn0 := known_band C hs hC (liveGates C π R) H1 Core p.T p.lo hiTop hreach
    (fun _ h => mem_union_right _ h)
  have hKn : (knownTotal C (liveGates C π R) (fun _ => H1) : ℝ) ≤
      (1 + (p.T : ℝ)) * (p.d₀ * p.u₀ * (3 * μ)) + p.lo * (p.d₀ * (3 * μ))
        + (band C p.lo hiTop : ℝ) := by
    have hbnd : (knownTotal C (liveGates C π R) (fun _ => H1) : ℝ) ≤
        (1 + 2 * ((n : ℝ)+1) * p.T) * N.card + 2 * (Core.card : ℝ) * p.lo + band C p.lo hiTop := by
      exact_mod_cast hKn0
    have hw' : 2 * ((n : ℝ)+1) * p.rate ≤ p.d₀ := by exact_mod_cast hw
    have ht := mul_le_mul_of_nonneg_right hw' (by positivity : (0 : ℝ) ≤ p.T * p.u₀ * (3 * μ))
    linarith only [hbnd, hNc, ht, mul_le_mul_of_nonneg_right hCore (Nat.cast_nonneg (α := ℝ) p.lo),
      mul_le_mul_of_nonneg_left hNl (by positivity : (0 : ℝ) ≤ 2 * ((n : ℝ)+1) * p.T)]
  have hHub : (hubTotal C (fun _ => H1) : ℝ) ≤ totalSplits C p hiTop := by
    have h1 : (hubTotal C (fun _ => H1) : ℝ) ≤ 3 *
        (((hubS C p φ π₀ K).card : ℝ) + (heavy C hiTop).card) := by
      exact_mod_cast (split_le C hs H1).trans (Nat.mul_le_mul_left 3 (card_union_le _ _))
    have h2 := card_hubS_le C p hok
    have h3 : ((heavy C hiTop).card : ℝ) ≤ (C.wires : ℝ) / hiTop := by
      rw [le_div_iff₀ (by exact_mod_cast hhi)]
      exact_mod_cast card_heavy C hs hiTop
    unfold totalSplits
    linarith only [h1,h2,h3]
  have e1 : (2 : ℝ) ^ (liveGates C π R).card ≤
      Real.exp (p.d₀ * p.u₀ * (3 * μ) * Real.log 2) := by
    rw [Depth4.pow_eq_exp (by norm_num)]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hLive hlog2)
  have e2 : (((max 4 q : ℕ) : ℝ)) ^ knownTotal C (liveGates C π R) (fun _ => H1) ≤
      Real.exp (((1 + (p.T : ℝ)) * (p.d₀ * p.u₀ * (3 * μ)) + p.lo * (p.d₀ * (3 * μ))
        + (band C p.lo hiTop : ℝ)) * Real.log ((max 4 q : ℕ) : ℝ)) := by
    rw [Depth4.pow_eq_exp hQ0]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hKn hlogQ)
  have e3 : (2 : ℝ) ^ hubTotal C (fun _ => H1) ≤ Real.exp (totalSplits C p hiTop * Real.log 2) := by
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
      (max 4 q : ℕ) ^ knownTotal C (liveGates C π R) (fun _ => H1) *
        2 ^ hubTotal C (fun _ => H1) *
          (Real.exp C.outputCost * (q + 2 ^ (freeBits π R).card + 1)) ≤ Real.exp D := by
    rw [hFB]
    calc (2 : ℝ) ^ (liveGates C π R).card *
          (max 4 q : ℕ) ^ knownTotal C (liveGates C π R) (fun _ => H1) *
            2 ^ hubTotal C (fun _ => H1) *
              (Real.exp C.outputCost * (q + 2 ^ F.card + 1))
        ≤ Real.exp (p.d₀ * p.u₀ * (3 * μ) * Real.log 2) *
            Real.exp (((1 + (p.T : ℝ)) * (p.d₀ * p.u₀ * (3 * μ)) + p.lo * (p.d₀ * (3 * μ))
              + (band C p.lo hiTop : ℝ)) * Real.log ((max 4 q : ℕ) : ℝ)) *
            Real.exp (totalSplits C p hiTop * Real.log 2) *
            (Real.exp Lmax * Real.exp (Real.log (q + 2) + p.u₀ * (3 * μ) * Real.log 2)) := by
          gcongr
      _ = Real.exp (p.d₀ * p.u₀ * (3 * μ) * Real.log 2
            + ((1 + (p.T : ℝ)) * (p.d₀ * p.u₀ * (3 * μ)) + p.lo * (p.d₀ * (3 * μ))
              + (band C p.lo hiTop : ℝ)) * Real.log ((max 4 q : ℕ) : ℝ)
            + totalSplits C p hiTop * Real.log 2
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
  have key := sketch_cube_le_l1 u' v' w C hC q hq π X (selPA_agrees F X) R (fun _ => H1) hne hlam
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
  have e8 : (2 : ℝ) ^ hubTotal C (fun _ => H1) * (m ^ R.card *
      Real.exp (2 * (R.card : ℝ) ^ 2 * Real.log 2 / (lam * m * 2 ^ b) * (1 + 2 / (lam * m)))) ≤
      Real.exp (totalSplits C p hiTop * Real.log 2) * (Real.exp (μ / 8 * Real.log m) *
        Real.exp (18 * μ ^ 2 * Real.log 2 / (lam * m * 2 ^ b) * (1 + 2 / (lam * m)))) :=
    mul_le_mul e3 (mul_le_mul e6 e7 (by positivity) (by positivity)) (by positivity)
      (by positivity)
  refine e8.trans (le_of_eq ?_)
  rw [Real.exp_add, Real.exp_add]
  ring

theorem reach_core {b B : ℕ} {G : Type*} [AddCommGroup G] (u' : Addr b B → G)
    (v' : (Word b → Bool) → G) (w : G) (C : Circuit b B 5) (hC : C.WF) (q : ℕ)
    (hq : C.GroupOrderLe q) (p : Params) (hs : Short C n) (hw : 2 * (n+1) * p.rate ≤ p.d₀) (r u v hiTop t nd : ℕ) (huv : u ≤ v)
    (hu0v : p.u₀ ≤ v) (hhi : 0 < hiTop) (hd₀ : 0 < p.rate) (hu0 : 1 ≤ p.u₀)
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
            + (band C p.lo hiTop : ℝ)) * Real.log ((max 4 q : ℕ) : ℝ)
        + totalSplits C p hiTop * Real.log 2 + Lmax + Real.log (q + 2)
        + p.u₀ * (3 * ((B : ℝ) / 2 ^ r)) * Real.log 2 ≤ D) :
    term u' v' C w ≤
      Real.exp (∑ e, price7 C p.rate e) * ((3 + Real.exp (-1)) / 4) ^ t
        + 2 ^ B * (Real.exp v * ((1 + Real.exp (-1)) / 2) ^ b) ^ nd
        + Real.exp (-((B : ℝ) / 2 ^ r) / 8) + Real.exp (-((B : ℝ) / 2 ^ r))
        + Real.exp (-(δ * ((B : ℝ) / 2 ^ r)) / 16)
        + (Real.exp (-(γ ^ 2 * ((B : ℝ) / 2 ^ r)) / 32)
          + Real.exp (-(γ ^ 2 * ((B : ℝ) / 2 ^ r)) / 64))
        + Real.exp (totalSplits C p hiTop * Real.log 2 + (B : ℝ) / 2 ^ r / 8 * Real.log m
            + 18 * ((B : ℝ) / 2 ^ r) ^ 2 * Real.log 2 / (lam * m * 2 ^ b) *
              (1 + 2 / (lam * m))) := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hμ : 0 < (B : ℝ) / 2 ^ r := by positivity
  obtain ⟨Bad, hBad, hgood⟩ :=
    exists_badS2 (wireKills C) (price7 C p.rate) (price7_nonneg C p.rate) r huv hu0v
      (sel7 C p u v) (sel7_sub C p u v) (sel7_congr C p u v) (sel7_row C p u v)
      (ε := 4 * p.F) (by positivity) hF1
      (fun ω φ X => card_drop_le C p (selOK_of C p hs hw u v hd₀ hu0 hNp huNp hF0 hF hsf ω φ X))
      hδ hδ1 hγ t nd hdef
  have hcorr := term_le_bad_add u' v' w C
    (fun (ωφ : Sel r B × Addr b B) X => sel7 C p u v ωφ.1 ωφ.2 X)
    (fun ωφ => freeConsistent_sel (wireKills C) (price7 C p.rate) (sel7 C p u v)
      (sel7_sub C p u v) (sel7_congr C p u v) ωφ.1 ωφ.2) Bad
    (τ := Real.exp (totalSplits C p hiTop * Real.log 2 + (B : ℝ) / 2 ^ r / 8 * Real.log m
            + 18 * ((B : ℝ) / 2 ^ r) ^ 2 * Real.log 2 / (lam * m * 2 ^ b) *
              (1 + 2 / (lam * m))))
    (Real.exp_pos _).le
    (fun ωφ X hnb => by
      obtain ⟨hk1, hk2, hl1⟩ := hgood ωφ.1 ωφ.2 X hnb
      exact reach_cube u' v' w C hC q hq p hs hw u v hiTop hhi hd₀ hu0 hNp huNp hF0 hF hsf
        ωφ.1 ωφ.2 X hμ hβ hlam hm0 hm1 hD0 hk1 hk2
        (hl1.trans (l1_good2 (by positivity) hk1 (by norm_num) hΓ)) hD hθ hL hbud)
  linarith

end

end SelectiveLookup.Thm7.Interpolation
