module

public import FilteredWords.PlantingMeas

@[expose] public section

set_option linter.unusedSectionVars false

/-! # Planting a derivation: density ratios and telescoping (note §3)

For gates `g` with planted parses `e g` the density ratio of the planting step at `g` is
`ρ_g = meas (X_g) (e g) / meas (cand_g) (e g)` ("`a` times the indicator of selecting that slot",
written without reference to the internals of the thinning), and `D_Q = ∏_{g ∈ Q} ρ_g`.

* `pl_mu_telescope`: on every tape the final mass of a parse `t` equals
  `w(word t) Φ(t) D_{gates t}` with `e = subAt t` (product of the ratios telescopes);
* coin dependence of these quantities and integration of the coin of one gate
  (`pl_Ex_mean`, `pl_Ex_mix`), using `ThinProps.mean` and `ThinProps.mix`. -/

namespace FilteredWords

open Finset

instance pl_instNonemptyCoin (n : ℕ) : Nonempty (Coin n) := ⟨fun _ => ⟨0, by positivity⟩⟩

namespace Program

variable {F V Pos Sym G Pc : Type*} [Field F] [AddCommGroup V] [Module F V]
variable (P : Program F V Pos Sym G Pc)
variable [Fintype G] [DecidableEq G] [Fintype Pos] [DecidableEq Pos] [Fintype Pc] [DecidableEq Pc]
variable (hP : P.WF) (wt : Pos → Sym → ℝ)
  (thin : (n : ℕ) → List (Tree Pc × ℝ) → Coin n → List (Tree Pc × ℝ))

/-- Final mass of the parse `s` in the thinned list at its gate. -/
noncomputable def pl_mu (ω : P.Tape hP) (s : Tree Pc) : ℝ :=
  meas (P.procX hP wt thin ω (P.gate s)) s

/-- Candidate mass of the parse `s` at its gate. -/
noncomputable def pl_muC (ω : P.Tape hP) (s : Tree Pc) : ℝ :=
  meas (P.cand wt (P.gate s) (fun h => P.procX hP wt thin ω h)) s

/-- Density ratio of planting `e g` at gate `g`. -/
noncomputable def pl_rho (e : G → Tree Pc) (ω : P.Tape hP) (g : G) : ℝ :=
  meas (P.procX hP wt thin ω g) (e g) / meas (P.cand wt g (fun h => P.procX hP wt thin ω h)) (e g)

/-- Product of the planting ratios over the gates in `Q`. -/
noncomputable def pl_D (Q : Finset G) (e : G → Tree Pc) (ω : P.Tape hP) : ℝ :=
  ∏ g ∈ Q, P.pl_rho hP wt thin e ω g

lemma pl_rho_congr {e e' : G → Tree Pc} {g : G} (h : e g = e' g) (ω : P.Tape hP) :
    P.pl_rho hP wt thin e ω g = P.pl_rho hP wt thin e' ω g := by
  unfold pl_rho; rw [h]

variable {W : Type*} [AddCommGroup W] [Module F W] {K : ℝ}

section Good

variable {thin}
variable (hthin : ThinProps F V W P.vec K thin)
include hthin

lemma pl_X_pos (ω : P.Tape hP) (g : G) : ∀ p ∈ P.procX hP wt thin ω g, 0 < p.2 :=
  (P.procX_good hP wt hthin ω g).1.1.pos

lemma pl_C_pos (ω : P.Tape hP) (g : G) :
    ∀ p ∈ P.cand wt g (fun h => P.procX hP wt thin ω h), 0 < p.2 :=
  (P.procX_good hP wt hthin ω g).2.1.pos

lemma pl_mu_nonneg (ω : P.Tape hP) (s : Tree Pc) : 0 ≤ P.pl_mu hP wt thin ω s :=
  pl_meas_nonneg (fun p hp => (P.pl_X_pos hP wt hthin ω _ p hp).le) s

lemma pl_muC_nonneg (ω : P.Tape hP) (s : Tree Pc) : 0 ≤ P.pl_muC hP wt thin ω s :=
  pl_meas_nonneg (fun p hp => (P.pl_C_pos hP wt hthin ω _ p hp).le) s

lemma pl_rho_nonneg (e : G → Tree Pc) (ω : P.Tape hP) (g : G) :
    0 ≤ P.pl_rho hP wt thin e ω g :=
  div_nonneg (pl_meas_nonneg (fun p hp => (P.pl_X_pos hP wt hthin ω _ p hp).le) _)
    (pl_meas_nonneg (fun p hp => (P.pl_C_pos hP wt hthin ω _ p hp).le) _)

lemma pl_D_nonneg (Q : Finset G) (e : G → Tree Pc) (ω : P.Tape hP) :
    0 ≤ P.pl_D hP wt thin Q e ω :=
  prod_nonneg fun g _ => P.pl_rho_nonneg hP wt hthin e ω g

omit hthin in
lemma pl_meas_pos {R : Type*} [DecidableEq R] {L : List (R × ℝ)} (hL : ∀ p ∈ L, 0 < p.2) {r : R}
    (hr : r ∈ L.map Prod.fst) : 0 < meas L r := by
  induction L with
  | nil => simp at hr
  | cons p L ih =>
    rw [pl_meas_cons]
    have h0 : 0 ≤ meas L r := pl_meas_nonneg (fun q hq => (hL q (by simp [hq])).le) r
    by_cases h : p.1 = r
    · rw [ite_eq_left h]; exact add_pos_of_pos_of_nonneg (hL p (by simp)) h0
    · rw [ite_eq_right h, zero_add]
      refine ih (fun q hq => hL q (by simp [hq])) ?_
      simp only [List.map_cons, List.mem_cons] at hr
      rcases hr with hr | hr
      · exact absurd hr.symm h
      · exact hr

/-- A record missing among the candidates is missing after thinning. -/
lemma pl_meas_X_zero (ω : P.Tape hP) (g : G) (r : Tree Pc)
    (h : meas (P.cand wt g (fun h => P.procX hP wt thin ω h)) r = 0) :
    meas (P.procX hP wt thin ω g) r = 0 := by
  by_contra hne
  have hr := pl_mem_of_meas_ne hne
  have hc := (P.procX_good hP wt hthin ω g).2
  rw [P.procX_eq hP wt thin ω g] at hr
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
  have := hthin.sub _ _ hc.1 hc.2.2 (ω g) p hp
  exact (pl_meas_pos (P.pl_C_pos hP wt hthin ω g) this).ne' h

lemma pl_rho_mul (e : G → Tree Pc) (ω : P.Tape hP) (g : G) :
    P.pl_rho hP wt thin e ω g * meas (P.cand wt g (fun h => P.procX hP wt thin ω h)) (e g) =
      meas (P.procX hP wt thin ω g) (e g) := by
  unfold pl_rho
  by_cases h : meas (P.cand wt g (fun h => P.procX hP wt thin ω h)) (e g) = 0
  · rw [h, mul_zero, P.pl_meas_X_zero hP wt hthin ω g _ h]
  · exact div_mul_cancel₀ _ h

/-- Candidate mass formula on a tape: `[vec s ≠ 0] Gop wt (μ ω) s`. -/
lemma pl_muC_ne (hwt : ∀ i a, 0 ≤ wt i a) (ω : P.Tape hP) {s : Tree Pc} (hs : P.Valid s)
    (hvs : P.vec s ≠ 0) : P.pl_muC hP wt thin ω s = P.Gop wt (P.pl_mu hP wt thin ω) s :=
  P.pl_meas_cand_ne hP hwt (P.gate s) _
    (fun c _ p hp => (P.pl_X_pos hP wt hthin ω c p hp).le) ((P.mem_parses hP).2 ⟨hs, rfl⟩) hvs

omit hthin in
lemma pl_muC_zero (ω : P.Tape hP) {s : Tree Pc} (hvs : P.vec s = 0) :
    P.pl_muC hP wt thin ω s = 0 :=
  P.pl_meas_cand_zero _ _ hvs

/-- Telescoping of the planting ratios along a parse (note §3): the final mass of `t` is
`w(word t) Φ(t) ∏_{g ∈ gates t} ρ_g` with planted parses `subAt t`. -/
lemma pl_mu_telescope (hwt : ∀ i a, 0 ≤ wt i a) (ω : P.Tape hP) :
    ∀ {t : Tree Pc}, P.Valid t →
      P.pl_mu hP wt thin ω t =
        wordWeight wt (P.word t) * P.flow t * P.pl_D hP wt thin (P.gates t) (P.subAt t) ω := by
  intro t hv
  -- μ t = ρ_t * μC t
  have hrho : P.pl_mu hP wt thin ω t =
      P.pl_rho hP wt thin (P.subAt t) ω (P.gate t) * P.pl_muC hP wt thin ω t := by
    have := P.pl_rho_mul hP wt hthin (P.subAt t) ω (P.gate t)
    rw [P.pl_subAt_gate] at this
    exact this.symm
  by_cases hvt : P.vec t = 0
  · have h0 : P.pl_mu hP wt thin ω t = 0 := by
      rw [hrho, P.pl_muC_zero hP wt ω hvt, mul_zero]
    have hr0 : P.pl_rho hP wt thin (P.subAt t) ω (P.gate t) = 0 := by
      unfold pl_rho
      rw [P.pl_subAt_gate]
      have : P.pl_mu hP wt thin ω t = meas (P.procX hP wt thin ω (P.gate t)) t := rfl
      rw [← this, h0, zero_div]
    rw [h0, pl_D, Finset.prod_eq_zero (P.pl_gate_mem_gates t) hr0, mul_zero]
  rw [hrho, P.pl_muC_ne hP wt hthin hwt ω hv hvt]
  cases t with
  | leaf π =>
    rw [pl_Gop_leaf, pl_D, gates, prod_singleton, flow, pl_word_leaf]
    have : P.owner π = P.gate (.leaf π) := rfl
    rw [this]; ring
  | un π t₁ =>
    have hv1 := (P.pl_valid_un.1 hv).2.2
    have ih := pl_mu_telescope hwt ω hv1
    have hnot := P.pl_owner_not_mem_un hP hv
    rw [pl_Gop_un, ih, pl_gates_un]
    unfold pl_D
    rw [prod_insert hnot, flow, pl_word_un]
    have e : ∏ g ∈ P.gates t₁, P.pl_rho hP wt thin (P.subAt (.un π t₁)) ω g =
        ∏ g ∈ P.gates t₁, P.pl_rho hP wt thin (P.subAt t₁) ω g :=
      prod_congr rfl fun g hg => P.pl_rho_congr hP wt thin (P.pl_subAt_un hP hv hg) ω
    rw [e]
    simp only [pl_gate_un]
    ring
  | bin π t₁ t₂ =>
    obtain ⟨_, _, _, hv1, hv2⟩ := P.pl_valid_bin.1 hv
    have ih1 := pl_mu_telescope hwt ω hv1
    have ih2 := pl_mu_telescope hwt ω hv2
    obtain ⟨hdisj, hn1, hn2⟩ := P.pl_gates_disj hP hv
    have hnot : P.owner π ∉ P.gates t₁ ∪ P.gates t₂ := by
      rw [mem_union]; tauto
    rw [pl_Gop_bin, ih1, ih2, pl_gates_bin]
    unfold pl_D
    rw [prod_insert hnot, prod_union hdisj, flow, P.pl_wordWeight_bin hP wt hv]
    have e1 : ∏ g ∈ P.gates t₁, P.pl_rho hP wt thin (P.subAt (.bin π t₁ t₂)) ω g =
        ∏ g ∈ P.gates t₁, P.pl_rho hP wt thin (P.subAt t₁) ω g :=
      prod_congr rfl fun g hg => P.pl_rho_congr hP wt thin (P.pl_subAt_bin_left hP hv hg) ω
    have e2 : ∏ g ∈ P.gates t₂, P.pl_rho hP wt thin (P.subAt (.bin π t₁ t₂)) ω g =
        ∏ g ∈ P.gates t₂, P.pl_rho hP wt thin (P.subAt t₂) ω g :=
      prod_congr rfl fun g hg => P.pl_rho_congr hP wt thin (P.pl_subAt_bin_right hP hv hg) ω
    rw [e1, e2]
    simp only [pl_gate_bin]
    ring

end Good

/-! ## Coin dependence -/

lemma pl_mu_dep (s : Tree Pc) :
    pl_DepOn (P.pl_down (P.gate s)) (fun ω : P.Tape hP => P.pl_mu hP wt thin ω s) :=
  fun ω ω' e => by
    beta_reduce
    unfold pl_mu
    rw [P.pl_procX_dep hP wt thin _ ω ω' e]

lemma pl_C_dep (g : G) {φ : List (Tree Pc × ℝ) → ℝ} :
    pl_DepOn (P.pl_sdown g)
      (fun ω : P.Tape hP => φ (P.cand wt g (fun h => P.procX hP wt thin ω h))) :=
  fun ω ω' e => by
    beta_reduce
    rw [P.pl_cand_dep hP wt thin g ω ω' e]

lemma pl_muC_dep (s : Tree Pc) :
    pl_DepOn (P.pl_sdown (P.gate s)) (fun ω : P.Tape hP => P.pl_muC hP wt thin ω s) :=
  P.pl_C_dep hP wt thin (P.gate s) (φ := fun L => meas L s)

lemma pl_rho_dep (e : G → Tree Pc) (g : G) :
    pl_DepOn (P.pl_down g) (fun ω : P.Tape hP => P.pl_rho hP wt thin e ω g) :=
  fun ω ω' h => by
    beta_reduce
    unfold pl_rho
    rw [P.pl_procX_dep hP wt thin g ω ω' h,
      P.pl_cand_dep hP wt thin g ω ω' (fun x hx => h x (P.pl_sdown_sub g hx))]

lemma pl_D_dep (Q : Finset G) (e : G → Tree Pc) {S : Finset G} (hS : ∀ g ∈ Q, P.pl_down g ⊆ S) :
    pl_DepOn S (fun ω : P.Tape hP => P.pl_D hP wt thin Q e ω) :=
  pl_DepOn_prod Q fun g hg => pl_DepOn_mono (hS g hg) (P.pl_rho_dep hP wt thin e g)

/-! ## Integrating the coin of one gate -/

/-- The coin of gate `g` enters only through the thinning at `g`; integrate it first. -/
lemma pl_Ex_thin (g : G) {S : Finset G} (hgS : g ∉ S) {A : P.Tape hP → ℝ} (hA : pl_DepOn S A)
    (φ : List (Tree Pc × ℝ) → Coin (P.nPar hP g) → ℝ) :
    Ex (fun ω : P.Tape hP => A ω * φ (P.cand wt g (fun h => P.procX hP wt thin ω h)) (ω g)) =
      Ex (fun ω : P.Tape hP =>
        A ω * Ex (φ (P.cand wt g (fun h => P.procX hP wt thin ω h)))) := by
  have := pl_Ex_coin (Ω := fun g => Coin (P.nPar hP g)) g
    (fun ω c => A ω * φ (P.cand wt g (fun h => P.procX hP wt thin ω h)) c) ?_
  · exact this.trans (Ex_congr fun ω => Ex_const_mul _ _)
  · intro ω ω' e c
    have e1 : A ω = A ω' := hA ω ω' fun i hi => e i (fun h => hgS (h ▸ hi))
    have e2 := P.pl_cand_dep hP wt thin g ω ω' fun i hi =>
      e i (fun h => P.pl_not_mem_sdown g (h ▸ hi))
    simp only [e1, e2]

variable {thin}
variable (hthin : ThinProps F V W P.vec K thin)
include hthin

/-- `ThinProps.mean` integrated against a function of the other coins. -/
lemma pl_Ex_mean (g : G) {S : Finset G} (hgS : g ∉ S) {A : P.Tape hP → ℝ} (hA : pl_DepOn S A)
    (r : Tree Pc) :
    Ex (fun ω : P.Tape hP => A ω * meas (P.procX hP wt thin ω g) r) =
      Ex (fun ω : P.Tape hP => A ω * meas (P.cand wt g (fun h => P.procX hP wt thin ω h)) r) := by
  simp only [P.procX_eq hP wt thin _ g]
  rw [P.pl_Ex_thin hP wt thin g hgS hA (fun L c => meas (thin (P.nPar hP g) L c) r)]
  refine Ex_congr fun ω => ?_
  have hc := (P.procX_good hP wt hthin ω g).2
  rw [hthin.mean _ _ hc.1 hc.2.2 r]

open Classical in
/-- The excess of `ThinProps.mix` (zero when the planted record is missing). -/
noncomputable def pl_exc (n : ℕ) (L : List (Tree Pc × ℝ)) (e : Tree Pc) : ℝ :=
  if h : GoodList (F := F) P.vec L ∧ L.length ≤ n ∧ 0 < meas L e then
    Classical.choose (hthin.mix n L h.1 h.2.1 e h.2.2)
  else 0

lemma pl_exc_nonneg (n : ℕ) (L : List (Tree Pc × ℝ)) (e : Tree Pc) :
    0 ≤ P.pl_exc hthin n L e := by
  unfold pl_exc
  split_ifs with h
  · exact (Classical.choose_spec (hthin.mix n L h.1 h.2.1 e h.2.2)).1
  · exact le_rfl

omit hthin in
lemma pl_liveMass_nonneg {L : List (Tree Pc × ℝ)} (hL : ∀ p ∈ L, 0 ≤ p.2) (ℓ : V →ₗ[F] W) :
    0 ≤ liveMass P.vec ℓ L := by
  unfold liveMass
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  exact hL p (List.mem_filter.1 hp).1

lemma pl_exc_le (hK : 0 < K) (n : ℕ) {L : List (Tree Pc × ℝ)} (hL : GoodList (F := F) P.vec L)
    (e : Tree Pc) (ℓ : V →ₗ[F] W) (hℓ : ℓ (P.vec e) ≠ 0) :
    P.pl_exc hthin n L e ≤ liveMass P.vec ℓ L / K := by
  unfold pl_exc
  split_ifs with h
  · exact (Classical.choose_spec (hthin.mix n L h.1 h.2.1 e h.2.2)).2.1 ℓ hℓ
  · exact div_nonneg (P.pl_liveMass_nonneg (fun p hp => (hL.pos p hp).le) ℓ) hK.le

lemma pl_exc_mix (n : ℕ) {L : List (Tree Pc × ℝ)} (hL : GoodList (F := F) P.vec L)
    (hn : L.length ≤ n) (e : Tree Pc) (q : Tree Pc) :
    Ex (fun c : Coin n => meas (thin n L c) e * meas (thin n L c) q / meas L e) ≤
      meas L q + if q = e then P.pl_exc hthin n L e else 0 := by
  have hnn : 0 ≤ meas L q + if q = e then P.pl_exc hthin n L e else 0 :=
    add_nonneg (pl_meas_nonneg (fun p hp => (hL.pos p hp).le) q)
      (by split_ifs; exact P.pl_exc_nonneg hthin n L e; exact le_rfl)
  rw [Ex_div_const]
  rcases (pl_meas_nonneg (fun p hp => (hL.pos p hp).le) e).lt_or_eq with hpos | hz
  · have h : GoodList (F := F) P.vec L ∧ L.length ≤ n ∧ 0 < meas L e := ⟨hL, hn, hpos⟩
    have hx : P.pl_exc hthin n L e = Classical.choose (hthin.mix n L h.1 h.2.1 e h.2.2) := by
      unfold pl_exc; rw [dite_eq_left h]
    rw [div_le_iff₀ hpos, hx, mul_comm]
    exact (Classical.choose_spec (hthin.mix n L h.1 h.2.1 e h.2.2)).2.2 q
  · rw [← hz, div_zero]; exact hnn

/-- `ThinProps.mix` integrated against a nonnegative function of the other coins. -/
lemma pl_Ex_mix (g : G) {S : Finset G} (hgS : g ∉ S) {A : P.Tape hP → ℝ} (hA : pl_DepOn S A)
    (hA0 : ∀ ω, 0 ≤ A ω) (e q : Tree Pc) :
    Ex (fun ω : P.Tape hP => A ω * (meas (P.procX hP wt thin ω g) e *
        meas (P.procX hP wt thin ω g) q /
        meas (P.cand wt g (fun h => P.procX hP wt thin ω h)) e)) ≤
      Ex (fun ω : P.Tape hP => A ω * (meas (P.cand wt g (fun h => P.procX hP wt thin ω h)) q +
        if q = e then
          P.pl_exc hthin (P.nPar hP g) (P.cand wt g (fun h => P.procX hP wt thin ω h)) e
        else 0)) := by
  simp only [P.procX_eq hP wt thin _ g]
  rw [P.pl_Ex_thin hP wt thin g hgS hA
    (fun L c => meas (thin (P.nPar hP g) L c) e * meas (thin (P.nPar hP g) L c) q / meas L e)]
  refine Ex_mono fun ω => mul_le_mul_of_nonneg_left ?_ (hA0 ω)
  have hc := (P.procX_good hP wt hthin ω g).2
  exact P.pl_exc_mix hthin _ hc.1 hc.2.2 e q

end Program

end FilteredWords
