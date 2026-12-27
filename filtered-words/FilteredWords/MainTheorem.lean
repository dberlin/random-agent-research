module

public import FilteredWords.Planting
public import FilteredWords.FirstExtras
public import FilteredWords.Thin
public import FilteredWords.MomentsSampler
public import FilteredWords.MomentsRounding

@[expose] public section

/-! # The Theorem of note §1: display (1), exact zero, FPRAS and samplers

`moment_bound` combines the planting identity (§3, `Program.planting`) with the first-extras
bound (§4, `first_extras`) and the flow identity. `estimator_theorem` states display (1) for the
estimator built with the rank sampler of §2 (`thinRank`, dyadic `K = 2^κ`), and the corollaries give
the FPRAS (median of independent runs) and the samplers of §5. -/

set_option linter.unusedSectionVars false

namespace FilteredWords

open Finset

namespace Program

variable {F V Pos Sym G Pc W : Type*} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W]
variable (P : Program F V Pos Sym G Pc)
variable [Fintype G] [DecidableEq G] [Fintype Pos] [DecidableEq Pos] [Fintype Pc] [DecidableEq Pc]
  [DecidableEq (Pos → Option Sym)]

theorem flow_nonneg (t : Tree Pc) : 0 ≤ P.flow t := by
  induction t with
  | leaf π => simp only [flow]; positivity
  | un π t ih => simp only [flow]; positivity
  | bin π t₁ t₂ ih₁ ih₂ => simp only [flow]; positivity

/-- Number of distinct gates of a tree is at most its number of gate occurrences. -/
theorem gates_card_le_size (t : Tree Pc) : (P.gates t).card ≤ t.size := by
  induction t with
  | leaf π => simp [gates, Tree.size]
  | un π t ih =>
    simp only [gates, Tree.size]
    exact (card_insert_le _ _).trans (by omega)
  | bin π t₁ t₂ ih₁ ih₂ =>
    simp only [gates, Tree.size]
    exact (card_insert_le _ _).trans (by have := card_union_le (P.gates t₁) (P.gates t₂); omega)

theorem Zlive_eq_Zacc (hP : P.WF) (wt : Pos → Sym → ℝ) (r : G) (ℓ : V →ₗ[F] W) :
    P.Zlive hP wt r ℓ = P.Zacc hP wt r ℓ := by
  classical
  unfold Zlive Zacc acc
  rw [Finset.sum_filter]

variable (hP : P.WF) {wt : Pos → Sym → ℝ} (hwt : ∀ i a, 0 ≤ wt i a) {K : ℝ}
  {thin : (n : ℕ) → List (Tree Pc × ℝ) → Coin n → List (Tree Pc × ℝ)}
  (hthin : ThinProps F V W P.vec K thin)

include hwt hthin in
/-- Display (1), second half, for any thinning with the properties of §2:
`E[X_x Ẑ] ≤ (1+1/K)^s w(x) Z`, where `s` bounds the number of gates of every root parse. -/
theorem moment_bound (hK : 0 < K) {r : G} {ℓ : V →ₗ[F] W} (hinv : P.ParseInv hP r ℓ)
    {s : ℕ} (hs : ∀ τ ∈ P.parses hP r, (P.gates τ).card ≤ s)
    {x : Pos → Option Sym} (hx : x ∈ P.acc hP r ℓ) :
    Ex (fun ω => P.Xw hP wt thin r x ω * P.Zhat hP wt thin r ℓ ω) ≤
      (1 + 1 / K) ^ s * wordWeight wt x * P.Zacc hP wt r ℓ := by
  classical
  obtain ⟨M, a, hMa, hE⟩ := P.planting hP hwt hthin hK hinv x hx
  refine hE.trans ?_
  have hZ0 : 0 ≤ P.Zacc hP wt r ℓ :=
    Finset.sum_nonneg (fun y _ => Finset.prod_nonneg (fun i _ => by
      cases y i <;> simp [hwt]))
  have hw0 : 0 ≤ wordWeight wt x :=
    Finset.prod_nonneg (fun i _ => by cases x i <;> simp [hwt])
  have hC1 : (1 : ℝ) ≤ 1 + 1 / K := by have : 0 < 1 / K := by positivity
                                       linarith
  have hxl : x ∈ P.lang hP r := by
    simp only [acc, Finset.mem_filter] at hx; exact hx.1
  have key : ∀ τ ∈ (P.parses hP r).filter (fun τ => P.word τ = x),
      P.flow τ * ∑ t ∈ P.parses hP r, (if ℓ (P.vec t) ≠ 0 then M τ t else 0) ≤
        P.flow τ * ((1 + 1 / K) ^ s * P.Zacc hP wt r ℓ) := by
    intro τ hτ
    obtain ⟨h0, ha0, H1, H2⟩ := hMa τ hτ
    have hτp := (Finset.mem_filter.mp hτ).1
    have hval := ((P.mem_parses hP).mp hτp).1
    have hfe := first_extras P hP hwt hK hval (a τ) ha0 (M τ) h0 H1 H2 r ℓ hinv
    rw [Zlive_eq_Zacc] at hfe
    refine mul_le_mul_of_nonneg_left (hfe.trans ?_) (P.flow_nonneg τ)
    refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC1 ?_) hZ0
    exact (Finset.card_filter_le _ _).trans (hs τ hτp)
  calc wordWeight wt x * ∑ τ ∈ (P.parses hP r).filter (fun τ => P.word τ = x),
        P.flow τ * ∑ t ∈ P.parses hP r, (if ℓ (P.vec t) ≠ 0 then M τ t else 0)
      ≤ wordWeight wt x * ∑ τ ∈ (P.parses hP r).filter (fun τ => P.word τ = x),
          P.flow τ * ((1 + 1 / K) ^ s * P.Zacc hP wt r ℓ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum key) hw0
    _ = (1 + 1 / K) ^ s * wordWeight wt x * P.Zacc hP wt r ℓ := by
        rw [← Finset.sum_mul, P.flow_sum hP hxl]; ring

section Concrete

variable {F V Pos Sym G Pc W : Type*} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W]
variable (P : Program F V Pos Sym G Pc)
variable [Fintype G] [DecidableEq G] [Fintype Pos] [DecidableEq Pos] [Fintype Pc] [DecidableEq Pc]
  [DecidableEq (Pos → Option Sym)]

/-- The estimator of note §2 with the rank sampler of §2, dyadic `K = 2^κ`. -/
noncomputable abbrev estX (hP : P.WF) (wt : Pos → Sym → ℝ) (κ : ℕ) (r : G) :=
  P.Xw hP wt (thinRank F P.vec κ) r

noncomputable abbrev estZ (hP : P.WF) (wt : Pos → Sym → ℝ) (κ : ℕ) (r : G) (ℓ : V →ₗ[F] W) :=
  P.Zhat hP wt (thinRank F P.vec κ) r ℓ

/-- **Theorem (note §1), display (1) and the exact-zero assertion.** For a well-formed program,
nonnegative position weights, a root test `ℓ` whose bit depends only on the root word
(`ParseInv`), and the estimator built with the rank sampler with `K = 2^κ`: for every accepted
word `x`, `E X_x = w(x)` and `E[X_x Ẑ] ≤ (1+1/K)^s w(x) Z`, where `s` bounds the number of gate
occurrences of every root parse; `Ẑ = ∑_{x accepted} X_x ≥ 0`; and on every tape `Ẑ = 0` iff
`Z = 0`. -/
theorem estimator_theorem (hP : P.WF) {wt : Pos → Sym → ℝ} (hwt : ∀ i a, 0 ≤ wt i a) (κ : ℕ)
    {r : G} {ℓ : V →ₗ[F] W} (hinv : P.ParseInv hP r ℓ)
    {s : ℕ} (hs : ∀ τ ∈ P.parses hP r, τ.size ≤ s) :
    (∀ x ∈ P.acc hP r ℓ, Ex (P.estX hP wt κ r x) = wordWeight wt x) ∧
    (∀ x ∈ P.acc hP r ℓ, Ex (fun ω => P.estX hP wt κ r x ω * P.estZ hP wt κ r ℓ ω) ≤
      (1 + 1 / (2 : ℝ) ^ κ) ^ s * wordWeight wt x * P.Zacc hP wt r ℓ) ∧
    (∀ x ω, 0 ≤ P.estX hP wt κ r x ω) ∧
    (∀ ω, P.estZ hP wt κ r ℓ ω = ∑ x ∈ P.acc hP r ℓ, P.estX hP wt κ r x ω) ∧
    (∀ ω, P.estZ hP wt κ r ℓ ω = 0 ↔ P.Zacc hP wt r ℓ = 0) := by
  have hthin := thinRank_props F P.vec W κ
  refine ⟨fun x hx => P.Ex_Xw hP hwt hthin hinv hx, fun x hx => ?_,
    fun x ω => P.Xw_nonneg hP hthin r x ω, fun ω => P.Zhat_eq_sum hP hthin hinv ω,
    fun ω => P.Zhat_eq_zero_iff hP hwt hthin hinv ω⟩
  exact P.moment_bound hP hwt hthin (by positivity) hinv
    (fun τ hτ => (P.gates_card_le_size τ).trans (hs τ hτ)) hx

/-- Variant with `s` the number of gates (the note: "bounded by the number of gates (that bound can
replace s)"). -/
theorem estimator_theorem_card (hP : P.WF) {wt : Pos → Sym → ℝ} (hwt : ∀ i a, 0 ≤ wt i a) (κ : ℕ)
    {r : G} {ℓ : V →ₗ[F] W} (hinv : P.ParseInv hP r ℓ) {x : Pos → Option Sym}
    (hx : x ∈ P.acc hP r ℓ) :
    Ex (fun ω => P.estX hP wt κ r x ω * P.estZ hP wt κ r ℓ ω) ≤
      (1 + 1 / (2 : ℝ) ^ κ) ^ (Fintype.card G) * wordWeight wt x * P.Zacc hP wt r ℓ :=
  P.moment_bound hP hwt (thinRank_props F P.vec W κ) (by positivity) hinv
    (fun τ _ => Finset.card_le_univ _) hx

/-- The estimator packaged as a `MomentEstimator` (input of the §5 consequences). -/
noncomputable def momentEstimator (hP : P.WF) {wt : Pos → Sym → ℝ} (hwt : ∀ i a, 0 ≤ wt i a)
    (κ : ℕ) {r : G} {ℓ : V →ₗ[F] W} (hinv : P.ParseInv hP r ℓ) (s : ℕ)
    (hs : ∀ τ ∈ P.parses hP r, τ.size ≤ s) :
    MomentEstimator (P.Tape hP) (Pos → Option Sym) where
  acc := P.acc hP r ℓ
  X := P.estX hP wt κ r
  w := wordWeight wt
  C := (1 + 1 / (2 : ℝ) ^ κ) ^ s
  X_nonneg := fun x _ ω => (P.estimator_theorem hP hwt κ hinv hs).2.2.1 x ω
  w_nonneg := fun x _ => Finset.prod_nonneg (fun i _ => by cases x i <;> simp [hwt])
  mean := (P.estimator_theorem hP hwt κ hinv hs).1
  mix := fun x hx => by
    have h := (P.estimator_theorem hP hwt κ hinv hs).2.1 x hx
    have e := (P.estimator_theorem hP hwt κ hinv hs).2.2.2.1
    simpa [← e, Program.Zacc] using h

/-- **FPRAS** (note §§1, 5): with `K = 2^κ ≥ 32 s/ε²`, the median of `n ≥ log₂(1/δ)` independent
runs of the estimator is within relative error `ε` of `Z` with probability at least `1 - δ`. -/
theorem fpras_filtered (hP : P.WF) {wt : Pos → Sym → ℝ} (hwt : ∀ i a, 0 ≤ wt i a)
    {r : G} {ℓ : V →ₗ[F] W} (hinv : P.ParseInv hP r ℓ) (s : ℕ)
    (hs : ∀ τ ∈ P.parses hP r, τ.size ≤ s) {ε δ : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (κ : ℕ) (hκ : 32 * s / ε ^ 2 ≤ (2 : ℝ) ^ κ) (hδ : 0 < δ) (n : ℕ)
    (hn : Real.logb 2 (1 / δ) ≤ n) :
    Pr (fun ω : Fin n → P.Tape hP =>
      ¬ ((1 - ε) * P.Zacc hP wt r ℓ ≤ median (fun i => P.estZ hP wt κ r ℓ (ω i)) ∧
        median (fun i => P.estZ hP wt κ r ℓ (ω i)) ≤ (1 + ε) * P.Zacc hP wt r ℓ)) ≤ δ := by
  have hC := K_choice s hε hε2 (by positivity) hκ
  have := (P.momentEstimator hP hwt κ hinv s hs).fpras_delta hε hC hδ n hn
  have eZ : (P.momentEstimator hP hwt κ hinv s hs).Z = P.Zacc hP wt r ℓ := rfl
  have eZh : ∀ ω, (P.momentEstimator hP hwt κ hinv s hs).Zhat ω = P.estZ hP wt κ r ℓ ω :=
    fun ω => ((P.estimator_theorem hP hwt κ hinv hs).2.2.2.1 ω).symm
  simpa only [eZ, eZh] using this

/-- **Direct sampler** (note §5): at positive `Z`, choosing a root record of one list proportionally
to its mass returns each accepted word `x` with probability `q x ≥ w(x)/(C Z)`, and the total
variation distance to the normalized weights is at most `s/K`. -/
theorem sampler_filtered (hP : P.WF) {wt : Pos → Sym → ℝ} (hwt : ∀ i a, 0 ≤ wt i a) (κ : ℕ)
    {r : G} {ℓ : V →ₗ[F] W} (hinv : P.ParseInv hP r ℓ) (s : ℕ)
    (hs : ∀ τ ∈ P.parses hP r, τ.size ≤ s) (hZ : 0 < P.Zacc hP wt r ℓ) :
    (∀ x ∈ P.acc hP r ℓ, wordWeight wt x / ((1 + 1 / (2 : ℝ) ^ κ) ^ s * P.Zacc hP wt r ℓ) ≤
      Ex (fun ω => P.estX hP wt κ r x ω / P.estZ hP wt κ r ℓ ω)) ∧
    ∑ x ∈ P.acc hP r ℓ, max 0 (wordWeight wt x / P.Zacc hP wt r ℓ -
      Ex (fun ω => P.estX hP wt κ r x ω / P.estZ hP wt κ r ℓ ω)) ≤ s / (2 : ℝ) ^ κ := by
  set E := P.momentEstimator hP hwt κ hinv s hs
  have eZh : ∀ ω, E.Zhat ω = P.estZ hP wt κ r ℓ ω :=
    fun ω => ((P.estimator_theorem hP hwt κ hinv hs).2.2.2.1 ω).symm
  have eq : ∀ x, E.q x = Ex (fun ω => P.estX hP wt κ r x ω / P.estZ hP wt κ r ℓ ω) := by
    intro x; simp only [MomentEstimator.q, eZh]; rfl
  refine ⟨fun x hx => ?_, ?_⟩
  · have := E.q_lower hZ hx; rw [eq] at this; exact this
  · have := E.tv_le_s_div_K hZ s (K := (2 : ℝ) ^ κ) (by positivity) rfl
    simp only [eq] at this
    exact this

/-- **Pointwise sampler** (note §5, second paragraph): with `K = 2^κ ≥ s` (so `C ≤ 3`), pooling
`t` independent lists and selecting by one uniform dyadic grid point of mesh `2^{-j} ≤ (ε/16) p_*`
on the ordered intervals of pooled masses (accepted words enumerated by `e`), every accepted word
`x` with `w(x)/Z ≥ p_*` is returned with probability within relative error `ε` of `w(x)/Z`,
provided `t ≥ 1 + 32/ε` and `t exp(-(t-1)(ε/16)²/6) ≤ (ε/16) p_*` (see `t_choice` for an explicit
polynomial `t`, and `pstar_bound` for `p_* = 2^{-3N²}`). -/
theorem pointwise_sampler_filtered (hP : P.WF) {wt : Pos → Sym → ℝ} (hwt : ∀ i a, 0 ≤ wt i a)
    (κ : ℕ) {r : G} {ℓ : V →ₗ[F] W} (hinv : P.ParseInv hP r ℓ) (s : ℕ)
    (hs : ∀ τ ∈ P.parses hP r, τ.size ≤ s) (hκ : (s : ℝ) ≤ (2 : ℝ) ^ κ)
    (hZ : 0 < P.Zacc hP wt r ℓ)
    (e : ℕ → Pos → Option Sym) (m : ℕ) (he : Set.InjOn e (Finset.range m : Set ℕ))
    (hacc : P.acc hP r ℓ = (Finset.range m).image e) {i : ℕ} (hi : i < m)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) {pstar : ℝ}
    (hp : pstar ≤ wordWeight wt (e i) / P.Zacc hP wt r ℓ) {t : ℕ}
    (ht1 : 1 + 2 / (ε / 16) ≤ (t : ℝ))
    (ht2 : (t : ℝ) * Real.exp (-(((t : ℝ) - 1) * (ε / 16) ^ 2 / 6)) ≤ (ε / 16) * pstar)
    {j : ℕ} (hj : (1 / 2 : ℝ) ^ j ≤ (ε / 16) * pstar) :
    let E := P.momentEstimator hP hwt κ hinv s hs
    (1 - ε) * (wordWeight wt (e i) / P.Zacc hP wt r ℓ) ≤
        Ex (fun ω : Fin t → P.Tape hP => roundProb (E.poolDist e m ω) j i) ∧
      Ex (fun ω : Fin t → P.Tape hP => roundProb (E.poolDist e m ω) j i) ≤
        (1 + ε) * (wordWeight wt (e i) / P.Zacc hP wt r ℓ) := by
  intro E
  have hC3 : E.C ≤ 3 := C_le_three s (by positivity) hκ
  exact E.pointwise_sampler_rounded hZ hC3 e m he hacc hi hε0 hε hp ht1 ht2 hj

end Concrete

end Program

end FilteredWords
