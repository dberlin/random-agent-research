module

public import Thm6S_Forms
public import Thm6_Tail

/-!
# Theorem 6, products: the space `E` and the good rows

Paper: "Directions left by the probes". Coordinates: the direction space `T`
is `Vec p`, a row is a vector `w r ∈ Vec p` (its restriction to `T`), the
space `E` is the image of an injective matrix `A : Vec d → Vec p`, and the
restriction of a row to `E` is `w r ᵥ* A`.

* `dir_small`: if the row law has small Fourier coefficients on `T`, any
  injective `A` keeps them small (all rows good).
* `dir_large`: from Fourier coefficients `≤ β` on `T` only, a maximal family of
  disjoint groups of `ρ` rows independent on `T` and a random `A` (Hoeffding)
  give good rows of mass `≥ 1 - 2^(ρ-1)/2^p - β` with Fourier coefficients
  `≤ γ` on `E`.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

namespace Thm6S

open Finset Matrix Module
open scoped Classical

noncomputable section

variable {p d : ℕ}

theorem dot_vecMul (c : Vec d) (v : Vec p) (A : Matrix (Fin p) (Fin d) (ZMod 2)) :
    c ⬝ᵥ (v ᵥ* A) = v ⬝ᵥ (A *ᵥ c) := by
  rw [dotProduct_comm, dotProduct_mulVec]

/-- Small Fourier coefficients survive an injective change of coordinates. -/
theorem fs_comp {ι : Type*} [Fintype ι] (w : ι → Vec p) {γ : ℝ} (hw : FS w γ)
    (A : Matrix (Fin p) (Fin d) (ZMod 2)) (hA : Function.Injective A.mulVec) :
    FS (fun i => w i ᵥ* A) γ := by
  intro c hc
  have hAc : A *ᵥ c ≠ 0 := by
    intro h
    exact hc (hA (h.trans (mulVec_zero A).symm))
  have := hw (A *ᵥ c) hAc
  simp only [dot_vecMul]
  simpa only [dotProduct_comm] using this

/-- An injective `d × p` coordinate matrix when `d ≤ p`. -/
def inclMat (hdp : d ≤ p) : Matrix (Fin p) (Fin d) (ZMod 2) :=
  fun i j => if i = Fin.castLE hdp j then 1 else 0

theorem inclMat_injective (hdp : d ≤ p) : Function.Injective (inclMat hdp).mulVec := by
  intro c c' h
  funext j
  have e : ∀ c : Vec d, (inclMat hdp *ᵥ c) (Fin.castLE hdp j) = c j := by
    intro c
    simp only [mulVec, dotProduct, inclMat]
    rw [sum_eq_single j]
    · simp
    · intro j' _ hj'
      have : Fin.castLE hdp j ≠ Fin.castLE hdp j' := fun h => hj' (Fin.castLE_injective hdp h).symm
      simp [this]
    · simp
  rw [← e c, ← e c', h]

/-- **All rows good** (`m ≤ M^0.55`). -/
theorem dir_small {ι : Type*} [Fintype ι] (w : ι → Vec p) {γ : ℝ} (hw : FS w γ) (hdp : d ≤ p) :
    ∃ A : Matrix (Fin p) (Fin d) (ZMod 2), Function.Injective A.mulVec ∧
      FS (fun i => w i ᵥ* A) γ :=
  ⟨inclMat hdp, inclMat_injective hdp, fs_comp w hw _ (inclMat_injective hdp)⟩

/-! ### Uniform push-forward -/

theorem card_fiber_eq {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Fintype V] [DecidableEq W]
    (f : V →+ W) (x : W) (v₀ : V) (hv₀ : f v₀ = x) :
    (univ.filter fun v => f v = x).card = (univ.filter fun v => f v = 0).card := by
  refine card_bij' (fun v _ => v - v₀) (fun v _ => v + v₀) ?_ ?_ ?_ ?_
  · intro v hv
    simp only [mem_filter, mem_univ, true_and] at hv ⊢
    rw [map_sub, hv, hv₀, sub_self]
  · intro v hv
    simp only [mem_filter, mem_univ, true_and] at hv ⊢
    rw [map_add, hv, hv₀, zero_add]
  · intro v _; simp
  · intro v _; simp

/-- For a surjective additive map the preimage of `X` has the uniform size. -/
theorem card_preimage_surj {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Fintype V] [Fintype W]
    [DecidableEq W] (f : V →+ W) (hf : Function.Surjective f) (X : Finset W) :
    (univ.filter fun v => f v ∈ X).card * Fintype.card W = Fintype.card V * X.card := by
  set K := (univ.filter fun v => f v = 0).card with hK
  have hfib : ∀ x, (univ.filter fun v => f v = x).card = K := by
    intro x
    obtain ⟨v₀, hv₀⟩ := hf x
    exact card_fiber_eq f x v₀ hv₀
  have h1 : (univ.filter fun v => f v ∈ X).card = X.card * K := by
    rw [card_eq_sum_card_fiberwise (s := univ.filter fun v => f v ∈ X) (f := f) (t := X)
      (fun v hv => (mem_filter.mp hv).2)]
    rw [sum_congr rfl fun x hx => ?_, sum_const, smul_eq_mul]
    rw [← hfib x]
    congr 1
    ext v
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨h ▸ hx, h⟩
  have h2 : Fintype.card V = Fintype.card W * K := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := f) (t := univ) (fun v _ => mem_univ _)]
    rw [sum_congr rfl fun x _ => ?_, sum_const, smul_eq_mul, card_univ]
    rw [← hfib x]
  rw [h1, h2]
  ring

/-! ### Hoeffding for fair signs -/

theorem expect_sgn : Finset.expect univ (fun ω : ZMod 2 => sgn ω) = 0 := by
  rw [Finset.expect_eq_sum_div_card, sum_zmod2]
  simp [sgn_zero, sgn_one]

/-- Two-sided Hoeffding for `ρ` fair signs. -/
theorem hoeff_sgn (ρ : ℕ) (hρ : 0 < ρ) (γ : ℝ) (hγ : 0 ≤ γ) :
    ((univ.filter fun s : Fin ρ → ZMod 2 => γ * ρ ≤ |∑ j, sgn (s j)|).card : ℝ) ≤
      2 ^ ρ * (2 * Real.exp (-(γ ^ 2 * ρ / 2))) := by
  have hs : 0 ≤ γ * ρ := by positivity
  have hg : ∀ (i : Fin ρ) (ω : ZMod 2), |sgn ω| ≤ 1 := fun _ ω => (abs_sgn ω).le
  have hu := Thm6.hoeffding_count (fun (_ : Fin ρ) ω => sgn ω) hg hs
  have hl := Thm6.hoeffding_count_lower (fun (_ : Fin ρ) ω => sgn ω) hg hs
  simp only [expect_sgn, sum_const_zero, zero_add, zero_sub] at hu hl
  have hcard : (Fintype.card (Fin ρ → ZMod 2) : ℝ) = 2 ^ ρ := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; push_cast; ring
  have hexp : -((γ * ρ) ^ 2) / (2 * Fintype.card (Fin ρ)) = -(γ ^ 2 * ρ / 2) := by
    rw [Fintype.card_fin]
    have : (ρ : ℝ) ≠ 0 := by exact_mod_cast hρ.ne'
    field_simp
  rw [hcard, hexp] at hu hl
  have hsub : (univ.filter fun s : Fin ρ → ZMod 2 => γ * ρ ≤ |∑ j, sgn (s j)|) ⊆
      (univ.filter fun s : Fin ρ → ZMod 2 => γ * ρ ≤ ∑ j, sgn (s j)) ∪
        (univ.filter fun s : Fin ρ → ZMod 2 => ∑ j, sgn (s j) ≤ -(γ * ρ)) := by
    intro s hs'
    simp only [mem_filter, mem_univ, true_and, mem_union] at hs' ⊢
    rcases le_abs'.mp hs' with h | h
    · right; linarith
    · left; exact h
  calc ((univ.filter fun s : Fin ρ → ZMod 2 => γ * ρ ≤ |∑ j, sgn (s j)|).card : ℝ)
      ≤ (((univ.filter fun s : Fin ρ → ZMod 2 => γ * ρ ≤ ∑ j, sgn (s j)) ∪
          (univ.filter fun s : Fin ρ → ZMod 2 => ∑ j, sgn (s j) ≤ -(γ * ρ))).card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ ((univ.filter fun s : Fin ρ → ZMod 2 => γ * ρ ≤ ∑ j, sgn (s j)).card : ℝ) +
          (univ.filter fun s : Fin ρ → ZMod 2 => ∑ j, sgn (s j) ≤ -(γ * ρ)).card := by
        exact_mod_cast card_union_le _ _
    _ ≤ 2 ^ ρ * Real.exp (-(γ ^ 2 * ρ / 2)) + 2 ^ ρ * Real.exp (-(γ ^ 2 * ρ / 2)) :=
        add_le_add hu hl
    _ = 2 ^ ρ * (2 * Real.exp (-(γ ^ 2 * ρ / 2))) := by ring

/-! ### Families of independent groups -/

section Groups

variable {Λ : Type} [Fintype Λ]

/-- Disjoint groups of `ρ` rows, each independent on `T`. -/
def GoodFam (w : Λ → Vec p) (ρ t : ℕ) (F : Fin t → Fin ρ → Λ) : Prop :=
  Function.Injective (fun q : Fin t × Fin ρ => F q.1 q.2) ∧
    ∀ i, LinearIndependent (ZMod 2) (fun j => w (F i j))

/-- The rows of a family. -/
def famSet {ρ t : ℕ} (F : Fin t → Fin ρ → Λ) : Finset Λ :=
  univ.image fun q : Fin t × Fin ρ => F q.1 q.2

/-- The span of the rows outside a family. -/
def remSpan (w : Λ → Vec p) {ρ t : ℕ} (F : Fin t → Fin ρ → Λ) : Submodule (ZMod 2) (Vec p) :=
  Submodule.span (ZMod 2) (Set.range fun r : ((univ \ famSet F : Finset Λ) : Set Λ) => w r)

theorem goodFam_le (w : Λ → Vec p) {ρ t : ℕ} {F : Fin t → Fin ρ → Λ} (hF : GoodFam w ρ t F) :
    t * ρ ≤ Fintype.card Λ := by
  have := Fintype.card_le_of_injective _ hF.1
  simpa [Fintype.card_prod, Fintype.card_fin] using this

/-- **A maximal family**: the rows outside span less than `ρ` dimensions. -/
theorem exists_maxFam (w : Λ → Vec p) (ρ : ℕ) (hρ : 0 < ρ) :
    ∃ t, ∃ F : Fin t → Fin ρ → Λ, GoodFam w ρ t F ∧ finrank (ZMod 2) (remSpan w F) < ρ := by
  set P : ℕ → Prop := fun t => ∃ F : Fin t → Fin ρ → Λ, GoodFam w ρ t F with hP
  have hP0 : P 0 := ⟨fun i => i.elim0, fun q => q.1.elim0, fun i => i.elim0⟩
  set t₀ := Nat.findGreatest P (Fintype.card Λ) with ht₀
  obtain ⟨F, hF⟩ : P t₀ := Nat.findGreatest_spec (Nat.zero_le _) hP0
  refine ⟨t₀, F, hF, ?_⟩
  by_contra hle
  push Not at hle
  -- independent rows outside the family
  set rem : Finset Λ := univ \ famSet F with hrem
  set v : ((rem : Finset Λ) : Set Λ) → Vec p := fun r => w r with hv
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' (ZMod 2) v
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : ρ ≤ Fintype.card κ := by
    have h1 := finrank_span_eq_card hli
    rw [hsp] at h1
    have h2 : remSpan w F = Submodule.span (ZMod 2) (Set.range v) := rfl
    rw [h2, h1] at hle
    exact hle
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin ρ) (β := κ)
    (by rw [Fintype.card_fin]; exact hcard)
  set g : Fin ρ → Λ := fun j => (a (e j) : Λ) with hg
  have hgrem : ∀ j, g j ∈ rem := fun j => (a (e j)).2
  have hginj : Function.Injective g := by
    intro j j' h
    exact e.injective (ha (Subtype.ext h))
  have hgli : LinearIndependent (ZMod 2) (fun j => w (g j)) := hli.comp e e.injective
  set F' : Fin (t₀ + 1) → Fin ρ → Λ := Fin.snoc (α := fun _ => Fin ρ → Λ) F g with hF'
  have hF'c : ∀ i : Fin t₀, F' i.castSucc = F i := fun i => by simp [hF']
  have hF'l : F' (Fin.last t₀) = g := by simp [hF']
  have hmemF : ∀ i j, F i j ∈ famSet F := fun i j => mem_image.mpr ⟨(i, j), mem_univ _, rfl⟩
  have hgF : ∀ j i j', g j ≠ F i j' := by
    intro j i j' h
    have := hgrem j
    rw [hrem, mem_sdiff, h] at this
    exact this.2 (hmemF i j')
  have hP1 : P (t₀ + 1) := by
    refine ⟨F', ?_, ?_⟩
    · rintro ⟨i, j⟩ ⟨i', j'⟩ h
      simp only at h
      induction i using Fin.lastCases with
      | last =>
        induction i' using Fin.lastCases with
        | last =>
          rw [hF'l] at h
          rw [hginj h]
        | cast i' =>
          rw [hF'l, hF'c] at h
          exact absurd h (hgF j i' j')
      | cast i =>
        induction i' using Fin.lastCases with
        | last =>
          rw [hF'l, hF'c] at h
          exact absurd h.symm (hgF j' i j)
        | cast i' =>
          rw [hF'c, hF'c] at h
          have := hF.1 (a₁ := (i, j)) (a₂ := (i', j')) h
          simp only [Prod.mk.injEq] at this
          rw [this.1, this.2]
    · intro i
      induction i using Fin.lastCases with
      | last => rw [hF'l]; exact hgli
      | cast i => rw [hF'c]; exact hF.2 i
  have hle1 : t₀ + 1 ≤ Fintype.card Λ := by
    obtain ⟨F₁, hF₁⟩ := hP1
    have := goodFam_le w hF₁
    nlinarith
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self t₀) hle1 hP1

end Groups

/-! ### The random coordinate matrix -/

section Large

variable {Λ : Type} [Fintype Λ] [Nonempty Λ]

/-- The map `A ↦ (w_j · A c)_j` of a group. -/
def grpMap (c : Vec d) {ρ : ℕ} (u : Fin ρ → Vec p) :
    Matrix (Fin p) (Fin d) (ZMod 2) →+ (Fin ρ → ZMod 2) where
  toFun A j := u j ⬝ᵥ (A *ᵥ c)
  map_zero' := by funext j; simp
  map_add' A A' := by funext j; simp [add_mulVec, dotProduct_add]

theorem grpMap_surj (c : Vec d) (hc : c ≠ 0) {ρ : ℕ} (u : Fin ρ → Vec p)
    (hu : LinearIndependent (ZMod 2) u) : Function.Surjective (grpMap c u) := by
  -- `A ↦ A c` is onto
  obtain ⟨a, ha⟩ : ∃ a, c a ≠ 0 := by
    by_contra h; push Not at h; exact hc (funext h)
  have ha1 : c a = 1 := (zmod2_cases (c a)).resolve_left ha
  have hAc : ∀ x : Vec p, ∃ A : Matrix (Fin p) (Fin d) (ZMod 2), A *ᵥ c = x := by
    intro x
    refine ⟨fun i j => if j = a then x i else 0, ?_⟩
    funext i
    simp only [mulVec, dotProduct]
    rw [sum_eq_single a]
    · simp [ha1]
    · intro j _ hj; simp [hj]
    · simp
  -- `x ↦ (u_j · x)_j` is onto
  set L : Vec p →ₗ[ZMod 2] (Fin ρ → ZMod 2) :=
    { toFun := fun x j => u j ⬝ᵥ x
      map_add' := fun x y => by funext j; simp [dotProduct_add]
      map_smul' := fun s x => by funext j; simp [dotProduct_smul] } with hL
  have hLs : Function.Surjective L := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    have hlt : finrank (ZMod 2) (LinearMap.range L) < ρ := by
      have := Submodule.finrank_lt hne
      simpa [Module.finrank_fin_fun] using this
    have h1 := finrank_orth (LinearMap.range L)
    have hne' : orth (LinearMap.range L) ≠ ⊥ := by
      intro h
      rw [h, finrank_bot, zero_add] at h1
      have h2 : ρ ≤ finrank (ZMod 2) (LinearMap.range L) := by simpa using h1
      exact absurd hlt (not_lt.mpr h2)
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne'
    rw [mem_orth] at hy
    have hz : ∑ j, y j • u j = 0 := by
      funext i
      have := hy (L (Pi.single i 1)) (LinearMap.mem_range_self L _)
      simp only [hL, LinearMap.coe_mk, AddHom.coe_mk, dotProduct_single, mul_one] at this
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← this]
      rfl
    have := Fintype.linearIndependent_iff.mp hu y hz
    exact hy0 (funext this)
  intro y
  obtain ⟨x, hx⟩ := hLs y
  obtain ⟨A, hA⟩ := hAc x
  refine ⟨A, ?_⟩
  funext j
  have := congrFun hx j
  simp only [grpMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hA]
  exact this

/-- **Good rows and a random `E`** (`m > M^0.55`). -/
theorem dir_large (w : Λ → Vec p) {β : ℝ} (hw : FS w β) (hβ : 0 ≤ β) (ρ : ℕ) (hρ : 0 < ρ)
    (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hrem : (2 : ℝ) ^ (ρ - 1) / 2 ^ p + β < 1)
    (hhoef : (2 : ℝ) ^ d * Fintype.card Λ * (2 * Real.exp (-(γ ^ 2 * ρ / 2))) < 1) :
    ∃ A : Matrix (Fin p) (Fin d) (ZMod 2), Function.Injective A.mulVec ∧
      ∃ G : Finset Λ, G.Nonempty ∧
        (Fintype.card Λ : ℝ) - G.card ≤ ((2 : ℝ) ^ (ρ - 1) / 2 ^ p + β) * Fintype.card Λ ∧
        FS (fun g : G => w g ᵥ* A) γ := by
  obtain ⟨t, F, hF, hrk⟩ := exists_maxFam w ρ hρ
  set G := famSet F with hG
  set U := remSpan w F with hU
  have hΛ : (0 : ℝ) < Fintype.card Λ := by exact_mod_cast Fintype.card_pos
  -- the remainder
  have hremG : ((univ \ G).card : ℝ) ≤ ((2 : ℝ) ^ (ρ - 1) / 2 ^ p + β) * Fintype.card Λ := by
    have hsub : univ \ G ⊆ univ.filter fun r => w r ∈ U := by
      intro r hr
      simp only [mem_filter, mem_univ, true_and]
      exact Submodule.subset_span ⟨⟨r, hr⟩, rfl⟩
    have hm := mass_le w hw hβ U
    have hpow : (2 : ℝ) ^ finrank (ZMod 2) U ≤ 2 ^ (ρ - 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    unfold avg at hm
    rw [div_le_iff₀ hΛ] at hm
    have hs : (∑ r, if w r ∈ U then (1 : ℝ) else 0) = (univ.filter fun r => w r ∈ U).card := by
      rw [sum_boole]
    rw [hs] at hm
    calc ((univ \ G).card : ℝ) ≤ (univ.filter fun r => w r ∈ U).card := by
          exact_mod_cast card_le_card hsub
      _ ≤ (2 ^ finrank (ZMod 2) U / 2 ^ p + β) * Fintype.card Λ := hm
      _ ≤ ((2 : ℝ) ^ (ρ - 1) / 2 ^ p + β) * Fintype.card Λ := by
          gcongr
  have hGne : G.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h
    rw [h, sdiff_empty, card_univ] at hremG
    nlinarith
  have ht : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · exfalso
      subst h0
      obtain ⟨g, hg⟩ := hGne
      obtain ⟨q, -, -⟩ := mem_image.mp hg
      exact q.1.elim0
    · exact h0
  -- bad matrices
  set Bad : Finset (Matrix (Fin p) (Fin d) (ZMod 2)) := univ.filter fun A =>
    ∃ c : Vec d, c ≠ 0 ∧ ∃ i : Fin t, γ * ρ ≤ |∑ j, sgn (w (F i j) ⬝ᵥ (A *ᵥ c))| with hBad
  set X : Finset (Fin ρ → ZMod 2) := univ.filter fun s => γ * ρ ≤ |∑ j, sgn (s j)| with hX
  have hX' := hoeff_sgn ρ hρ γ hγ0.le
  set nM := Fintype.card (Matrix (Fin p) (Fin d) (ZMod 2)) with hnM
  have hone : ∀ c : Vec d, c ≠ 0 → ∀ i : Fin t,
      ((univ.filter fun A : Matrix (Fin p) (Fin d) (ZMod 2) =>
        γ * ρ ≤ |∑ j, sgn (w (F i j) ⬝ᵥ (A *ᵥ c))|).card : ℝ) ≤
        nM * (2 * Real.exp (-(γ ^ 2 * ρ / 2))) := by
    intro c hc i
    have h := card_preimage_surj (grpMap c fun j => w (F i j))
      (grpMap_surj c hc _ (hF.2 i)) X
    have e : (univ.filter fun A : Matrix (Fin p) (Fin d) (ZMod 2) =>
        γ * ρ ≤ |∑ j, sgn (w (F i j) ⬝ᵥ (A *ᵥ c))|) =
        univ.filter fun A => grpMap c (fun j => w (F i j)) A ∈ X := by
      ext A
      simp [hX, grpMap]
    rw [e]
    have hc2 : (Fintype.card (Fin ρ → ZMod 2) : ℝ) = 2 ^ ρ := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; push_cast; ring
    have h' : ((univ.filter fun A => grpMap c (fun j => w (F i j)) A ∈ X).card : ℝ) * 2 ^ ρ =
        nM * X.card := by
      rw [← hc2]; exact_mod_cast h
    have h2 : (0 : ℝ) < 2 ^ ρ := by positivity
    have hnM0 : (0 : ℝ) ≤ nM := Nat.cast_nonneg _
    rw [← mul_le_mul_iff_left₀ h2, h']
    calc (nM : ℝ) * X.card ≤ nM * (2 ^ ρ * (2 * Real.exp (-(γ ^ 2 * ρ / 2)))) :=
          mul_le_mul_of_nonneg_left hX' hnM0
      _ = nM * (2 * Real.exp (-(γ ^ 2 * ρ / 2))) * 2 ^ ρ := by ring
  have hBadc : (Bad.card : ℝ) < nM := by
    have hsub : Bad ⊆ (univ.filter fun c : Vec d => c ≠ 0).biUnion fun c =>
        univ.biUnion fun i : Fin t => univ.filter fun A : Matrix (Fin p) (Fin d) (ZMod 2) =>
          γ * ρ ≤ |∑ j, sgn (w (F i j) ⬝ᵥ (A *ᵥ c))| := by
      intro A hA
      obtain ⟨c, hc, i, hi⟩ := (mem_filter.mp hA).2
      simp only [mem_biUnion, mem_filter, mem_univ, true_and]
      exact ⟨c, hc, i, hi⟩
    have htΛ : (t : ℝ) ≤ Fintype.card Λ := by
      have := goodFam_le w hF
      have : t ≤ Fintype.card Λ := le_trans (Nat.le_mul_of_pos_right t hρ) this
      exact_mod_cast this
    have hE : 0 ≤ 2 * Real.exp (-(γ ^ 2 * ρ / 2)) := by positivity
    have hnM1 : (0 : ℝ) < nM := by exact_mod_cast Fintype.card_pos
    have hnat : Bad.card ≤ ∑ c ∈ univ.filter fun c : Vec d => c ≠ 0, ∑ i : Fin t,
        (univ.filter fun A : Matrix (Fin p) (Fin d) (ZMod 2) =>
          γ * ρ ≤ |∑ j, sgn (w (F i j) ⬝ᵥ (A *ᵥ c))|).card :=
      (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun c _ => card_biUnion_le))
    calc (Bad.card : ℝ)
        ≤ ∑ c ∈ univ.filter fun c : Vec d => c ≠ 0, ∑ i : Fin t,
            ((univ.filter fun A : Matrix (Fin p) (Fin d) (ZMod 2) =>
              γ * ρ ≤ |∑ j, sgn (w (F i j) ⬝ᵥ (A *ᵥ c))|).card : ℝ) := by
          exact_mod_cast hnat
      _ ≤ ∑ _c ∈ univ.filter fun c : Vec d => c ≠ 0, ∑ _i : Fin t,
            (nM : ℝ) * (2 * Real.exp (-(γ ^ 2 * ρ / 2))) :=
          sum_le_sum fun c hc => sum_le_sum fun i _ => hone c (mem_filter.mp hc).2 i
      _ ≤ (2 : ℝ) ^ d * Fintype.card Λ * (nM * (2 * Real.exp (-(γ ^ 2 * ρ / 2)))) := by
          rw [sum_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
          have hc : ((univ.filter fun c : Vec d => c ≠ 0).card : ℝ) ≤ 2 ^ d := by
            have : (univ.filter fun c : Vec d => c ≠ 0).card ≤ 2 ^ d := by
              refine (card_le_univ _).trans (le_of_eq ?_)
              simp [ZMod.card]
            exact_mod_cast this
          have h0 : 0 ≤ (nM : ℝ) * (2 * Real.exp (-(γ ^ 2 * ρ / 2))) := by positivity
          calc ((univ.filter fun c : Vec d => c ≠ 0).card : ℝ) *
                ((t : ℝ) * (nM * (2 * Real.exp (-(γ ^ 2 * ρ / 2)))))
              ≤ 2 ^ d * ((Fintype.card Λ : ℝ) * (nM * (2 * Real.exp (-(γ ^ 2 * ρ / 2))))) := by
                gcongr
            _ = _ := by ring
      _ = nM * ((2 : ℝ) ^ d * Fintype.card Λ * (2 * Real.exp (-(γ ^ 2 * ρ / 2)))) := by ring
      _ < nM * 1 := mul_lt_mul_of_pos_left hhoef hnM1
      _ = nM := mul_one _
  obtain ⟨A, hA⟩ : ∃ A, A ∉ Bad := by
    by_contra h
    push Not at h
    have : Bad = univ := eq_univ_of_forall h
    rw [this, card_univ] at hBadc
    exact lt_irrefl _ hBadc
  have hgood : ∀ c : Vec d, c ≠ 0 → ∀ i : Fin t, |∑ j, sgn (w (F i j) ⬝ᵥ (A *ᵥ c))| < γ * ρ := by
    intro c hc i
    by_contra h
    push Not at h
    exact hA (mem_filter.mpr ⟨mem_univ _, c, hc, i, h⟩)
  have hinjF := hF.1
  have hGcard : G.card = t * ρ := by
    rw [hG, famSet, card_image_of_injective _ hinjF, card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  have hremG' : (Fintype.card Λ : ℝ) - G.card ≤
      ((2 : ℝ) ^ (ρ - 1) / 2 ^ p + β) * Fintype.card Λ := by
    rw [card_univ_sdiff, Nat.cast_sub (card_le_univ G)] at hremG
    exact hremG
  refine ⟨A, ?_, G, hGne, hremG', ?_⟩
  · intro c₁ c₂ h
    by_contra hne
    have hc : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hne
    have h0 : A *ᵥ (c₁ - c₂) = 0 := by rw [mulVec_sub, h, sub_self]
    have := hgood (c₁ - c₂) hc ⟨0, ht⟩
    simp only [h0, dotProduct_zero, sgn_zero, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at this
    rw [abs_of_nonneg (Nat.cast_nonneg _)] at this
    have hρ' : (0 : ℝ) < ρ := by exact_mod_cast hρ
    nlinarith
  · intro c hc
    unfold avg
    rw [Fintype.card_coe, hGcard]
    have hsum : (∑ g : G, sgn (c ⬝ᵥ (w g ᵥ* A))) =
        ∑ q : Fin t × Fin ρ, sgn (w (F q.1 q.2) ⬝ᵥ (A *ᵥ c)) := by
      rw [sum_coe_sort G (fun g => sgn (c ⬝ᵥ (w g ᵥ* A))), hG, famSet,
        sum_image (fun q _ q' _ h => hinjF h)]
      simp only [dot_vecMul]
    rw [hsum, Fintype.sum_prod_type]
    have htρ : (0 : ℝ) < ((t * ρ : ℕ) : ℝ) := by
      have : 0 < t * ρ := Nat.mul_pos ht hρ
      exact_mod_cast this
    rw [abs_div, abs_of_pos htρ, div_le_iff₀ htρ]
    calc |∑ i : Fin t, ∑ j : Fin ρ, sgn (w (F i j) ⬝ᵥ (A *ᵥ c))|
        ≤ ∑ i : Fin t, |∑ j : Fin ρ, sgn (w (F i j) ⬝ᵥ (A *ᵥ c))| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin t, γ * ρ := sum_le_sum fun i _ => (hgood c hc i).le
      _ = γ * ((t * ρ : ℕ) : ℝ) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

end Large

end

end Thm6S

end SelectiveLookup
