module

public import Thm6S_Forms

/-!
# Theorem 6, products: leading coefficients and anticoncentration

Paper: "Leading coefficients". Coordinates on `E` are `F₂^d`; an entry with
factors `μ_j ∈ F₂^d` (restrictions of its rows to `E`) contributes to the
`k`-th derivative the form `h ↦ ∑_σ ∏_j μ_j · h_{σ j}`.

* `gcs_poly`: Gowers–Cauchy–Schwarz for `f(c) = ∑_{i ∈ Act} ∏_j (α_ij + μ_ij · c)`:
  `|E_c (-1)^f|^(2^k) ≤ bias_unif (Zf μ Act)`, independently of the `α`.
* `piC μ s = ∑_σ ∏_j μ_j(e_s(σ j))`: value of the form at the sorted basis
  tuple of a `k`-subset `s`; `Ac c μ = c · piC μ` is multilinear in `μ` and
  `c ↦ Ac c` is injective (`Ac_single`).
* `anti_main`: counting over all choices `sel` of rows, with the event split
  by the exact set of good active entries and Fourier inversion on
  `F₂^(k-subsets)`.
* `dyadic`: `∑_c |bias_ν (Ac c)|^g ≤ 2^(2 K L + 2)` from the first count.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

namespace Thm6S

open Finset Matrix
open scoped Classical

noncomputable section

variable {d : ℕ}

/-! ### Multilinearity -/

theorem isML_prod {k : ℕ} (φ : Fin k → Vec d →+ ZMod 2) :
    IsML (fun h : Fin k → Vec d => ∏ l, φ l (h l)) := by
  intro h l u v
  simp only
  rw [Fintype.prod_eq_mul_prod_compl l, Fintype.prod_eq_mul_prod_compl l
      (fun j => φ j (Function.update h l u j)),
    Fintype.prod_eq_mul_prod_compl l (fun j => φ j (Function.update h l v j))]
  simp only [Function.update_self]
  have e : ∀ x : Vec d, ∏ j ∈ ({l}ᶜ : Finset (Fin k)), φ j (Function.update h l x j) =
      ∏ j ∈ ({l}ᶜ : Finset (Fin k)), φ j (h j) := by
    intro x
    refine prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (by simpa using hj)]
  rw [e, e, e, map_add, add_mul]

theorem isML_sum {k : ℕ} {ι : Type*} (s : Finset ι) (A : ι → Form d k) (hA : ∀ i ∈ s, IsML (A i)) :
    IsML (fun h => ∑ i ∈ s, A i h) := by
  intro h l u v
  simp only
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i hi => hA i hi h l u v

theorem isML_const_mul {k : ℕ} (a : ZMod 2) {A : Form d k} (hA : IsML A) :
    IsML (fun h => a * A h) := by
  intro h l u v
  simp only
  rw [hA h l u v, mul_add]

/-- `c ↦ v · c` as an additive map. -/
def dotAdd (v : Vec d) : Vec d →+ ZMod 2 where
  toFun c := v ⬝ᵥ c
  map_zero' := dotProduct_zero v
  map_add' a b := dotProduct_add v a b

/-! ### The derivative form -/

/-- The `k`-th derivative form `h ↦ ∑_{i ∈ Act} ∑_σ ∏_j μ_ij · h_{σ j}`. -/
def Zf {k w' : ℕ} (μ : Fin w' → Fin k → Vec d) (Act : Finset (Fin w')) : Form d k :=
  fun h => ∑ i ∈ Act, ∑ σ : Equiv.Perm (Fin k), ∏ j, (μ i j ⬝ᵥ h (σ j))

theorem isML_Zf {k w' : ℕ} (μ : Fin w' → Fin k → Vec d) (Act : Finset (Fin w')) :
    IsML (Zf μ Act) := by
  unfold Zf
  refine isML_sum _ _ fun i _ => isML_sum _ _ fun σ _ => ?_
  have e : (fun h : Fin k → Vec d => ∏ j, (μ i j ⬝ᵥ h (σ j))) =
      fun h => ∏ l, dotAdd (μ i (σ.symm l)) (h l) := by
    funext h
    rw [← Equiv.prod_comp σ (fun l => dotAdd (μ i (σ.symm l)) (h l))]
    simp [dotAdd]
  rw [e]
  exact isML_prod _

/-- **Gowers–Cauchy–Schwarz for the restricted polynomial.** -/
theorem gcs_poly {k' w' : ℕ} (α : Fin w' → Fin (k' + 1) → ZMod 2)
    (μ : Fin w' → Fin (k' + 1) → Vec d) (Act : Finset (Fin w')) :
    |avg fun c : Vec d => sgn (∑ i ∈ Act, ∏ j, (α i j + μ i j ⬝ᵥ c))| ^ (2 ^ (k' + 1)) ≤
      bias (fun v : Vec d => v) (Zf μ Act) := by
  refine (gcs k' _).trans (le_of_eq ?_)
  unfold bias
  refine avg_congr fun h => ?_
  have hc : ∀ c : Vec d, dk (k' + 1) (fun z => ∑ i ∈ Act, ∏ j, (α i j + μ i j ⬝ᵥ z)) h c =
      Zf μ Act h := by
    intro c
    rw [dk_sum]
    unfold Zf
    refine sum_congr rfl fun i _ => ?_
    have := dk_prod_affine (k' + 1) (α i) (fun j => dotAdd (μ i j)) h c
    simpa [dotAdd] using this
  simp only [hc]
  exact avg_const _

/-! ### Coordinates on `k`-subsets -/

/-- The `k`-subsets of `Fin d`. -/
abbrev KSub (d k : ℕ) := {s : Finset (Fin d) // s.card = k}

/-- The increasing enumeration of a `k`-subset. -/
def emb {k : ℕ} (s : KSub d k) : Fin k → Fin d := fun j => s.1.orderEmbOfFin s.2 j

theorem emb_injective {k : ℕ} (s : KSub d k) : Function.Injective (emb s) :=
  (s.1.orderEmbOfFin s.2).injective

theorem emb_perm_eq {k : ℕ} (s s' : KSub d k) (σ : Equiv.Perm (Fin k))
    (h : ∀ j, emb s (σ j) = emb s' j) : s = s' ∧ σ = 1 := by
  have hsub : s'.1 ⊆ s.1 := by
    intro x hx
    have : x ∈ Set.range (s'.1.orderEmbOfFin s'.2) := by
      rw [Finset.range_orderEmbOfFin]; exact hx
    obtain ⟨j, rfl⟩ := this
    have := h j
    unfold emb at this
    rw [← this]
    exact Finset.orderEmbOfFin_mem _ _ _
  have hss : s = s' := Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [s.2, s'.2])).symm
  subst hss
  refine ⟨rfl, ?_⟩
  ext j
  exact congrArg Fin.val (emb_injective s (h j))

/-- The value at the sorted basis tuple of `s` of the form of the factors `μ`. -/
def piC {k : ℕ} (μ : Fin k → Vec d) : KSub d k → ZMod 2 :=
  fun s => ∑ σ : Equiv.Perm (Fin k), ∏ j, μ j (emb s (σ j))

/-- The character `c` applied to the contribution of factors `μ`. -/
def Ac {k : ℕ} (c : KSub d k → ZMod 2) : Form d k := fun μ => c ⬝ᵥ piC μ

theorem isML_Ac {k : ℕ} (c : KSub d k → ZMod 2) : IsML (Ac c) := by
  have e : Ac c = fun μ => ∑ s, c s * ∑ σ : Equiv.Perm (Fin k),
      ∏ j, Pi.evalAddMonoidHom (fun _ : Fin d => ZMod 2) (emb s (σ j)) (μ j) := by
    funext μ
    rfl
  rw [e]
  exact isML_sum _ _ fun s _ => isML_const_mul _ (isML_sum _ _ fun σ _ => isML_prod _)

theorem Ac_single {k : ℕ} (c : KSub d k → ZMod 2) (s' : KSub d k) :
    Ac c (fun j => Pi.single (emb s' j) 1) = c s' := by
  have hpi : ∀ s, piC (fun j => (Pi.single (emb s' j) 1 : Vec d)) s = if s = s' then 1 else 0 := by
    intro s
    unfold piC
    have e : ∀ σ : Equiv.Perm (Fin k), (∏ j, (Pi.single (emb s' j) 1 : Vec d) (emb s (σ j))) =
        if ∀ j, emb s (σ j) = emb s' j then 1 else 0 := by
      intro σ
      by_cases h : ∀ j, emb s (σ j) = emb s' j
      · rw [ite_eq_left h]
        exact prod_eq_one fun j _ => by
          rw [Pi.single_apply, ite_eq_left (h j)]
      · rw [ite_eq_right h]
        push Not at h
        obtain ⟨j, hj⟩ := h
        exact prod_eq_zero (mem_univ j) (by
          rw [Pi.single_apply, ite_eq_right hj])
    simp only [e]
    by_cases hs : s = s'
    · subst hs
      simp only [↓reduceIte]
      have e2 : ∀ σ : Equiv.Perm (Fin k), (∀ j, emb s (σ j) = emb s j) ↔ σ = 1 := by
        intro σ
        constructor
        · intro h; exact (emb_perm_eq s s σ h).2
        · rintro rfl j; rfl
      simp only [e2]
      rw [sum_ite_eq' univ (1 : Equiv.Perm (Fin k)) (fun _ => (1 : ZMod 2))]
      simp
    · simp only [hs, ↓reduceIte]
      refine sum_eq_zero fun σ _ => ?_
      have : ¬ ∀ j, emb s (σ j) = emb s' j := fun h => hs (emb_perm_eq s s' σ h).1
      simp only [this, ↓reduceIte]
  unfold Ac dotProduct
  simp only [hpi, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq' univ s' c]
  simp

theorem Ac_injective {k : ℕ} : Function.Injective (Ac : (KSub d k → ZMod 2) → Form d k) := by
  intro c c' h
  funext s
  rw [← Ac_single c s, ← Ac_single c' s, h]

theorem Zf_coord {k w' : ℕ} (μ : Fin w' → Fin k → Vec d) (Act : Finset (Fin w')) (s : KSub d k) :
    Zf μ Act (fun j => Pi.single (emb s j) 1) = (∑ i ∈ Act, piC (μ i)) s := by
  unfold Zf piC
  rw [Finset.sum_apply]
  refine sum_congr rfl fun i _ => sum_congr rfl fun σ _ => prod_congr rfl fun j _ => ?_
  rw [dotProduct_single, mul_one]

/-! ### Fourier inversion on `F₂^κ` -/

theorem sum_sgn_dot {κ : Type*} [Fintype κ] [DecidableEq κ] (v : κ → ZMod 2) :
    (∑ c : κ → ZMod 2, sgn (c ⬝ᵥ v)) = if v = 0 then (2 : ℝ) ^ Fintype.card κ else 0 := by
  split_ifs with hv
  · subst hv
    simp only [dotProduct_zero, sgn_zero, sum_const, card_univ, Fintype.card_fun, ZMod.card,
      nsmul_eq_mul, mul_one]
    push_cast; ring
  · obtain ⟨a, ha⟩ : ∃ a, v a ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext h)
    have ha1 : v a = 1 := (zmod2_cases (v a)).resolve_left ha
    set e : κ → ZMod 2 := Pi.single a 1 with he
    have h1 : (∑ c : κ → ZMod 2, sgn ((c + e) ⬝ᵥ v)) = ∑ c : κ → ZMod 2, sgn (c ⬝ᵥ v) :=
      Fintype.sum_equiv (Equiv.addRight e) _ _ (fun c => by simp only [Equiv.coe_addRight])
    have h2 : ∀ c : κ → ZMod 2, sgn ((c + e) ⬝ᵥ v) = -sgn (c ⬝ᵥ v) := by
      intro c
      rw [add_dotProduct, he, single_dotProduct, ha1, mul_one, sgn_add, sgn_one, mul_neg_one]
    simp only [h2, sum_neg_distrib] at h1
    linarith

/-- **Fourier inversion** for a count restricted to an event. -/
theorem count_le_fourier {Ω κ : Type*} [Fintype Ω] [Fintype κ] [DecidableEq κ] (E : Ω → Prop)
    (X : Ω → κ → ZMod 2) (z : κ → ZMod 2) :
    ((univ.filter fun ω => E ω ∧ X ω = z).card : ℝ) ≤
      (∑ c : κ → ZMod 2, |∑ ω, (if E ω then (1 : ℝ) else 0) * sgn (c ⬝ᵥ X ω)|) /
        2 ^ Fintype.card κ := by
  have hpos : (0 : ℝ) < 2 ^ Fintype.card κ := by positivity
  rw [le_div_iff₀ hpos]
  have hind : ∀ ω, (if E ω ∧ X ω = z then (1 : ℝ) else 0) * 2 ^ Fintype.card κ =
      (if E ω then (1 : ℝ) else 0) * ∑ c : κ → ZMod 2, sgn (c ⬝ᵥ X ω) * sgn (c ⬝ᵥ z) := by
    intro ω
    have : (∑ c : κ → ZMod 2, sgn (c ⬝ᵥ X ω) * sgn (c ⬝ᵥ z)) =
        if X ω + z = 0 then (2 : ℝ) ^ Fintype.card κ else 0 := by
      rw [← sum_sgn_dot]
      refine sum_congr rfl fun c _ => ?_
      rw [dotProduct_add, sgn_add]
    rw [this]
    have hxz : X ω + z = 0 ↔ X ω = z := by
      constructor
      · intro h
        have := congrArg (· + z) h
        simp only [zero_add, add_assoc] at this
        rwa [show z + z = 0 from funext fun a => CharTwo.add_self_eq_zero (z a), add_zero] at this
      · intro h; rw [h]; exact funext fun a => CharTwo.add_self_eq_zero (z a)
    have hzz : z + z = 0 := funext fun a => CharTwo.add_self_eq_zero (z a)
    by_cases hE : E ω <;> by_cases hX : X ω = z <;> simp [hE, hX, hxz, hzz]
  rw [card_filter]
  push_cast
  rw [sum_mul]
  simp only [hind]
  simp only [mul_sum]
  rw [Finset.sum_comm]
  refine sum_le_sum fun c _ => ?_
  have : (∑ ω, (if E ω then (1 : ℝ) else 0) * (sgn (c ⬝ᵥ X ω) * sgn (c ⬝ᵥ z))) =
      (∑ ω, (if E ω then (1 : ℝ) else 0) * sgn (c ⬝ᵥ X ω)) * sgn (c ⬝ᵥ z) := by
    rw [sum_mul]; refine sum_congr rfl fun ω _ => by ring
  rw [this]
  calc (∑ ω, (if E ω then (1 : ℝ) else 0) * sgn (c ⬝ᵥ X ω)) * sgn (c ⬝ᵥ z)
      ≤ |(∑ ω, (if E ω then (1 : ℝ) else 0) * sgn (c ⬝ᵥ X ω)) * sgn (c ⬝ᵥ z)| := le_abs_self _
    _ = |∑ ω, (if E ω then (1 : ℝ) else 0) * sgn (c ⬝ᵥ X ω)| := by rw [abs_mul, abs_sgn, mul_one]

/-! ### Counting over the choices of rows -/

section Sample

variable {k w' : ℕ} {Λ : Type} [Fintype Λ]

/-- All factors of an entry are good rows. -/
def goodR (G : Finset Λ) (μ : Fin k → Λ) : Prop := ∀ j, μ j ∈ G

/-- The coordinates of the derivative form of a choice `sel`. -/
def Wc (lt : Λ → Vec d) (Act : Finset (Fin w')) (sel : Fin w' → Fin k → Λ) : KSub d k → ZMod 2 :=
  ∑ i ∈ Act, piC (fun j => lt (sel i j))

/-- The set of good active entries is exactly `Γ`. -/
def evG (G : Finset Λ) (Act Γ : Finset (Fin w')) (sel : Fin w' → Fin k → Λ) : Prop :=
  ∀ i ∈ Act, (goodR G (sel i) ↔ i ∈ Γ)

/-- The law of the restricted good rows. -/
def nu (lt : Λ → Vec d) (G : Finset Λ) : G → Vec d := fun g => lt g

theorem sum_goodR (lt : Λ → Vec d) (G : Finset Λ) (f : (Fin k → Vec d) → ℝ) :
    (∑ μ : Fin k → Λ, if goodR G μ then f (fun j => lt (μ j)) else 0) =
      ∑ i : Fin k → G, f (fun j => nu lt G (i j)) := by
  rw [← sum_filter]
  refine sum_bij' (fun μ hμ => fun j => ⟨μ j, (mem_filter.mp hμ).2 j⟩)
    (fun i _ => fun j => (i j : Λ)) ?_ ?_ ?_ ?_ ?_
  · intros; exact mem_univ _
  · intro i _; exact mem_filter.mpr ⟨mem_univ _, fun j => (i j).2⟩
  · intros; rfl
  · intros; rfl
  · intros; rfl

theorem card_goodR (G : Finset Λ) :
    (∑ μ : Fin k → Λ, if goodR G μ then (1 : ℝ) else 0) = (G.card : ℝ) ^ k := by
  have := sum_goodR (k := k) (fun _ => (0 : Vec 0)) G (fun _ => 1)
  rw [this, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  simp

theorem prod_three (Γ Act : Finset (Fin w')) (hΓ : Γ ⊆ Act) (a b e : ℝ) :
    (∏ i, (if i ∈ Γ then a else if i ∈ Act then b else e)) =
      a ^ Γ.card * b ^ (Act.card - Γ.card) * e ^ (w' - Act.card) := by
  rw [prod_ite, prod_const, prod_ite, prod_const, prod_const, filter_mem_eq_inter, univ_inter,
    mul_assoc]
  congr 2
  · congr 1
    rw [← card_sdiff_of_subset hΓ]
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_sdiff]
    tauto
  · congr 1
    have hc := card_compl Act
    rw [Fintype.card_fin] at hc
    rw [← hc]
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_compl]
    exact ⟨fun h => h.2, fun h => ⟨fun h' => h (hΓ h'), h⟩⟩

/-- **Factorization over entries** of the signed count of an exact good set. -/
theorem abs_sum_ev_le (lt : Λ → Vec d) (G : Finset Λ) (Act Γ : Finset (Fin w')) (hΓ : Γ ⊆ Act)
    (c : KSub d k → ZMod 2) :
    |∑ sel : Fin w' → Fin k → Λ, (if evG G Act Γ sel then (1 : ℝ) else 0) *
        sgn (c ⬝ᵥ Wc lt Act sel)| ≤
      ((G.card : ℝ) ^ k * |bias (nu lt G) (Ac c)|) ^ Γ.card *
        ((Fintype.card Λ : ℝ) ^ k - (G.card : ℝ) ^ k) ^ (Act.card - Γ.card) *
        ((Fintype.card Λ : ℝ) ^ k) ^ (w' - Act.card) := by
  set H : Fin w' → (Fin k → Λ) → ℝ := fun i μ =>
    if i ∈ Act then (if (goodR G μ ↔ i ∈ Γ) then sgn (Ac c (fun j => lt (μ j))) else 0) else 1
    with hH
  have hpt : ∀ sel : Fin w' → Fin k → Λ, (if evG G Act Γ sel then (1 : ℝ) else 0) *
      sgn (c ⬝ᵥ Wc lt Act sel) = ∏ i, H i (sel i) := by
    intro sel
    have e1 : (if evG G Act Γ sel then (1 : ℝ) else 0) =
        ∏ i ∈ Act, (if (goodR G (sel i) ↔ i ∈ Γ) then (1 : ℝ) else 0) := by
      by_cases h : evG G Act Γ sel
      · simp only [h, ↓reduceIte]
        exact (prod_eq_one fun i hi => by simp only [h i hi, ↓reduceIte]).symm
      · simp only [h, ↓reduceIte]
        obtain ⟨i, hi, hn⟩ : ∃ i ∈ Act, ¬ (goodR G (sel i) ↔ i ∈ Γ) := by
          by_contra hc
          exact h fun i hi => by_contra fun hn => hc ⟨i, hi, hn⟩
        exact (prod_eq_zero hi (by simp only [hn, ↓reduceIte])).symm
    have e2 : sgn (c ⬝ᵥ Wc lt Act sel) = ∏ i ∈ Act, sgn (Ac c (fun j => lt (sel i j))) := by
      unfold Wc
      rw [dotProduct_sum, sgn_sum]
      rfl
    rw [e1, e2, ← prod_mul_distrib, ← prod_subset (subset_univ Act)
      (fun i _ hi => by simp only [hH, hi, ↓reduceIte])]
    refine prod_congr rfl fun i hi => ?_
    simp only [hH, hi, ↓reduceIte]
    split_ifs <;> simp
  simp only [hpt]
  rw [← Fintype.prod_sum H]
  rw [abs_prod]
  have hb : ∀ i, |∑ μ, H i μ| ≤ (if i ∈ Γ then (G.card : ℝ) ^ k * |bias (nu lt G) (Ac c)| else
      if i ∈ Act then (Fintype.card Λ : ℝ) ^ k - (G.card : ℝ) ^ k else (Fintype.card Λ : ℝ) ^ k) := by
    intro i
    by_cases hiΓ : i ∈ Γ
    · have hiA : i ∈ Act := hΓ hiΓ
      simp only [hiΓ, ↓reduceIte, hH, hiA, iff_true]
      rw [sum_goodR lt G (fun μ => sgn (Ac c μ))]
      unfold bias avg
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
      have hGk : (0 : ℝ) ≤ (G.card : ℝ) ^ k := by positivity
      rcases eq_or_lt_of_le hGk with h0 | hpos
      · rw [← h0]
        have : (Fintype.card (Fin k → G)) = 0 := by
          rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]; exact_mod_cast h0.symm
        rw [Finset.univ_eq_empty_iff.mpr (Fintype.card_eq_zero_iff.mp this)]
        simp
      · push_cast
        rw [abs_div, abs_of_pos hpos, mul_div_cancel₀ _ hpos.ne']
    · by_cases hiA : i ∈ Act
      · simp only [hiΓ, ↓reduceIte, hH, hiA, iff_false]
        refine (abs_sum_le_sum_abs _ _).trans ?_
        have : ∀ μ : Fin k → Λ, |if ¬goodR G μ then sgn (Ac c fun j => lt (μ j)) else 0| =
            1 - (if goodR G μ then (1 : ℝ) else 0) := by
          intro μ
          by_cases hg : goodR G μ <;> simp [hg, abs_sgn]
        simp only [this, sum_sub_distrib, card_goodR, sum_const, card_univ, Fintype.card_fun,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
        push_cast
        rfl
      · simp only [hiΓ, ↓reduceIte, hH, hiA, sum_const, card_univ, Fintype.card_fun,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
        push_cast
        rw [abs_of_nonneg (by positivity)]
  calc ∏ i, |∑ μ, H i μ|
      ≤ ∏ i, (if i ∈ Γ then (G.card : ℝ) ^ k * |bias (nu lt G) (Ac c)| else
          if i ∈ Act then (Fintype.card Λ : ℝ) ^ k - (G.card : ℝ) ^ k
          else (Fintype.card Λ : ℝ) ^ k) :=
        prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => hb i)
    _ = _ := prod_three Γ Act hΓ _ _ _

omit [Fintype Λ] in
/-- Each choice has exactly one set of good active entries. -/
theorem evG_iff (G : Finset Λ) (Act Γ : Finset (Fin w')) (hΓ : Γ ⊆ Act)
    (sel : Fin w' → Fin k → Λ) :
    evG G Act Γ sel ↔ Act.filter (fun i => goodR G (sel i)) = Γ := by
  constructor
  · intro h
    ext i
    simp only [mem_filter]
    constructor
    · rintro ⟨hi, hg⟩; exact (h i hi).mp hg
    · intro hi; exact ⟨hΓ hi, (h i (hΓ hi)).mpr hi⟩
  · intro h i hi
    rw [← h]
    simp [hi]

/-- **Anticoncentration count** for one direction space and one table
difference. `q = 1 - (|G|/|Λ|)^k` is the probability that an entry is not good. -/
theorem anti_main (lt : Λ → Vec d) (G : Finset Λ) (hG : G.Nonempty) (Act : Finset (Fin w'))
    (P : Finset (KSub d k → ZMod 2)) (Sb : ℝ)
    (hS : ∀ g : ℕ, Act.card ≤ 2 * g → (∑ c : KSub d k → ZMod 2, |bias (nu lt G) (Ac c)| ^ g) ≤ Sb) :
    ((univ.filter fun sel : Fin w' → Fin k → Λ => Wc lt Act sel ∈ P).card : ℝ) ≤
      (Fintype.card Λ : ℝ) ^ (k * w') *
        (2 ^ Act.card * (1 - ((G.card : ℝ) / Fintype.card Λ) ^ k) ^ (Act.card / 2) +
          P.card / 2 ^ Fintype.card (KSub d k) * Sb) := by
  set L : ℝ := (Fintype.card Λ : ℝ) ^ k with hL
  set a : ℝ := (G.card : ℝ) ^ k with ha
  have hΛpos : (0 : ℝ) < Fintype.card Λ := by
    obtain ⟨g, -⟩ := hG
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨g⟩
  have hGle : (G.card : ℝ) ≤ Fintype.card Λ := by exact_mod_cast card_le_univ G
  have haL : a ≤ L := pow_le_pow_left₀ (Nat.cast_nonneg _) hGle k
  have ha0 : 0 ≤ a := by positivity
  have hLpos : 0 < L := by positivity
  set q : ℝ := 1 - ((G.card : ℝ) / Fintype.card Λ) ^ k with hq
  have hqL : L - a = L * q := by
    rw [hq, div_pow, mul_sub, mul_one, mul_div_cancel₀ _ hLpos.ne']
  have hq0 : 0 ≤ q := by
    rw [hq, sub_nonneg]
    exact pow_le_one₀ (by positivity) (div_le_one_of_le₀ hGle hΛpos.le)
  have hq1 : q ≤ 1 := by
    rw [hq]; have : (0 : ℝ) ≤ ((G.card : ℝ) / Fintype.card Λ) ^ k := by positivity
    linarith
  set NΓ : Finset (Fin w') → ℝ := fun Γ =>
    a ^ Γ.card * (L - a) ^ (Act.card - Γ.card) * L ^ (w' - Act.card) with hNΓ
  -- signed and plain counts of exact good sets
  have hcountΓ : ∀ Γ ⊆ Act, ((univ.filter fun sel : Fin w' → Fin k → Λ =>
      evG G Act Γ sel).card : ℝ) ≤ NΓ Γ := by
    intro Γ hΓ
    have := abs_sum_ev_le lt G Act Γ hΓ (0 : KSub d k → ZMod 2)
    have hb1 : |bias (nu lt G) (Ac (0 : KSub d k → ZMod 2))| ≤ 1 := abs_bias_le_one _ _
    simp only [zero_dotProduct, sgn_zero, mul_one] at this
    rw [card_filter]
    push_cast
    refine (le_abs_self _).trans (this.trans ?_)
    simp only [hNΓ]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ ?_) ?_
    · exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
    · exact pow_nonneg (by linarith) _
    · positivity
  have hfourΓ : ∀ Γ ⊆ Act, ∀ z, ((univ.filter fun sel : Fin w' → Fin k → Λ =>
      evG G Act Γ sel ∧ Wc lt Act sel = z).card : ℝ) ≤
        (∑ c : KSub d k → ZMod 2, |bias (nu lt G) (Ac c)| ^ Γ.card) /
          2 ^ Fintype.card (KSub d k) * NΓ Γ := by
    intro Γ hΓ z
    refine (count_le_fourier (Ω := Fin w' → Fin k → Λ) (fun sel => evG G Act Γ sel)
      (Wc lt Act) z).trans ?_
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [sum_mul]
    refine sum_le_sum fun c _ => ?_
    have h2 := abs_sum_ev_le lt G Act Γ hΓ c
    refine h2.trans (le_of_eq ?_)
    simp only [hNΓ]
    rw [mul_pow]
    ring
  -- partition by the exact good set
  have hpart : ((univ.filter fun sel : Fin w' → Fin k → Λ => Wc lt Act sel ∈ P).card : ℝ) =
      ∑ Γ ∈ Act.powerset, ((univ.filter fun sel : Fin w' → Fin k → Λ =>
        evG G Act Γ sel ∧ Wc lt Act sel ∈ P).card : ℝ) := by
    rw [card_eq_sum_card_fiberwise (f := fun sel => Act.filter fun i => goodR G (sel i))
      (t := Act.powerset) (fun sel _ => mem_powerset.mpr (filter_subset _ _))]
    push_cast
    refine sum_congr rfl fun Γ hΓ => ?_
    congr 2
    ext sel
    simp only [mem_filter, mem_univ, true_and]
    rw [evG_iff G Act Γ (mem_powerset.mp hΓ)]
    tauto
  have hsumN : ∑ Γ ∈ Act.powerset, NΓ Γ = L ^ w' := by
    simp only [hNΓ]
    rw [← sum_mul, sum_pow_mul_eq_add_pow, add_sub_cancel, ← pow_add,
      Nat.add_sub_cancel' (by simpa using card_le_univ Act)]
  have hsmall : ∑ Γ ∈ Act.powerset.filter (fun Γ => 2 * Γ.card < Act.card), NΓ Γ ≤
      L ^ w' * (2 ^ Act.card * q ^ (Act.card / 2)) := by
    have hterm : ∀ Γ ∈ Act.powerset.filter (fun Γ => 2 * Γ.card < Act.card),
        NΓ Γ ≤ L ^ w' * q ^ (Act.card / 2) := by
      intro Γ hΓ
      have hc := (mem_filter.mp hΓ).2
      have hsub := mem_powerset.mp (mem_filter.mp hΓ).1
      have hle : Γ.card ≤ Act.card := card_le_card hsub
      simp only [hNΓ]
      rw [hqL]
      have hw : Γ.card + (Act.card - Γ.card) + (w' - Act.card) = w' := by
        have := card_le_univ Act
        rw [Fintype.card_fin] at this
        omega
      calc a ^ Γ.card * (L * q) ^ (Act.card - Γ.card) * L ^ (w' - Act.card)
          ≤ L ^ Γ.card * (L * q) ^ (Act.card - Γ.card) * L ^ (w' - Act.card) := by
            gcongr
        _ = L ^ (Γ.card + (Act.card - Γ.card) + (w' - Act.card)) * q ^ (Act.card - Γ.card) := by
            rw [mul_pow, pow_add, pow_add]; ring
        _ = L ^ w' * q ^ (Act.card - Γ.card) := by rw [hw]
        _ ≤ L ^ w' * q ^ (Act.card / 2) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0 hq1 (by omega)) (by positivity)
    calc ∑ Γ ∈ Act.powerset.filter (fun Γ => 2 * Γ.card < Act.card), NΓ Γ
        ≤ ∑ _Γ ∈ Act.powerset.filter (fun Γ => 2 * Γ.card < Act.card),
            L ^ w' * q ^ (Act.card / 2) := sum_le_sum hterm
      _ ≤ ∑ _Γ ∈ Act.powerset, L ^ w' * q ^ (Act.card / 2) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ = L ^ w' * (2 ^ Act.card * q ^ (Act.card / 2)) := by
          rw [sum_const, card_powerset, nsmul_eq_mul]; push_cast; ring
  have hNnn : ∀ Γ ∈ Act.powerset, 0 ≤ NΓ Γ := by
    intro Γ _
    simp only [hNΓ, hqL]
    have : 0 ≤ L * q := mul_nonneg hLpos.le hq0
    positivity
  have hSnn : 0 ≤ Sb := by
    have := hS Act.card (by omega)
    exact le_trans (sum_nonneg fun c _ => by positivity) this
  rw [hpart, ← sum_filter_add_sum_filter_not Act.powerset (fun Γ => 2 * Γ.card < Act.card)]
  have hbig : ∑ Γ ∈ Act.powerset.filter (fun Γ => ¬ 2 * Γ.card < Act.card),
      ((univ.filter fun sel : Fin w' → Fin k → Λ =>
        evG G Act Γ sel ∧ Wc lt Act sel ∈ P).card : ℝ) ≤
      P.card / 2 ^ Fintype.card (KSub d k) * Sb * L ^ w' := by
    calc ∑ Γ ∈ Act.powerset.filter (fun Γ => ¬ 2 * Γ.card < Act.card),
          ((univ.filter fun sel : Fin w' → Fin k → Λ =>
            evG G Act Γ sel ∧ Wc lt Act sel ∈ P).card : ℝ)
        ≤ ∑ Γ ∈ Act.powerset.filter (fun Γ => ¬ 2 * Γ.card < Act.card),
            P.card / 2 ^ Fintype.card (KSub d k) * Sb * NΓ Γ := by
          refine sum_le_sum fun Γ hΓ => ?_
          have hsub := mem_powerset.mp (mem_filter.mp hΓ).1
          have hc : Act.card ≤ 2 * Γ.card := by have := (mem_filter.mp hΓ).2; omega
          calc ((univ.filter fun sel : Fin w' → Fin k → Λ =>
                evG G Act Γ sel ∧ Wc lt Act sel ∈ P).card : ℝ)
              ≤ ∑ z ∈ P, ((univ.filter fun sel : Fin w' → Fin k → Λ =>
                  evG G Act Γ sel ∧ Wc lt Act sel = z).card : ℝ) := by
                have : (univ.filter fun sel : Fin w' → Fin k → Λ =>
                    evG G Act Γ sel ∧ Wc lt Act sel ∈ P) =
                    P.biUnion fun z => univ.filter fun sel : Fin w' → Fin k → Λ =>
                      evG G Act Γ sel ∧ Wc lt Act sel = z := by
                  ext sel; simp only [mem_filter, mem_univ, true_and, mem_biUnion]
                  constructor
                  · rintro ⟨h1, h2⟩; exact ⟨_, h2, h1, rfl⟩
                  · rintro ⟨z, hz, h1, rfl⟩; exact ⟨h1, hz⟩
                rw [this]
                exact_mod_cast card_biUnion_le
            _ ≤ ∑ _z ∈ P, (∑ c : KSub d k → ZMod 2, |bias (nu lt G) (Ac c)| ^ Γ.card) /
                  2 ^ Fintype.card (KSub d k) * NΓ Γ := sum_le_sum fun z _ => hfourΓ Γ hsub z
            _ ≤ ∑ _z ∈ P, Sb / 2 ^ Fintype.card (KSub d k) * NΓ Γ := by
                refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_right (hS _ hc) (by positivity))
                  (hNnn Γ (mem_powerset.mpr hsub))
            _ = P.card / 2 ^ Fintype.card (KSub d k) * Sb * NΓ Γ := by
                rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ Γ ∈ Act.powerset, P.card / 2 ^ Fintype.card (KSub d k) * Sb * NΓ Γ :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun Γ hΓ _ =>
            mul_nonneg (by positivity) (hNnn Γ hΓ)
      _ = P.card / 2 ^ Fintype.card (KSub d k) * Sb * L ^ w' := by
          rw [← mul_sum, hsumN]
  have hsmall' : ∑ Γ ∈ Act.powerset.filter (fun Γ => 2 * Γ.card < Act.card),
      ((univ.filter fun sel : Fin w' → Fin k → Λ =>
        evG G Act Γ sel ∧ Wc lt Act sel ∈ P).card : ℝ) ≤
      L ^ w' * (2 ^ Act.card * q ^ (Act.card / 2)) := by
    refine le_trans (sum_le_sum fun Γ hΓ => ?_) hsmall
    have hsub := mem_powerset.mp (mem_filter.mp hΓ).1
    refine le_trans ?_ (hcountΓ Γ hsub)
    exact_mod_cast card_le_card (fun sel hs => by
      simp only [mem_filter, mem_univ, true_and] at hs ⊢; exact hs.1)
  have hLw : (Fintype.card Λ : ℝ) ^ (k * w') = L ^ w' := by rw [hL, pow_mul]
  rw [hLw]
  linarith

end Sample

/-! ### The dyadic sum -/

theorem pointwise_dyadic (β : ℝ) (hβ : |β| ≤ 1) (g R : ℕ) :
    |β| ^ g ≤ (1 / 2 ^ R) ^ g +
      ∑ j ∈ range R, (if 1 / 2 ^ (j + 1) ≤ |β| then (1 / 2 ^ j : ℝ) ^ g else 0) := by
  have hnn : 0 ≤ ∑ j ∈ range R, (if 1 / 2 ^ (j + 1) ≤ |β| then (1 / 2 ^ j : ℝ) ^ g else 0) :=
    sum_nonneg fun j _ => by split_ifs <;> positivity
  by_cases hsm : |β| ≤ 1 / 2 ^ R
  · have := pow_le_pow_left₀ (abs_nonneg β) hsm g
    linarith
  push Not at hsm
  have hex : ∃ j, 1 / 2 ^ (j + 1) ≤ |β| := by
    refine ⟨R, le_trans ?_ hsm.le⟩
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  set j0 := Nat.find hex with hj0
  have hj0P : 1 / 2 ^ (j0 + 1) ≤ |β| := Nat.find_spec hex
  have hj0R : j0 < R := by
    by_contra h
    push Not at h
    rcases R with _ | R
    · simp at hsm; linarith
    · have := Nat.find_min' hex (show 1 / 2 ^ (R + 1) ≤ |β| from hsm.le)
      omega
  have hup : |β| ≤ 1 / 2 ^ j0 := by
    rcases Nat.eq_zero_or_pos j0 with h0 | hpos
    · rw [h0]; simpa using hβ
    · have hmin := Nat.find_min hex (show j0 - 1 < j0 by omega)
      push Not at hmin
      rw [show j0 - 1 + 1 = j0 by omega] at hmin
      exact hmin.le
  have hterm : |β| ^ g ≤ (if 1 / 2 ^ (j0 + 1) ≤ |β| then (1 / 2 ^ j0 : ℝ) ^ g else 0) := by
    rw [ite_eq_left hj0P]
    exact pow_le_pow_left₀ (abs_nonneg β) hup g
  have := single_le_sum (f := fun j => if 1 / 2 ^ (j + 1) ≤ |β| then (1 / 2 ^ j : ℝ) ^ g else 0)
    (fun j _ => by split_ifs <;> positivity) (mem_range.mpr hj0R)
  have h0 : 0 ≤ (1 / 2 ^ R : ℝ) ^ g := by positivity
  linarith

/-- **The dyadic sum of the character biases.** -/
theorem dyadic {k' : ℕ} {ι : Type} [Fintype ι] [Nonempty ι] (ν : ι → Vec d) (γ : ℝ)
    (hν : FS ν γ) (hγ : 0 ≤ γ) (g R : ℕ)
    (hg : KK k' * (d + 1) ^ (k' + 1) + 1 ≤ g)
    (hR : Fintype.card (KSub d (k' + 2)) ≤ R * g) (hγR : γ * 2 ^ (R + (k' + 2)) ≤ 1) :
    (∑ c : KSub d (k' + 2) → ZMod 2, |bias ν (Ac c)| ^ g) ≤
      2 ^ (2 * KK k' * (d + 1) ^ (k' + 1) + 2) := by
  set L := (d + 1) ^ (k' + 1) with hL
  set n := Fintype.card (KSub d (k' + 2)) with hn
  have hcnt : ∀ j ∈ range R, ((univ.filter fun c : KSub d (k' + 2) → ZMod 2 =>
      1 / 2 ^ (j + 1) ≤ |bias ν (Ac c)|).card : ℝ) ≤ 2 ^ (KK k' * (j + 2) * L) := by
    intro j hj
    have hjR := mem_range.mp hj
    have hc := count1 (d := d) k' ν γ (j + 1) hν hγ (by
      calc γ * 2 ^ (j + 1 + (k' + 2)) ≤ γ * 2 ^ (R + (k' + 2)) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) hγ
        _ ≤ 1 := hγR)
    have hinj : (univ.filter fun c : KSub d (k' + 2) → ZMod 2 =>
        1 / 2 ^ (j + 1) ≤ |bias ν (Ac c)|).card ≤ (badSet (k' + 2) ν (1 / 2 ^ (j + 1))).card := by
      refine card_le_card_of_injOn Ac ?_ (fun c _ c' _ h => Ac_injective h)
      intro c hc
      exact mem_filter.mpr ⟨mem_univ _, isML_Ac c, (mem_filter.mp (mem_coe.mp hc)).2⟩
    have : (badSet (k' + 2) ν (1 / 2 ^ (j + 1))).card ≤ 2 ^ (KK k' * (j + 1 + 1) * L) := hc
    exact_mod_cast hinj.trans this
  have hpt := fun c : KSub d (k' + 2) → ZMod 2 =>
    pointwise_dyadic (bias ν (Ac c)) (abs_bias_le_one _ _) g R
  calc (∑ c : KSub d (k' + 2) → ZMod 2, |bias ν (Ac c)| ^ g)
      ≤ ∑ c : KSub d (k' + 2) → ZMod 2, ((1 / 2 ^ R) ^ g + ∑ j ∈ range R,
          (if 1 / 2 ^ (j + 1) ≤ |bias ν (Ac c)| then (1 / 2 ^ j : ℝ) ^ g else 0)) :=
        sum_le_sum fun c _ => hpt c
    _ = 2 ^ n * (1 / 2 ^ R) ^ g + ∑ j ∈ range R,
          ((univ.filter fun c : KSub d (k' + 2) → ZMod 2 =>
            1 / 2 ^ (j + 1) ≤ |bias ν (Ac c)|).card : ℝ) * (1 / 2 ^ j) ^ g := by
        rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul,
          Finset.sum_comm]
        congr 1
        · push_cast; ring
        · refine sum_congr rfl fun j _ => ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ 1 + ∑ j ∈ range R, (2 : ℝ) ^ (2 * KK k' * L) * (1 / 2) ^ j := by
        refine add_le_add ?_ (sum_le_sum fun j hj => ?_)
        · rw [div_pow, one_pow, ← pow_mul, mul_one_div, div_le_one (by positivity)]
          exact pow_le_pow_right₀ (by norm_num) hR
        · refine (mul_le_mul_of_nonneg_right (hcnt j hj) (by positivity)).trans ?_
          rw [div_pow, one_pow, ← pow_mul, div_pow, one_pow]
          rw [mul_one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), ← pow_add,
            ← pow_add]
          refine pow_le_pow_right₀ (by norm_num) ?_
          have : KK k' * (j + 2) * L + j ≤ 2 * KK k' * L + j * g := by
            have : KK k' * (j + 2) * L = 2 * KK k' * L + j * (KK k' * L) := by ring
            rw [this]
            have : j * (KK k' * L) + j ≤ j * g := by
              calc j * (KK k' * L) + j = j * (KK k' * L + 1) := by ring
                _ ≤ j * g := Nat.mul_le_mul_left _ hg
            omega
          linarith
    _ ≤ 1 + (2 : ℝ) ^ (2 * KK k' * L) * 2 := by
        rw [← mul_sum]
        refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) _
        exact sum_geometric_two_le R
    _ ≤ 2 ^ (2 * KK k' * L + 2) := by
        rw [pow_add]
        have : (1 : ℝ) ≤ 2 ^ (2 * KK k' * L) := one_le_pow₀ (by norm_num)
        nlinarith

end

end Thm6S

end SelectiveLookup
