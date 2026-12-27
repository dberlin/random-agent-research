module

public import AffineMem.EntRV
public import AffineMem.Stability2
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.BigOperators

/-! # The coefficient gadget of Theorem 4

A linear map `P` from `d + ℓ` field coordinates to `d`, over `F_{2^m}`, any `d` of whose columns are
independent (a Vandermonde matrix), written over `F_2`; and the entropy inequality
`∑_j H(Y_j) ≥ β H(PY) + (1+t) H(Y | X)`, `β = 1 - tℓ/d`. -/

@[expose] public section

namespace AffineMemory

open Finset Module

/-- `P` is determined by any `ℓ` coordinates together with its value: a word of the kernel vanishing at
`ℓ` coordinates is zero. -/
def IsMDS {d ℓ m : ℕ}
    (P : (Fin (d + ℓ) → Fin m → ZMod 2) →ₗ[ZMod 2] (Fin d → Fin m → ZMod 2)) : Prop :=
  ∀ y, P y = 0 → ∀ T : Finset (Fin (d + ℓ)), T.card = ℓ → (∀ j ∈ T, y j = 0) → y = 0

/-- Vandermonde matrices over `F_{2^m}` give such maps as soon as `2^m ≥ d + ℓ`. -/
theorem exists_MDS {d ℓ m : ℕ} (hm : m ≠ 0) (hq : d + ℓ ≤ 2 ^ m) :
    ∃ P : (Fin (d + ℓ) → Fin m → ZMod 2) →ₗ[ZMod 2] (Fin d → Fin m → ZMod 2), IsMDS P := by
  classical
  let F := GaloisField 2 m
  have hfin : Finite F := inferInstance
  have : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = 2 ^ m := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 m hm
  let φ : F ≃ₗ[ZMod 2] (Fin m → ZMod 2) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [GaloisField.finrank 2 hm]; simp)
  obtain ⟨α⟩ : Nonempty (Fin (d + ℓ) ↪ F) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, hcard]; exact hq)
  let P : (Fin (d + ℓ) → Fin m → ZMod 2) →ₗ[ZMod 2] (Fin d → Fin m → ZMod 2) :=
    { toFun := fun y e => φ (∑ j, α j ^ (e : ℕ) * φ.symm (y j))
      map_add' := by
        intro y y'
        funext e
        simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c y
        funext e
        simp only [Pi.smul_apply, map_smul, RingHom.id_apply, mul_smul_comm, ← Finset.smul_sum] }
  refine ⟨P, fun y hy T hT h0 => ?_⟩
  have hpow : ∀ e < d, ∑ j, α j ^ e * φ.symm (y j) = 0 := by
    intro e he
    have := congrFun hy ⟨e, he⟩
    exact φ.map_eq_zero_iff.1 this
  funext j0
  by_cases hj : j0 ∈ T
  · exact h0 j0 hj
  -- a polynomial of degree < d vanishing at the other free points
  let W : Finset (Fin (d + ℓ)) := (univ \ T).erase j0
  have hWc : W.card < d := by
    have h1 : (univ \ T).card = d := by
      rw [Finset.card_sdiff_of_subset (subset_univ _), hT, Finset.card_univ, Fintype.card_fin]
      omega
    have h2 : j0 ∈ univ \ T := by simp [hj]
    rw [Finset.card_erase_of_mem h2, h1]
    have : 0 < d := by rw [← h1]; exact Finset.card_pos.2 ⟨_, h2⟩
    omega
  let g : Polynomial F := ∏ j ∈ W, (Polynomial.X - Polynomial.C (α j))
  have hdeg : g.natDegree < d := by
    refine lt_of_le_of_lt (Polynomial.natDegree_prod_le W _) ?_
    simpa using hWc
  have hsum : ∑ j, g.eval (α j) * φ.symm (y j) = 0 := by
    have e1 : ∀ j, g.eval (α j) * φ.symm (y j) =
        ∑ e ∈ range d, g.coeff e * (α j ^ e * φ.symm (y j)) := by
      intro j
      rw [Polynomial.eval_eq_sum_range' hdeg, Finset.sum_mul]
      exact sum_congr rfl fun e _ => by ring
    simp only [e1]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun e he => ?_
    rw [← Finset.mul_sum, hpow e (mem_range.1 he), mul_zero]
  rw [Finset.sum_eq_single j0] at hsum
  · have hne : g.eval (α j0) ≠ 0 := by
      simp only [g, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C]
      refine Finset.prod_ne_zero_iff.2 fun j hj' => sub_ne_zero.2 fun h => ?_
      exact (Finset.ne_of_mem_erase hj') (α.injective h).symm
    have := (mul_eq_zero.1 hsum).resolve_left hne
    exact φ.symm.map_eq_zero_iff.1 this
  · intro j _ hne
    by_cases hjT : j ∈ T
    · rw [h0 j hjT, map_zero, mul_zero]
    · have : g.eval (α j) = 0 := by
        simp only [g, Polynomial.eval_prod]
        refine Finset.prod_eq_zero (i := j) (by simp [W, hne, hjT]) ?_
        simp
      rw [this, zero_mul]
  · intro h; exact absurd (mem_univ _) h

section Ent

variable {Ω 𝒳 𝒵 B : Type*} [Fintype Ω] [Fintype 𝒳] [Fintype 𝒵] [Fintype B]

/-- If on the support equal values of `g` force equal values of `f`, then `H(f) ≤ H(g)`. -/
theorem Hr_le_of_rel {A A' : Type*} [Fintype A] [Fintype A'] {R : Ω → ℝ} (hR : IsLaw R)
    (f : Ω → A) (g : Ω → A')
    (h : ∀ ω ω', R ω ≠ 0 → R ω' ≠ 0 → g ω = g ω' → f ω = f ω') : Hr R f ≤ Hr R g := by
  classical
  obtain ⟨ω0, _⟩ := exists_pos_of_isLaw hR
  refine Hr_le_of_det hR g f
    (fun a => if H : ∃ ω, R ω ≠ 0 ∧ g ω = a then f H.choose else f ω0) fun ω hω => ?_
  have H : ∃ ω', R ω' ≠ 0 ∧ g ω' = g ω := ⟨ω, hω, rfl⟩
  simp only [H, ↓reduceDIte]
  exact h _ _ hω H.choose_spec.1 H.choose_spec.2.symm

theorem Hr_eq_of_rel {A A' : Type*} [Fintype A] [Fintype A'] {R : Ω → ℝ} (hR : IsLaw R)
    (f : Ω → A) (g : Ω → A')
    (h : ∀ ω ω', R ω ≠ 0 → R ω' ≠ 0 → (g ω = g ω' ↔ f ω = f ω')) : Hr R f = Hr R g :=
  le_antisymm (Hr_le_of_rel hR f g fun ω ω' a b => (h ω ω' a b).1)
    (Hr_le_of_rel hR g f fun ω ω' a b => (h ω ω' a b).2)

/-- Conditional subadditivity. -/
theorem Hr_cond_pi_le {ι : Type*} [Fintype ι] [DecidableEq ι] {Y : ι → Type*}
    [∀ i, Fintype (Y i)] {R : Ω → ℝ} (hR : IsLaw R) (X : Ω → 𝒳) (f : ∀ i, Ω → Y i) :
    Hr R (fun ω => (X ω, fun i => f i ω)) - Hr R X ≤
      ∑ i, (Hr R (fun ω => (X ω, f i ω)) - Hr R X) := by
  unfold Hr
  simp only [ent_chain hR.nonneg X, add_sub_cancel_left]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Finset.mul_sum]
  rcases (pushLaw_nonneg X hR.nonneg x).eq_or_lt with h | h
  · rw [← h, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (Hr_pi_le (condOn_isLaw hR.nonneg X h) f) h.le

theorem Hr_label_le' {R : Ω → ℝ} (hR : IsLaw R) {n : ℕ} (f : Ω → Fin (2 ^ n)) : Hr R f ≤ n := by
  refine (Hr_le_logb_card hR f).trans (le_of_eq ?_)
  rw [Fintype.card_fin]; push_cast
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

/-- The gadget inequality `∑_j H(Y_j) ≥ β H(Z) + (1+t) H(Y | X)`. -/
theorem gadget_ineq {R : Ω → ℝ} (hR : IsLaw R) {d ℓ : ℕ} (hd : 0 < d) (hℓ : 0 < ℓ)
    (X : Ω → 𝒳) (Z : Ω → 𝒵) (Y : Fin (d + ℓ) → Ω → B)
    (hZX : ∀ ω ω', R ω ≠ 0 → R ω' ≠ 0 → X ω = X ω' → Z ω = Z ω')
    (hZY : ∀ ω ω', R ω ≠ 0 → R ω' ≠ 0 → (∀ j, Y j ω = Y j ω') → Z ω = Z ω')
    (hT : ∀ ω ω', R ω ≠ 0 → R ω' ≠ 0 → X ω = X ω' → ∀ T : Finset (Fin (d + ℓ)), T.card = ℓ →
      (∀ j ∈ T, Y j ω = Y j ω') → ∀ j, Y j ω = Y j ω')
    {t β : ℝ} (hβ : β = 1 - t * ℓ / d) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    β * Hr R Z + (1 + t) * (Hr R (fun ω => (X ω, fun j => Y j ω)) - Hr R X) ≤
      ∑ j, Hr R (Y j) := by
  classical
  have hdℓ : NeZero (d + ℓ) := ⟨by omega⟩
  set u := Hr R (fun ω => (X ω, fun j => Y j ω)) - Hr R X with hu
  set S := ∑ j, Hr R (Y j) with hS
  -- the first bound
  have hA : Hr R Z + u ≤ S := by
    have a1 := Hr_pi_le hR Y
    obtain ⟨ω0, _⟩ := exists_pos_of_isLaw hR
    -- `Z` as an honest function of `X`
    let φ : 𝒳 → 𝒵 := fun x => if H : ∃ ω, R ω ≠ 0 ∧ X ω = x then Z H.choose else Z ω0
    have hφ : ∀ ω, R ω ≠ 0 → φ (X ω) = Z ω := by
      intro ω hω
      have H : ∃ ω', R ω' ≠ 0 ∧ X ω' = X ω := ⟨ω, hω, rfl⟩
      simp only [φ, H, ↓reduceDIte]
      exact hZX _ _ H.choose_spec.1 hω H.choose_spec.2
    have a2 := Hr_submod hR X φ (fun ω j => Y j ω)
    have a3 : Hr R (fun ω => φ (X ω)) = Hr R Z := Hr_congr hφ
    have a4 : Hr R (fun ω => (φ (X ω), fun j => Y j ω)) ≤ Hr R (fun ω j => Y j ω) := by
      refine Hr_le_of_rel hR _ _ fun ω ω' h h' he => ?_
      have := hZY ω ω' h h' fun j => congrFun he j
      exact Prod.ext (by rw [hφ ω h, hφ ω' h', this]) he
    rw [a3] at a2
    linarith
  -- the averaged bound
  have hB : ((d : ℝ) + ℓ) * u ≤ ℓ * S := by
    let e : Fin ℓ → Fin (d + ℓ) := Fin.castLE (by omega)
    have he : Function.Injective e := Fin.castLE_injective _
    have hk : ∀ k : Fin (d + ℓ), u ≤ ∑ i : Fin ℓ, Hr R (Y (k + e i)) := by
      intro k
      have b1 := Hr_pi_le hR (fun i : Fin ℓ => Y (k + e i))
      have b2 := Hr_pair_le hR X (fun ω (i : Fin ℓ) => Y (k + e i) ω)
      have b3 : Hr R (fun ω => (X ω, fun j => Y j ω)) ≤
          Hr R (fun ω => (X ω, fun i : Fin ℓ => Y (k + e i) ω)) := by
        refine Hr_le_of_rel hR _ _ fun ω ω' h h' hh => ?_
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hh
        refine Prod.ext h1 (funext ?_)
        refine hT ω ω' h h' h1 (univ.image fun i => k + e i) ?_ ?_
        · rw [Finset.card_image_of_injective _ fun i i' hi => he (add_left_cancel hi),
            Finset.card_univ, Fintype.card_fin]
        · intro j hj
          obtain ⟨i, _, rfl⟩ := mem_image.1 hj
          exact congrFun h2 i
      linarith
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ univ) => hk k
    rw [Finset.sum_comm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      at hsum
    have : ∀ i : Fin ℓ, ∑ k, Hr R (Y (k + e i)) = S := fun i =>
      Equiv.sum_comp (Equiv.addRight (e i)) (fun j => Hr R (Y j))
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    push_cast at hsum
    exact hsum
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hB' : (((d : ℝ) + ℓ) / ℓ) * u ≤ S := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hℓ']; linarith
  have h1 := mul_le_mul_of_nonneg_left hA hβ0
  have h2 := mul_le_mul_of_nonneg_left hB' (by linarith : 0 ≤ 1 - β)
  have h3 : (1 - β) * (((d : ℝ) + ℓ) / ℓ * u) = (1 + t - β) * u := by
    rw [hβ]; field_simp; ring
  rw [h3] at h2
  linarith

/-- The equality constraint (9): omitting one of `r+1` variables with sum zero loses nothing, so
`(r+1)/r · H(Z) ≤ ∑ H(Z_i)`. -/
theorem nine {G : Type*} [Fintype G] [AddCommGroup G] {R : Ω → ℝ} (hR : IsLaw R) {r : ℕ}
    (hr : 0 < r) (Z : Fin (r + 1) → Ω → G) (h0 : ∀ ω, R ω ≠ 0 → ∑ i, Z i ω = 0) :
    ((r : ℝ) + 1) / r * Hr R (fun ω i => Z i ω) ≤ ∑ i, Hr R (Z i) := by
  classical
  have hdet : ∀ i, Hr R (fun ω i => Z i ω) ≤ ∑ i, Hr R (Z i) - Hr R (Z i) := by
    intro i
    have a1 : Hr R (fun ω i => Z i ω) ≤ Hr R (fun ω (l : {l // l ≠ i}) => Z l ω) := by
      refine Hr_le_of_rel hR _ _ fun ω ω' h h' hh => ?_
      have hne : ∀ l, l ≠ i → Z l ω = Z l ω' := fun l hl => congrFun hh ⟨l, hl⟩
      funext l
      by_cases hl : l = i
      · subst hl
        have s1 := h0 ω h
        have s2 := h0 ω' h'
        rw [← Finset.add_sum_erase _ _ (mem_univ l)] at s1 s2
        rw [Finset.sum_congr rfl fun x hx => hne x (ne_of_mem_erase hx)] at s1
        exact add_right_cancel (s1.trans s2.symm)
      · exact hne l hl
    have a2 := Hr_pi_le hR (fun l : {l // l ≠ i} => Z l)
    have e : ∑ x : {x // x ≠ i}, Hr R (Z x) = ∑ x ∈ univ.erase i, Hr R (Z x) := by
      rw [← Finset.sum_subtype (univ.erase i) (fun x => by simp) (fun x => Hr R (Z x))]
    rw [e] at a2
    have a3 := Finset.add_sum_erase _ (fun x => Hr R (Z x)) (mem_univ i)
    linarith
  have h1 := Finset.sum_le_sum fun i (_ : i ∈ univ) => hdet i
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul] at h1
  push_cast at h1
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  rw [div_mul_eq_mul_div, div_le_iff₀ hr']
  linarith

end Ent

end AffineMemory
