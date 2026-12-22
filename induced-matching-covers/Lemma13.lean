import Mathlib
import Fractional

/-!
# Lemma 13 and Theorem 3(a) for arbitrary `T` (bipartite graphs)

Notation as in `Fractional.lean`; at the set of all vertices `p_y` (`pc E T univ y`) is the number
of positive edges received by `y`. Put `P` = number of positive edges (`nPos`),
`ν = ∑_{e not positive} (-x_e)` (`nu`), `δ_y = d_y - T/2` and `S = ∑_y δ_y` (`Sdev`), and
`k = ⌊t/2⌋`.

* `sum_xR`, `sum_xR_split`: identity (8), `β P - ν = ∑_e x_e = ∑_y d_y δ_y`.
* `nPos_eq`: `P = ∑_y c_y p_y` with `c_y = 1/2` for a vertex of degree `(t+1)/2` and `1` otherwise.
* `lemma13`: **Lemma 13**, if `4 m ≥ v T` then `λ (ν + k S) ≤ C(V)`.
* `bipartite_frac`: **Theorem 3(a)** for bipartite graphs and every `T = r / ℓ`.
-/

namespace InducedMatchingCovers

open Finset Real

set_option linter.unusedSectionVars false

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- Double counting of the incidences between edges and their endpoints. -/
lemma incid (E : Finset (α × β)) (g : α × β → α ⊕ β → ℝ) :
    ∑ e ∈ E, (g e (.inl e.1) + g e (.inr e.2)) =
      ∑ y, ∑ e ∈ E.filter (fun e => Sum.inl e.1 = y ∨ Sum.inr e.2 = y), g e y := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  have hsplit : ∀ y : α ⊕ β, (if (Sum.inl e.1 = y ∨ Sum.inr e.2 = y) then g e y else 0) =
      (if Sum.inl e.1 = y then g e y else 0) + (if Sum.inr e.2 = y then g e y else 0) := by
    intro y
    by_cases hl : Sum.inl e.1 = y
    · subst hl; simp
    · by_cases hr : Sum.inr e.2 = y
      · subst hr; simp
      · simp [hl, hr]
  rw [Finset.sum_congr rfl (fun y _ => hsplit y), Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.sum_ite_eq]
  simp

lemma restrict_univ (E : Finset (α × β)) : restrict (univ : Finset (α ⊕ β)) E = E := by
  unfold restrict; exact Finset.filter_true_of_mem (fun e _ => ⟨mem_univ _, mem_univ _⟩)

section Defs

variable (E : Finset (α × β)) (T : ℝ)

/-- `ν = ∑_{e not positive} (-x_e)`. -/
noncomputable def nu : ℝ := ∑ e ∈ E.filter (fun e => ¬ IsPos E T e), - xR E T e

/-- `S = ∑_y (d_y - T/2)`. -/
noncomputable def Sdev : ℝ := ∑ y : α ⊕ β, ((hdeg E y : ℝ) - T / 2)

/-- The weight `c_y`: `1/2` for a vertex of degree `(t+1)/2`, `1` otherwise. -/
noncomputable def cw (y : α ⊕ β) : ℝ := if SymV E T y then 1 / 2 else 1

/-- The number of positive edges. -/
noncomputable def nPos : ℕ := (E.filter (fun e => IsPos E T e)).card

end Defs

variable {E : Finset (α × β)} {r ℓ : ℕ} {M : Fin r → Finset (α × β)} {T : ℝ}

lemma pc_univ (y : α ⊕ β) : pc E T univ y = (E.filter (fun e => Recv E T e y)).card := by
  unfold pc; rw [restrict_univ]

lemma recv_inl_iff (e : α × β) :
    Recv E T e (.inl e.1) ↔ IsPos E T e ∧ hdeg E (.inr e.2) ≤ hdeg E (.inl e.1) := by
  unfold Recv; simp

lemma recv_inr_iff (e : α × β) :
    Recv E T e (.inr e.2) ↔ IsPos E T e ∧ hdeg E (.inl e.1) ≤ hdeg E (.inr e.2) := by
  unfold Recv; simp

lemma recv_at {e : α × β} {y : α ⊕ β} (h : Recv E T e y) : Sum.inl e.1 = y ∨ Sum.inr e.2 = y := by
  rcases recv_endpoint h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma recv_deg {e : α × β} {y : α ⊕ β} (h : Recv E T e y) : tfl T + 1 ≤ 2 * hdeg E y := by
  obtain ⟨hp, h2⟩ := h
  unfold IsPos at hp
  rcases h2 with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> omega

lemma pc_eq_zero {y : α ⊕ β} (h : 2 * hdeg E y < tfl T + 1) : pc E T univ y = 0 := by
  rw [pc_univ, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e _ hr
  have := recv_deg hr
  omega

lemma pc_le_deg (y : α ⊕ β) : pc E T univ y ≤ hdeg E y := by
  have := pc_le_hdeg (E := E) (T := T) univ y
  rwa [restrict_univ] at this

/-- The receivers of a positive edge have total weight `1`. -/
lemma recv_weight (e : α × β) :
    (if Recv E T e (.inl e.1) then cw E T (.inl e.1) else 0) +
      (if Recv E T e (.inr e.2) then cw E T (.inr e.2) else 0) =
      if IsPos E T e then 1 else 0 := by
  by_cases hp : IsPos E T e
  · have hd : hdeg E (.inl e.1) + hdeg E (.inr e.2) = tfl T + 1 := hp
    rw [ite_eq_left hp]
    unfold cw SymV
    rcases lt_trichotomy (hdeg E (.inr e.2)) (hdeg E (.inl e.1)) with h | h | h
    · have hRl : Recv E T e (.inl e.1) := (recv_inl_iff e).mpr ⟨hp, h.le⟩
      have hRr : ¬ Recv E T e (.inr e.2) := fun hr => by
        have := ((recv_inr_iff e).mp hr).2; omega
      have hSl : ¬ (2 * hdeg E (.inl e.1) = tfl T + 1) := by omega
      simp only [hRl, hRr, hSl, ite_true, ite_false]; norm_num
    · have hRl : Recv E T e (.inl e.1) := (recv_inl_iff e).mpr ⟨hp, by omega⟩
      have hRr : Recv E T e (.inr e.2) := (recv_inr_iff e).mpr ⟨hp, by omega⟩
      have hSl : 2 * hdeg E (.inl e.1) = tfl T + 1 := by omega
      have hSr : 2 * hdeg E (.inr e.2) = tfl T + 1 := by omega
      simp only [hRl, hRr, hSl, hSr, ite_true]; norm_num
    · have hRl : ¬ Recv E T e (.inl e.1) := fun hr => by
        have := ((recv_inl_iff e).mp hr).2; omega
      have hRr : Recv E T e (.inr e.2) := (recv_inr_iff e).mpr ⟨hp, h.le⟩
      have hSr : ¬ (2 * hdeg E (.inr e.2) = tfl T + 1) := by omega
      simp only [hRl, hRr, hSr, ite_true, ite_false]; norm_num
  · rw [ite_eq_right hp, ite_eq_right (fun hr => hp hr.1), ite_eq_right (fun hr => hp hr.1)]
    ring

/-- `P = ∑_y c_y p_y`. -/
lemma nPos_eq : (nPos E T : ℝ) = ∑ y, cw E T y * (pc E T univ y : ℝ) := by
  have h := incid E (fun e y => if Recv E T e y then cw E T y else 0)
  rw [Finset.sum_congr rfl (fun e _ => recv_weight e), Finset.sum_boole] at h
  unfold nPos
  rw [h]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul, pc_univ,
    mul_comm]
  have hf : E.filter (fun e => (Sum.inl e.1 = y ∨ Sum.inr e.2 = y) ∧ Recv E T e y) =
      E.filter (fun e => Recv E T e y) :=
    Finset.filter_congr (fun e _ => ⟨fun h => h.2, fun h => ⟨recv_at h, h⟩⟩)
  rw [hf]

/-- Identity (8), first half: `∑_e x_e = ∑_y d_y (d_y - T/2)`. -/
lemma sum_xR : ∑ e ∈ E, xR E T e = ∑ y, (hdeg E y : ℝ) * ((hdeg E y : ℝ) - T / 2) := by
  have h := incid E (fun _ y => (hdeg E y : ℝ) - T / 2)
  rw [show ∑ e ∈ E, xR E T e = ∑ e ∈ E, (((hdeg E (.inl e.1) : ℝ) - T / 2) +
      ((hdeg E (.inr e.2) : ℝ) - T / 2)) from Finset.sum_congr rfl (fun e _ => by
        unfold xR; ring), h]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  rfl

/-- Identity (8), second half: `∑_e x_e = β P - ν`. -/
lemma sum_xR_split : ∑ e ∈ E, xR E T e = beT T * nPos E T - nu E T := by
  rw [← Finset.sum_filter_add_sum_filter_not E (fun e => IsPos E T e)]
  unfold nu nPos
  rw [Finset.sum_congr rfl (fun e he => xR_pos (Finset.mem_filter.mp he).2), Finset.sum_const,
    nsmul_eq_mul, Finset.sum_neg_distrib]
  ring

lemma sum_deg_all : ∑ y : α ⊕ β, (hdeg E y : ℝ) = 2 * E.card := by
  rw [Fintype.sum_sum_type, sum_hdeg_inl, sum_hdeg_inr]; ring

/-- Every edge that is not positive contributes at least `α` to `ν`. -/
lemma nu_ge (hC : IsInducedCover E ℓ M) (hℓ : 0 < ℓ) (hT : (r : ℝ) = T * ℓ) :
    alT T * ((E.card : ℝ) - nPos E T) ≤ nu E T := by
  have hc := Finset.card_filter_add_card_filter_not (s := E) (fun e => IsPos E T e)
  have e1 : (E.card : ℝ) - nPos E T = ((E.filter (fun e => ¬ IsPos E T e)).card : ℝ) := by
    unfold nPos; rw [← hc]; push_cast; ring
  rw [e1]
  have h2 : ∑ _e ∈ E.filter (fun e => ¬ IsPos E T e), alT T ≤
      ∑ e ∈ E.filter (fun e => ¬ IsPos E T e), - xR E T e :=
    Finset.sum_le_sum (fun e he => by
      have := (xR_nonpos hC hℓ hT (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2).2
      linarith)
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  unfold nu
  linarith

lemma Phi_univ : Phi E T univ = 2 * (E.card : ℝ) - laT T * nu E T + Cpot E T univ := by
  unfold Phi nu
  rw [restrict_univ, Finset.sum_neg_distrib]
  ring

/-! ## The even case -/

/-- For even `t = 2k`, the edges that are not positive at vertices of degree `≥ k + 1` end at
vertices of degree `≤ k - 1`. -/
lemma even_count (hC : IsInducedCover E ℓ M) (hℓ : 0 < ℓ) (hT : (r : ℝ) = T * ℓ) {k : ℕ}
    (ht : tfl T = 2 * k) :
    ∑ y, (if k + 1 ≤ hdeg E y then ((hdeg E y : ℝ) - pc E T univ y) else 0) ≤
      ∑ y, (if hdeg E y + 1 ≤ k then (hdeg E y : ℝ) else 0) := by
  have hL : ∀ y, (if k + 1 ≤ hdeg E y then ((hdeg E y : ℝ) - pc E T univ y) else 0) =
      ∑ e ∈ E.filter (fun e => Sum.inl e.1 = y ∨ Sum.inr e.2 = y),
        (if k + 1 ≤ hdeg E y ∧ ¬ IsPos E T e then (1 : ℝ) else 0) := by
    intro y
    by_cases hy : k + 1 ≤ hdeg E y
    · rw [ite_eq_left hy]
      simp only [hy, true_and]
      rw [Finset.sum_boole]
      have hpc : pc E T univ y = ((E.filter (fun e => Sum.inl e.1 = y ∨ Sum.inr e.2 = y)).filter
          (fun e => IsPos E T e)).card := by
        rw [pc_univ, Finset.filter_filter]
        congr 1
        refine Finset.filter_congr (fun e _ => ⟨fun h => ⟨recv_at h, h.1⟩, fun h => ?_⟩)
        obtain ⟨h1, h2⟩ := h
        have hp : hdeg E (.inl e.1) + hdeg E (.inr e.2) = 2 * k + 1 := by
          have := h2; unfold IsPos at this; omega
        rcases h1 with h1 | h1
        · rw [← h1] at hy ⊢; exact (recv_inl_iff e).mpr ⟨h2, by omega⟩
        · rw [← h1] at hy ⊢; exact (recv_inr_iff e).mpr ⟨h2, by omega⟩
      have hcard := Finset.card_filter_add_card_filter_not
        (s := E.filter (fun e => Sum.inl e.1 = y ∨ Sum.inr e.2 = y)) (fun e => IsPos E T e)
      rw [hpc]
      have : hdeg E y = (E.filter (fun e => Sum.inl e.1 = y ∨ Sum.inr e.2 = y)).card := rfl
      rw [this, ← hcard]; push_cast; ring
    · rw [ite_eq_right hy]; simp [hy]
  have hR : ∀ y, (if hdeg E y + 1 ≤ k then (hdeg E y : ℝ) else 0) =
      ∑ e ∈ E.filter (fun e => Sum.inl e.1 = y ∨ Sum.inr e.2 = y),
        (if hdeg E y + 1 ≤ k then (1 : ℝ) else 0) := by
    intro y
    rw [Finset.sum_const, nsmul_eq_mul]
    split_ifs
    · rw [mul_one]; rfl
    · rw [mul_zero]
  rw [Finset.sum_congr rfl (fun y _ => hL y), Finset.sum_congr rfl (fun y _ => hR y),
    ← incid E (fun e y => if k + 1 ≤ hdeg E y ∧ ¬ IsPos E T e then (1 : ℝ) else 0),
    ← incid E (fun e y => if hdeg E y + 1 ≤ k then (1 : ℝ) else 0)]
  refine Finset.sum_le_sum (fun e he => ?_)
  have hd := deg_sum_le hC hℓ hT he
  split_ifs <;> simp only [IsPos] at * <;> first | (exfalso; omega) | norm_num

/-- The per-vertex inequality of the even case. -/
lemma even_vertex {k : ℕ} (hk : 2 ≤ k) {a b la ka : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hb : b = 1 - a) (hla : la = (2 - 4 / ((2 * k : ℕ) : ℝ)) / (2 + a)) (hka : ka = b / (1 + a))
    {p d : ℕ} (hd : k + 1 ≤ d) (hpd : p ≤ d) :
    la * (b * p - b - ((d : ℝ) - p) / (k - 1)) ≤ ka * gF p := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hb0 : 0 < b := by rw [hb]; linarith
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hk1 : (0 : ℝ) < k - 1 := by linarith
  have ha2 : (2 : ℝ) + a ≠ 0 := by positivity
  have hla0 : 0 ≤ la := by
    rw [hla]; push_cast
    apply div_nonneg _ (by linarith)
    rw [sub_nonneg, div_le_iff₀ (by positivity)]; nlinarith
  have hdR : (k : ℝ) + 1 ≤ d := by exact_mod_cast hd
  have hpdR : (p : ℝ) ≤ d := by exact_mod_cast hpd
  have hdp : b * ((k : ℝ) + 1 - p) ≤ (d : ℝ) - p := by
    rcases le_total (p : ℝ) ((k : ℝ) + 1) with h | h
    · nlinarith
    · nlinarith
  have step1 : b * p - b - ((d : ℝ) - p) / (k - 1) ≤ b * k * (p - 2) / (k - 1) := by
    have e : b * k * (p - 2) / (k - 1) - (b * p - b - ((d : ℝ) - p) / (k - 1)) =
        (((d : ℝ) - p) - b * (k + 1 - p)) / (k - 1) := by
      field_simp; ring
    have : 0 ≤ (((d : ℝ) - p) - b * (k + 1 - p)) / (k - 1) := div_nonneg (by linarith) hk1.le
    linarith
  have step2 : la * (b * k * (p - 2) / (k - 1)) = 2 * b * (p - 2) / (2 + a) := by
    rw [hla]; push_cast; field_simp; ring
  have step3 : 2 * b * (p - 2) / (2 + a) ≤ ka * gF p := by
    rw [hka]
    rcases le_or_gt p 2 with hp | hp
    · have h1 : 2 * b * ((p : ℝ) - 2) / (2 + a) ≤ 0 := by
        apply div_nonpos_of_nonpos_of_nonneg _ (by linarith)
        have : (p : ℝ) ≤ 2 := by exact_mod_cast hp
        nlinarith
      have : 0 ≤ b / (1 + a) * gF p := mul_nonneg (div_nonneg hb0.le (by linarith)) (gF_nonneg p)
      linarith
    · have hg := gF_ge_four_thirds p
      have hp2 : (2 : ℝ) < p := by exact_mod_cast hp
      rw [div_le_iff₀ (by linarith)]
      have h1 : b / (1 + a) * (4 / 3 * (p - 2)) * (2 + a) ≤ b / (1 + a) * gF p * (2 + a) := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        exact mul_le_mul_of_nonneg_left hg (div_nonneg hb0.le (by linarith))
      have e : b / (1 + a) * (4 / 3 * ((p : ℝ) - 2)) * (2 + a) =
          b * (p - 2) * (4 * (2 + a) / (3 * (1 + a))) := by
        field_simp
      have h43 : (2 : ℝ) ≤ 4 * (2 + a) / (3 * (1 + a)) := by
        rw [le_div_iff₀ (by linarith)]; linarith
      have h2 : b * ((p : ℝ) - 2) * 2 ≤ b * (p - 2) * (4 * (2 + a) / (3 * (1 + a))) :=
        mul_le_mul_of_nonneg_left h43 (by nlinarith)
      linarith
  calc la * (b * p - b - ((d : ℝ) - p) / (k - 1)) ≤ la * (b * k * (p - 2) / (k - 1)) :=
        mul_le_mul_of_nonneg_left step1 hla0
    _ = 2 * b * (p - 2) / (2 + a) := step2
    _ ≤ ka * gF p := step3

/-! ## The odd case -/

/-- The scalar inequalities of the odd case with `γ > 1/2` (here `g = 2 γ`). -/
lemma odd_scalar {a K g : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hK : 1 ≤ K)
    (hg : g * ((2 * K + 1) * (2 + a)) = 2 * (1 + a) * (2 * K - 1)) (hg1 : 1 < g) :
    2 ≤ K ∧ g < 4 / 3 ∧ 1 / 3 ≤ (4 / 3 - g) * K * a := by
  have hD : 0 < (2 * K + 1) * (2 + a) := by positivity
  have h1 : (2 * K + 1) * (2 + a) < 2 * (1 + a) * (2 * K - 1) := by
    rw [← hg]; nlinarith
  have h2 : 4 < a * (2 * K - 3) := by nlinarith
  have hK2 : 2 ≤ K := by
    by_contra h
    push Not at h
    nlinarith
  have hg43 : g < 4 / 3 := by
    by_contra h
    push Not at h
    have : 4 / 3 * ((2 * K + 1) * (2 + a)) ≤ g * ((2 * K + 1) * (2 + a)) :=
      mul_le_mul_of_nonneg_right h hD.le
    nlinarith
  refine ⟨hK2, hg43, ?_⟩
  have hKa : 2 < K * a := by nlinarith
  rcases le_or_gt (1 / 3) a with ha | ha
  · -- `g (2K+1) ≤ (4/3)(2K-1)`
    have e1 : g * (2 * K + 1) ≤ 4 / 3 * (2 * K - 1) := by
      have : g * (2 * K + 1) * (2 + a) ≤ 4 / 3 * (2 * K - 1) * (2 + a) := by nlinarith
      exact le_of_mul_le_mul_right this (by linarith)
    have e2 : 8 / 3 ≤ (4 / 3 - g) * (2 * K + 1) := by nlinarith
    have e3 : (2 * K + 1) / 3 ≤ (4 / 3 - g) * K * a * (2 * K + 1) := by
      have : 8 / 3 * (K * a) ≤ (4 / 3 - g) * (2 * K + 1) * (K * a) :=
        mul_le_mul_of_nonneg_right e2 (by positivity)
      nlinarith
    have : 1 / 3 * (2 * K + 1) ≤ (4 / 3 - g) * K * a * (2 * K + 1) := by linarith
    exact le_of_mul_le_mul_right this (by linarith)
  · -- `g (2 + a) ≤ 2 (1 + a)`
    have e1 : g * (2 + a) ≤ 2 * (1 + a) := by
      have : g * (2 + a) * (2 * K + 1) ≤ 2 * (1 + a) * (2 * K + 1) := by nlinarith
      exact le_of_mul_le_mul_right this (by linarith)
    have e2 : (2 - 2 * a) / 3 ≤ (4 / 3 - g) * (2 + a) := by nlinarith
    have hpos : 0 ≤ 4 / 3 - g := by linarith
    have e3 : (2 - 2 * a) / 3 * 2 ≤ (4 / 3 - g) * (2 + a) * (K * a) := by
      have h3 : (2 - 2 * a) / 3 * 2 ≤ (4 / 3 - g) * (2 + a) * 2 := by nlinarith
      have h4 : (4 / 3 - g) * (2 + a) * 2 ≤ (4 / 3 - g) * (2 + a) * (K * a) :=
        mul_le_mul_of_nonneg_left hKa.le (by positivity)
      linarith
    have : 1 / 3 * (2 + a) ≤ (4 / 3 - g) * K * a * (2 + a) := by nlinarith
    exact le_of_mul_le_mul_right this (by linarith)

/-! ## Lemma 13 -/

/-- Indicator of a vertex of degree `k + 1`. -/
noncomputable def ia (E : Finset (α × β)) (k : ℕ) (y : α ⊕ β) : ℝ :=
  if hdeg E y = k + 1 then 1 else 0

/-- Indicator of a vertex of degree at least `k + 2`. -/
noncomputable def ib (E : Finset (α × β)) (k : ℕ) (y : α ⊕ β) : ℝ :=
  if k + 2 ≤ hdeg E y then 1 else 0

/-- **Lemma 13.** If `4 m ≥ v T`, then `λ (ν + k S) ≤ C(V)`, with `k = ⌊t / 2⌋`. -/
theorem lemma13 (hC : IsInducedCover E ℓ M) (hℓ : 0 < ℓ) (hT : (r : ℝ) = T * ℓ)
    (hsize : T * (Fintype.card α + Fintype.card β) ≤ 4 * E.card) :
    laT T * (nu E T + ((tfl T / 2 : ℕ) : ℝ) * Sdev E T) ≤ Cpot E T univ := by
  have hT0 := T_nonneg hT hℓ
  have htT : (tfl T : ℝ) ≤ T := tfl_le hT0
  have hTt : T < tfl T + 1 := lt_tfl T
  have ha0 := alT_nonneg hT0
  have ha1 := alT_lt_one T
  have hal : alT T = T - tfl T := rfl
  have hbe : beT T = 1 - alT T := rfl
  have hb0 := beT_pos T
  obtain ⟨k, hk⟩ : ∃ k, k = tfl T / 2 := ⟨_, rfl⟩
  rw [← hk]
  -- `S ≥ 0`
  have hS : 0 ≤ Sdev E T := by
    unfold Sdev
    rw [Finset.sum_sub_distrib, sum_deg_all, Finset.sum_const, Finset.card_univ,
      Fintype.card_sum, nsmul_eq_mul]
    push_cast
    linarith
  -- identity (8)
  have h8 : nu E T + k * Sdev E T = beT T * nPos E T -
      ∑ y, ((hdeg E y : ℝ) - k) * ((hdeg E y : ℝ) - T / 2) := by
    have e1 := sum_xR_split (E := E) (T := T)
    rw [sum_xR] at e1
    unfold Sdev
    rw [Finset.mul_sum]
    have : ∑ y, (hdeg E y : ℝ) * ((hdeg E y : ℝ) - T / 2) =
        ∑ y, ((k : ℝ) * ((hdeg E y : ℝ) - T / 2)) +
          ∑ y, ((hdeg E y : ℝ) - k) * ((hdeg E y : ℝ) - T / 2) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun y _ => by ring)
    linarith
  have hC0 : 0 ≤ Cpot E T univ :=
    mul_nonneg (kap_nonneg hT0) (Finset.sum_nonneg (fun y _ => Fy_nonneg y _))
  have hkS : 0 ≤ (k : ℝ) * Sdev E T := mul_nonneg (by positivity) hS
  by_cases ht2 : tfl T ≤ 2
  · have : laT T = 0 := by unfold laT; rw [ite_eq_left ht2]
    rw [this, zero_mul]; exact hC0
  have hla : laT T = (2 - 4 / (tfl T : ℝ)) / (2 + alT T) := by
    unfold laT; rw [ite_eq_right ht2]
  have hla0 := laT_nonneg hT0
  rcases Nat.even_or_odd (tfl T) with hev | hodd
  · ---------------- even `t = 2k`
    have ht : tfl T = 2 * k := by obtain ⟨j, hj⟩ := hev; omega
    have hk2 : 2 ≤ k := by omega
    have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    have htR : (tfl T : ℝ) = 2 * k := by exact_mod_cast ht
    have hTk : T = 2 * k + alT T := by rw [hal]; linarith
    have hnosym : ∀ y, ¬ SymV E T y := by intro y h; unfold SymV at h; omega
    have hcw : ∀ y, cw E T y = 1 := fun y => by unfold cw; rw [ite_eq_right (hnosym y)]
    have hFy : ∀ y p, Fy E T y p = gF p := fun y p => by unfold Fy; rw [ite_eq_right (hnosym y)]
    have hp0 : ∀ y, ¬ k + 1 ≤ hdeg E y → pc E T univ y = 0 :=
      fun y h => pc_eq_zero (by omega)
    -- the vertex terms
    have htau : ∀ y, (if k + 1 ≤ hdeg E y then beT T else 0) +
        (if hdeg E y + 1 ≤ k then (hdeg E y : ℝ) / (k - 1) else 0) ≤
        ((hdeg E y : ℝ) - k) * ((hdeg E y : ℝ) - T / 2) := by
      intro y
      split_ifs with h1 h2 h2
      · omega
      · have : (k : ℝ) + 1 ≤ hdeg E y := by exact_mod_cast h1
        rw [hbe, add_zero]; nlinarith
      · have h3 : (hdeg E y : ℝ) + 1 ≤ k := by exact_mod_cast h2
        have : (hdeg E y : ℝ) / (k - 1) ≤ 1 := by
          rw [div_le_one (by linarith)]; linarith
        nlinarith
      · have hd : (hdeg E y : ℝ) = k := by exact_mod_cast (show hdeg E y = k by omega)
        rw [hd]; simp
    have hcount := even_count hC hℓ hT ht
    -- assemble
    set Z : α ⊕ β → ℝ := fun y => if k + 1 ≤ hdeg E y then
      beT T * pc E T univ y - beT T - ((hdeg E y : ℝ) - pc E T univ y) / (k - 1) else 0
    have hZ : nu E T + k * Sdev E T ≤ ∑ y, Z y := by
      rw [h8, nPos_eq]
      simp only [hcw, one_mul]
      have s1 := Finset.sum_le_sum (fun y (_ : y ∈ (univ : Finset (α ⊕ β))) => htau y)
      rw [Finset.sum_add_distrib] at s1
      have s2 : ∑ y, (if hdeg E y + 1 ≤ k then (hdeg E y : ℝ) / (k - 1) else 0) =
          (∑ y, (if hdeg E y + 1 ≤ k then (hdeg E y : ℝ) else 0)) / (k - 1) := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl (fun y _ => by split_ifs <;> simp)
      have s3 : ∑ y, Z y = ∑ y, (beT T * pc E T univ y - (if k + 1 ≤ hdeg E y then beT T else 0))
          - (∑ y, (if k + 1 ≤ hdeg E y then ((hdeg E y : ℝ) - pc E T univ y) else 0)) / (k - 1) := by
        rw [Finset.sum_div, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        simp only [Z]
        by_cases h : k + 1 ≤ hdeg E y
        · simp only [h, ite_true]
        · simp [h, hp0 y h]
      have s4 : (∑ y, (if k + 1 ≤ hdeg E y then ((hdeg E y : ℝ) - pc E T univ y) else 0)) / (k - 1)
          ≤ (∑ y, (if hdeg E y + 1 ≤ k then (hdeg E y : ℝ) else 0)) / (k - 1) :=
        div_le_div_of_nonneg_right hcount (by linarith)
      rw [s3, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [s2] at s1
      linarith
    calc laT T * (nu E T + k * Sdev E T) ≤ laT T * ∑ y, Z y := mul_le_mul_of_nonneg_left hZ hla0
      _ = ∑ y, laT T * Z y := Finset.mul_sum _ _ _
      _ ≤ ∑ y, kap T * Fy E T y (pc E T univ y) := by
          refine Finset.sum_le_sum (fun y _ => ?_)
          simp only [Z]
          rw [hFy]
          split_ifs with h
          · exact even_vertex hk2 ha0 ha1 hbe (by rw [hla, ht]) rfl h (pc_le_deg y)
          · rw [mul_zero]; exact mul_nonneg (kap_nonneg hT0) (gF_nonneg _)
      _ = Cpot E T univ := by unfold Cpot; rw [Finset.mul_sum]
  · ---------------- odd `t = 2k + 1`
    have ht : tfl T = 2 * k + 1 := by obtain ⟨j, hj⟩ := hodd; omega
    have hk1 : 1 ≤ k := by omega
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have htR : (tfl T : ℝ) = 2 * k + 1 := by exact_mod_cast ht
    have hTk : T = 2 * k + 1 + alT T := by rw [hal]; linarith
    have hsym : ∀ y, SymV E T y ↔ hdeg E y = k + 1 := by
      intro y; unfold SymV; omega
    have hp0 : ∀ y, hdeg E y ≤ k → pc E T univ y = 0 := fun y h => pc_eq_zero (by omega)
    -- indicators
    have htau : ∀ y, beT T * (ia E k y / 2 + 2 * ib E k y) ≤
        ((hdeg E y : ℝ) - k) * ((hdeg E y : ℝ) - T / 2) := by
      intro y
      simp only [ia, ib]
      split_ifs with h1 h2 h2
      · omega
      · have : (hdeg E y : ℝ) = k + 1 := by exact_mod_cast h1
        rw [this, hbe]; nlinarith
      · have : (k : ℝ) + 2 ≤ hdeg E y := by exact_mod_cast h2
        rw [hbe]; nlinarith
      · have hd : (hdeg E y : ℝ) ≤ k := by exact_mod_cast (show hdeg E y ≤ k by omega)
        have : 0 ≤ ((hdeg E y : ℝ) - k) * ((hdeg E y : ℝ) - T / 2) :=
          mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
        linarith
    have hdeg_ge : ∀ y, ((k : ℝ) + 1) * ia E k y + ((k : ℝ) + 2) * ib E k y ≤ hdeg E y := by
      intro y
      simp only [ia, ib]
      split_ifs with h1 h2 h2
      · omega
      · have : (hdeg E y : ℝ) = k + 1 := by exact_mod_cast h1
        linarith
      · have : (k : ℝ) + 2 ≤ hdeg E y := by exact_mod_cast h2
        linarith
      · rw [mul_zero, mul_zero, add_zero]; exact Nat.cast_nonneg _
    -- `q_y`
    have hq1 : ∀ y, beT T * (cw E T y * pc E T univ y - (ia E k y / 2 + 2 * ib E k y)) ≤
        beT T * Fy E T y (pc E T univ y) := by
      intro y
      refine mul_le_mul_of_nonneg_left ?_ hb0.le
      simp only [ia, ib, cw, Fy]
      by_cases h1 : hdeg E y = k + 1
      · rw [ite_eq_left ((hsym y).mpr h1), ite_eq_left ((hsym y).mpr h1), ite_eq_left h1,
          ite_eq_right (by omega)]
        have := fF_ge_half (pc E T univ y); linarith
      · rw [ite_eq_right (fun h => h1 ((hsym y).mp h)), ite_eq_right (fun h => h1 ((hsym y).mp h)),
          ite_eq_right h1]
        by_cases h2 : k + 2 ≤ hdeg E y
        · rw [ite_eq_left h2]; have := gF_ge_sub_two (pc E T univ y); linarith
        · rw [ite_eq_right h2, hp0 y (by omega)]; simp [gF]
    have hq2 : ∀ y, 4 / 3 * (beT T * (cw E T y * pc E T univ y - (ia E k y / 2 + 2 * ib E k y))) -
        beT T * ia E k y / 6 ≤ beT T * Fy E T y (pc E T univ y) := by
      intro y
      simp only [ia, ib, cw, Fy]
      by_cases h1 : hdeg E y = k + 1
      · rw [ite_eq_left ((hsym y).mpr h1), ite_eq_left ((hsym y).mpr h1), ite_eq_left h1,
          ite_eq_right (by omega)]
        have := fF_ge_two_thirds (pc E T univ y)
        nlinarith
      · rw [ite_eq_right (fun h => h1 ((hsym y).mp h)), ite_eq_right (fun h => h1 ((hsym y).mp h)),
          ite_eq_right h1]
        by_cases h2 : k + 2 ≤ hdeg E y
        · rw [ite_eq_left h2]; have := gF_ge_four_thirds (pc E T univ y); nlinarith
        · rw [ite_eq_right h2, hp0 y (by omega)]; simp [gF]
    -- sums
    obtain ⟨n1, hn1d⟩ : ∃ n1, n1 = ∑ y, ia E k y := ⟨_, rfl⟩
    obtain ⟨n2, hn2d⟩ : ∃ n2, n2 = ∑ y, ib E k y := ⟨_, rfl⟩
    obtain ⟨P, hPd⟩ : ∃ P, P = (nPos E T : ℝ) := ⟨_, rfl⟩
    obtain ⟨SF, hSFd⟩ : ∃ SF, SF = ∑ y, Fy E T y (pc E T univ y) := ⟨_, rfl⟩
    obtain ⟨Q, hQd⟩ : ∃ Q, Q = beT T * P - beT T * (n1 / 2 + 2 * n2) := ⟨_, rfl⟩
    have hn1 : 0 ≤ n1 := by
      rw [hn1d]; exact Finset.sum_nonneg (fun y _ => by simp only [ia]; split_ifs <;> norm_num)
    have hn2 : 0 ≤ n2 := by
      rw [hn2d]; exact Finset.sum_nonneg (fun y _ => by simp only [ib]; split_ifs <;> norm_num)
    have hSF0 : 0 ≤ SF := by rw [hSFd]; exact Finset.sum_nonneg (fun y _ => Fy_nonneg y _)
    have hPc : P = ∑ y, cw E T y * pc E T univ y := by rw [hPd]; exact nPos_eq
    have hQ : nu E T + k * Sdev E T ≤ Q := by
      rw [h8, ← hPd, hQd]
      have s1 := Finset.sum_le_sum (fun y (_ : y ∈ (univ : Finset (α ⊕ β))) => htau y)
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum,
        ← hn1d, ← hn2d] at s1
      linarith
    have hCpot : Cpot E T univ = beT T / (1 + alT T) * SF := by rw [hSFd]; rfl
    have hQ1 : Q ≤ beT T * SF := by
      have s := Finset.sum_le_sum (fun y (_ : y ∈ (univ : Finset (α ⊕ β))) => hq1 y)
      rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, ← hPc,
        Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, ← hn1d, ← hn2d,
        ← hSFd] at s
      rw [hQd]; linarith
    have hQ2 : 4 / 3 * Q - beT T * n1 / 6 ≤ beT T * SF := by
      have s := Finset.sum_le_sum (fun y (_ : y ∈ (univ : Finset (α ⊕ β))) => hq2 y)
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_sub_distrib, ← hPc, Finset.sum_add_distrib, ← Finset.sum_div,
        ← Finset.mul_sum, ← Finset.sum_div, ← Finset.mul_sum, ← hn1d, ← hn2d, ← hSFd] at s
      rw [hQd]; linarith
    obtain ⟨g, hgd⟩ : ∃ g, g = (1 + alT T) * laT T := ⟨_, rfl⟩
    have hgD : g * ((2 * k + 1) * (2 + alT T)) = 2 * (1 + alT T) * (2 * k - 1) := by
      rw [hgd, hla, htR]; field_simp; ring
    have hlaQ : laT T * (nu E T + k * Sdev E T) ≤ laT T * Q := mul_le_mul_of_nonneg_left hQ hla0
    have h1a : (0 : ℝ) < 1 + alT T := by linarith
    have hg0 : 0 ≤ g := by rw [hgd]; exact mul_nonneg h1a.le hla0
    have hfin : g * Q ≤ beT T * SF := by
      rcases le_or_gt g 1 with hg | hg
      · rcases le_or_gt Q 0 with hQ0 | hQ0
        · have e1 : 0 ≤ beT T * SF := mul_nonneg hb0.le hSF0
          have e2 := mul_le_mul_of_nonneg_left hQ0 hg0
          rw [mul_zero] at e2
          linarith
        · have := mul_le_of_le_one_left hQ0.le hg
          linarith
      · obtain ⟨hK2, hg43, hgK⟩ := odd_scalar ha0 ha1 hkR hgD hg
        -- inequality (11)
        have hnu := nu_ge hC hℓ hT
        rw [← hPd] at hnu
        have hm : ((k : ℝ) + 1) * n1 + ((k : ℝ) + 2) * n2 ≤ 2 * E.card := by
          rw [← sum_deg_all, hn1d, hn2d]
          have s := Finset.sum_le_sum (fun y (_ : y ∈ (univ : Finset (α ⊕ β))) => hdeg_ge y)
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at s
          exact s
        have hQnu : nu E T ≤ Q := by linarith
        have hab : alT T + beT T = 1 := by rw [hbe]; ring
        have h11 : alT T * beT T * k * n1 / 2 ≤ Q := by
          have e1 : beT T * (alT T * ((E.card : ℝ) - P)) ≤ beT T * Q :=
            mul_le_mul_of_nonneg_left (le_trans hnu hQnu) hb0.le
          have e2 : alT T * beT T * (((k : ℝ) + 1) * n1 + ((k : ℝ) + 2) * n2) ≤
              alT T * beT T * (2 * E.card) :=
            mul_le_mul_of_nonneg_left hm (mul_nonneg ha0 hb0.le)
          have e3 : 0 ≤ alT T * beT T * ((k : ℝ) - 2) * n2 :=
            mul_nonneg (mul_nonneg (mul_nonneg ha0 hb0.le) (sub_nonneg.mpr hK2)) hn2
          have e4 : Q = (alT T + beT T) * Q := by rw [hab, one_mul]
          have e7 : alT T * Q = alT T * (beT T * P - beT T * (n1 / 2 + 2 * n2)) := by rw [hQd]
          linarith only [e1, e2, e3, e4, e7]
        have e5 : beT T * n1 * (1 / 3) ≤ beT T * n1 * ((4 / 3 - g) * k * alT T) :=
          mul_le_mul_of_nonneg_left hgK (mul_nonneg hb0.le hn1)
        have e6 : (4 / 3 - g) * (alT T * beT T * k * n1 / 2) ≤ (4 / 3 - g) * Q :=
          mul_le_mul_of_nonneg_left h11 (sub_nonneg.mpr hg43.le)
        linarith only [e5, e6, hQ2]
    -- conclude
    calc laT T * (nu E T + k * Sdev E T) ≤ laT T * Q := hlaQ
      _ = g * Q / (1 + alT T) := by rw [hgd, eq_div_iff h1a.ne']; ring
      _ ≤ beT T * SF / (1 + alT T) := div_le_div_of_nonneg_right hfin h1a.le
      _ = Cpot E T univ := by rw [hCpot]; ring

/-! ## Theorem 3(a) for bipartite graphs and arbitrary `T` -/

/-- **Theorem 3(a) for bipartite graphs and every `T`.** If `M` is an `ℓ`-fold cover of `E` by `r`
induced matchings, `T = r / ℓ`, `T v ≤ 4 |E|` and `|E| > 0`, then `T ≤ 2 log₂ v`. -/
theorem bipartite_frac (hC : IsInducedCover E ℓ M) (hℓ : 0 < ℓ) (hT : (r : ℝ) = T * ℓ)
    (hpos : 0 < E.card) (hsize : T * (Fintype.card α + Fintype.card β) ≤ 4 * E.card) :
    T ≤ 2 * logb 2 (Fintype.card α + Fintype.card β) := by
  have hT0 := T_nonneg hT hℓ
  have h13 := lemma13 hC hℓ hT hsize
  have hS : 0 ≤ Sdev E T := by
    unfold Sdev
    rw [Finset.sum_sub_distrib, sum_deg_all, Finset.sum_const, Finset.card_univ,
      Fintype.card_sum, nsmul_eq_mul]
    push_cast
    linarith
  have hkS : 0 ≤ laT T * (((tfl T / 2 : ℕ) : ℝ) * Sdev E T) :=
    mul_nonneg (laT_nonneg hT0) (mul_nonneg (by positivity) hS)
  have hPhi : 2 * (E.card : ℝ) ≤ Phi E T univ := by
    rw [Phi_univ]; nlinarith
  have h12 := Phi_le hC hℓ hT (univ : Finset (α ⊕ β))
  rw [Finset.card_univ, Fintype.card_sum] at h12
  set v : ℕ := Fintype.card α + Fintype.card β with hv
  have hvpos : 0 < v := by
    obtain ⟨e, -⟩ := Finset.card_pos.mp hpos
    have : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨e.1⟩
    omega
  have hvr : (0 : ℝ) < v := by exact_mod_cast hvpos
  have hK : nCodes M (univ : Finset (α ⊕ β)) ≤ v := by
    unfold nCodes
    refine le_trans Finset.card_image_le ?_
    rw [Finset.card_univ, Fintype.card_sum]
  have hK0 : 0 < nCodes M (univ : Finset (α ⊕ β)) := by
    unfold nCodes
    obtain ⟨e, -⟩ := Finset.card_pos.mp hpos
    exact Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (Sum.inl e.1))⟩
  have hlog : logb 2 (nCodes M (univ : Finset (α ⊕ β)) : ℝ) ≤ logb 2 (v : ℝ) :=
    logb_le_logb_of_le (by norm_num) (by exact_mod_cast hK0) (by exact_mod_cast hK)
  have hcast : ((v : ℕ) : ℝ) = (Fintype.card α : ℝ) + Fintype.card β := by simp [hv]
  rw [← hcast]
  rw [← hcast] at hsize
  have h3 : (v : ℝ) * T ≤ v * (2 * logb 2 (v : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hlog hvr.le
    nlinarith
  exact le_of_mul_le_mul_left h3 hvr

end InducedMatchingCovers
