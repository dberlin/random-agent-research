import Mathlib
import Basic
import Numeric
import Split
import Induction
import Swap
import Exact
import Cover

/-!
# Arbitrary `T`: the potential `Φ` and Proposition 12

Let `M` be an `ℓ`-fold cover of a bipartite graph `E` by `r` induced matchings and `T = r / ℓ`
(a real number, `hT : r = T ℓ`). Put `t = ⌊T⌋` (`tfl`), `α = T - t` (`alT`), `β = 1 - α`
(`beT`), `κ = β / (1 + α)` (`kap`) and `λ = 0` if `t ≤ 2`, `λ = (2 - 4/t)/(2 + α)` otherwise
(`laT`). With `d` the degree in the graph, an edge `e = uw` has `d_u + d_w ≤ t + 1`; it is
*positive* (`IsPos`) if `d_u + d_w = t + 1`, and then `x_e = d_u + d_w - T = β` (`xR`). The
receivers of a positive edge (`Recv`) are its endpoints of larger degree (both if the degrees are
equal). For a set `U` and a vertex `y`, `pc U y` is the number of positive edges inside `U`
received by `y`. With `f(p) = ∑_{j ≤ p} (1 - 1/j)` (`fF`) and `g(p) = ∑_{j ≤ p} (2 - 4/(j+1))`
(`gF`), `C(U) = κ ∑_{y ∈ U} F_y(pc U y)`, where `F_y = f` if `2 d_y = t + 1` (`SymV`) and `g`
otherwise, and

    Φ(U) = 2 |F(U)| + λ ∑_{e ∈ F(U), e not positive} x_e + C(U).

* `charge_le`: inequality (6) of the paper for the charge `φ_e` (`charge`).
* `Phi_decomp`: inequality (7).
* `exists_good_col_charge`: Lemmas 7 and 8 for covers give a column at which the split charge is
  at most `4 A B / N`.
* `Phi_le`: **Proposition 12**, `Φ(U) ≤ |U| log₂ K(U)`.
-/

namespace InducedMatchingCovers

open Finset Real

set_option linter.unusedSectionVars false

/-! ## The functions `f` and `g` -/

/-- `f(p) = ∑_{j=1}^p (1 - 1/j)`. -/
noncomputable def fF (p : ℕ) : ℝ := ∑ j ∈ range p, (1 - 1 / ((j : ℝ) + 1))

/-- `g(p) = ∑_{j=1}^p (2 - 4/(j+1))`. -/
noncomputable def gF (p : ℕ) : ℝ := ∑ j ∈ range p, (2 - 4 / ((j : ℝ) + 2))

/-- The increment `f(p) - f(p-1) = 1 - 1/p`. -/
noncomputable def incF (p : ℕ) : ℝ := 1 - 1 / (p : ℝ)

/-- The increment `g(p) - g(p-1) = 2 - 4/(p+1)`. -/
noncomputable def incG (p : ℕ) : ℝ := 2 - 4 / ((p : ℝ) + 1)

lemma fF_succ (p : ℕ) : fF (p + 1) = fF p + (1 - 1 / ((p : ℝ) + 1)) := by
  unfold fF; rw [Finset.sum_range_succ]

lemma gF_succ (p : ℕ) : gF (p + 1) = gF p + (2 - 4 / ((p : ℝ) + 2)) := by
  unfold gF; rw [Finset.sum_range_succ]

lemma fF_nonneg (p : ℕ) : 0 ≤ fF p := by
  refine Finset.sum_nonneg (fun j _ => ?_)
  have h : (1 : ℝ) ≤ j + 1 := by have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j); linarith
  rw [sub_nonneg, div_le_one (by linarith)]; exact h

lemma gF_nonneg (p : ℕ) : 0 ≤ gF p := by
  refine Finset.sum_nonneg (fun j _ => ?_)
  have h : (2 : ℝ) ≤ j + 2 := by have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j); linarith
  rw [sub_nonneg, div_le_iff₀ (by linarith)]; linarith

lemma fF_sub_le {p q : ℕ} (h : q ≤ p) : fF p - fF q ≤ ((p : ℝ) - q) * incF p := by
  unfold fF incF
  rw [← Finset.sum_range_add_sum_Ico _ h, add_sub_cancel_left]
  calc ∑ j ∈ Ico q p, (1 - 1 / ((j : ℝ) + 1)) ≤ ∑ j ∈ Ico q p, (1 - 1 / (p : ℝ)) := by
        refine Finset.sum_le_sum (fun j hj => ?_)
        rw [Finset.mem_Ico] at hj
        have hj1 : (j : ℝ) + 1 ≤ p := by exact_mod_cast hj.2
        have hpos : (0 : ℝ) < j + 1 := by positivity
        have : 1 / (p : ℝ) ≤ 1 / ((j : ℝ) + 1) := one_div_le_one_div_of_le hpos hj1
        linarith
    _ = ((p : ℝ) - q) * (1 - 1 / (p : ℝ)) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub h]

lemma gF_sub_le {p q : ℕ} (h : q ≤ p) : gF p - gF q ≤ ((p : ℝ) - q) * incG p := by
  unfold gF incG
  rw [← Finset.sum_range_add_sum_Ico _ h, add_sub_cancel_left]
  calc ∑ j ∈ Ico q p, (2 - 4 / ((j : ℝ) + 2)) ≤ ∑ j ∈ Ico q p, (2 - 4 / ((p : ℝ) + 1)) := by
        refine Finset.sum_le_sum (fun j hj => ?_)
        rw [Finset.mem_Ico] at hj
        have hj1 : (j : ℝ) + 2 ≤ p + 1 := by
          have : j + 2 ≤ p + 1 := by omega
          exact_mod_cast this
        have hpos : (0 : ℝ) < j + 2 := by positivity
        have : 4 / ((p : ℝ) + 1) ≤ 4 / ((j : ℝ) + 2) :=
          div_le_div_of_nonneg_left (by norm_num) hpos hj1
        linarith
    _ = ((p : ℝ) - q) * (2 - 4 / ((p : ℝ) + 1)) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub h]

/-- Inequalities (9) of the paper. -/
lemma gF_ge_four_thirds (p : ℕ) : 4 / 3 * ((p : ℝ) - 2) ≤ gF p := by
  induction p with
  | zero => norm_num [gF]
  | succ n ih =>
    rw [gF_succ]
    rcases (by omega : n < 4 ∨ 4 ≤ n) with h | h
    · interval_cases n <;> norm_num [gF, Finset.sum_range_succ]
    · have hn : (4 : ℝ) ≤ n := by exact_mod_cast h
      have : 4 / ((n : ℝ) + 2) ≤ 2 / 3 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      push_cast
      linarith

lemma gF_ge_sub_two (p : ℕ) : (p : ℝ) - 2 ≤ gF p := by
  induction p with
  | zero => simp [gF]
  | succ n ih =>
    rw [gF_succ]
    rcases (by omega : n < 2 ∨ 2 ≤ n) with h | h
    · interval_cases n <;> norm_num [gF, Finset.sum_range_succ]
    · have hn : (2 : ℝ) ≤ n := by exact_mod_cast h
      have : 4 / ((n : ℝ) + 2) ≤ 1 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      push_cast
      linarith

lemma fF_ge_half (p : ℕ) : ((p : ℝ) - 1) / 2 ≤ fF p := by
  induction p with
  | zero => norm_num [fF]
  | succ n ih =>
    rw [fF_succ]
    rcases (by omega : n < 1 ∨ 1 ≤ n) with h | h
    · interval_cases n; norm_num [fF]
    · have hn : (1 : ℝ) ≤ n := by exact_mod_cast h
      have : 1 / ((n : ℝ) + 1) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      push_cast
      linarith

lemma fF_ge_two_thirds (p : ℕ) : 2 / 3 * ((p : ℝ) - 1) - 1 / 6 ≤ fF p := by
  induction p with
  | zero => norm_num [fF]
  | succ n ih =>
    rw [fF_succ]
    rcases (by omega : n < 2 ∨ 2 ≤ n) with h | h
    · interval_cases n <;> norm_num [fF, Finset.sum_range_succ]
    · have hn : (2 : ℝ) ≤ n := by exact_mod_cast h
      have : 1 / ((n : ℝ) + 1) ≤ 1 / 3 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      push_cast
      linarith

/-! ## Parameters -/

/-- `t = ⌊T⌋`. -/
noncomputable def tfl (T : ℝ) : ℕ := ⌊T⌋₊

/-- `α = T - t`. -/
noncomputable def alT (T : ℝ) : ℝ := T - tfl T

/-- `β = 1 - α`. -/
noncomputable def beT (T : ℝ) : ℝ := 1 - alT T

/-- `κ = β / (1 + α)`. -/
noncomputable def kap (T : ℝ) : ℝ := beT T / (1 + alT T)

/-- `λ = max(0, (2 - 4/t)/(2 + α))`. -/
noncomputable def laT (T : ℝ) : ℝ := if tfl T ≤ 2 then 0 else (2 - 4 / (tfl T : ℝ)) / (2 + alT T)

lemma tfl_le {T : ℝ} (h : 0 ≤ T) : (tfl T : ℝ) ≤ T := Nat.floor_le h

lemma lt_tfl (T : ℝ) : T < tfl T + 1 := Nat.lt_floor_add_one T

lemma alT_nonneg {T : ℝ} (h : 0 ≤ T) : 0 ≤ alT T := by
  unfold alT; linarith [tfl_le h]

lemma alT_lt_one (T : ℝ) : alT T < 1 := by
  unfold alT; linarith [lt_tfl T]

lemma beT_pos (T : ℝ) : 0 < beT T := by
  unfold beT; linarith [alT_lt_one T]

lemma kap_nonneg {T : ℝ} (h : 0 ≤ T) : 0 ≤ kap T := by
  unfold kap; have := beT_pos T; have := alT_nonneg h; positivity

lemma one_add_alT_mul_kap {T : ℝ} (h : 0 ≤ T) : (1 + alT T) * kap T = beT T := by
  unfold kap; have := alT_nonneg h; field_simp

lemma laT_nonneg {T : ℝ} (h : 0 ≤ T) : 0 ≤ laT T := by
  unfold laT
  split_ifs with ht
  · exact le_refl _
  · have ht3 : (3 : ℝ) ≤ tfl T := by
      have : 3 ≤ tfl T := by omega
      exact_mod_cast this
    have : 4 / (tfl T : ℝ) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    have := alT_nonneg h
    apply div_nonneg <;> linarith

/-! ## Positive edges, receivers and the potential -/

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

section Defs

variable (E : Finset (α × β)) (T : ℝ)

/-- A positive edge: `d_u + d_w = t + 1`. -/
def IsPos (e : α × β) : Prop := hdeg E (.inl e.1) + hdeg E (.inr e.2) = tfl T + 1

noncomputable instance (e : α × β) : Decidable (IsPos E T e) := by unfold IsPos; infer_instance

/-- `y` receives the positive edge `e`: `y` is an endpoint of `e` of largest degree. -/
def Recv (e : α × β) (y : α ⊕ β) : Prop :=
  IsPos E T e ∧ ((y = .inl e.1 ∧ hdeg E (.inr e.2) ≤ hdeg E (.inl e.1)) ∨
    (y = .inr e.2 ∧ hdeg E (.inl e.1) ≤ hdeg E (.inr e.2)))

noncomputable instance (e : α × β) (y : α ⊕ β) : Decidable (Recv E T e y) := by
  unfold Recv; infer_instance

/-- A vertex of degree `(t + 1)/2`. -/
def SymV (y : α ⊕ β) : Prop := 2 * hdeg E y = tfl T + 1

noncomputable instance (y : α ⊕ β) : Decidable (SymV E T y) := by unfold SymV; infer_instance

/-- `x_e = d_u + d_w - T`. -/
noncomputable def xR (e : α × β) : ℝ := (hdeg E (.inl e.1) : ℝ) + hdeg E (.inr e.2) - T

open Classical in
/-- Number of positive edges inside `U` received by `y`. -/
noncomputable def pc (U : Finset (α ⊕ β)) (y : α ⊕ β) : ℕ :=
  ((restrict U E).filter (fun e => Recv E T e y)).card

open Classical in
/-- `F_y = f` or `g`. -/
noncomputable def Fy (y : α ⊕ β) (p : ℕ) : ℝ := if SymV E T y then fF p else gF p

open Classical in
/-- The increment of `F_y` at `p`. -/
noncomputable def incy (y : α ⊕ β) (p : ℕ) : ℝ := if SymV E T y then incF p else incG p

/-- `C(U) = κ ∑_{y ∈ U} F_y(p_y)`. -/
noncomputable def Cpot (U : Finset (α ⊕ β)) : ℝ := kap T * ∑ y ∈ U, Fy E T y (pc E T U y)

open Classical in
/-- `Φ(U) = 2 |F(U)| + λ ∑_{e ∈ F(U), not positive} x_e + C(U)`. -/
noncomputable def Phi (U : Finset (α ⊕ β)) : ℝ :=
  2 * ((restrict U E).card : ℝ) +
    laT T * ∑ e ∈ (restrict U E).filter (fun e => ¬ IsPos E T e), xR E T e + Cpot E T U

open Classical in
/-- The charge `φ_e` of an edge inside `U`. -/
noncomputable def charge (U : Finset (α ⊕ β)) (e : α × β) : ℝ :=
  if IsPos E T e then 2 + kap T * ∑ y ∈ U.filter (fun y => Recv E T e y), incy E T y (pc E T U y)
  else 2 + laT T * xR E T e

end Defs

variable {E : Finset (α × β)} {r ℓ : ℕ} {M : Fin r → Finset (α × β)} {T : ℝ}

lemma xe_cov (hC : IsInducedCover E ℓ M) (e : α × β) :
    xe M e = ℓ * ((hdeg E (.inl e.1) : ℤ) + hdeg E (.inr e.2)) - r := by
  rw [xe_eq, dL_cov hC, dR_cov hC]
  push_cast
  ring

lemma Fy_nonneg (y : α ⊕ β) (p : ℕ) : 0 ≤ Fy E T y p := by
  classical
  unfold Fy; split_ifs
  · exact fF_nonneg p
  · exact gF_nonneg p

lemma Fy_sub_le (y : α ⊕ β) {p q : ℕ} (h : q ≤ p) :
    Fy E T y p - Fy E T y q ≤ ((p : ℝ) - q) * incy E T y p := by
  classical
  unfold Fy incy; split_ifs
  · exact fF_sub_le h
  · exact gF_sub_le h

lemma recv_endpoint {e : α × β} {y : α ⊕ β} (h : Recv E T e y) :
    y = .inl e.1 ∨ y = .inr e.2 := by
  rcases h.2 with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact Or.inl h1
  · exact Or.inr h1

/-- An edge of an `ℓ`-fold cover has `d_u + d_w ≤ t + 1`. -/
lemma deg_sum_le (hC : IsInducedCover E ℓ M) (hℓ : 0 < ℓ) (hT : (r : ℝ) = T * ℓ)
    {e : α × β} (he : e ∈ E) : hdeg E (.inl e.1) + hdeg E (.inr e.2) ≤ tfl T + 1 := by
  have h1 := xe_le_cov hC he
  rw [xe_cov hC] at h1
  have hl : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have h2 : ((ℓ : ℤ) : ℝ) * (((hdeg E (.inl e.1) : ℤ) : ℝ) + ((hdeg E (.inr e.2) : ℤ) : ℝ)) -
      ((r : ℤ) : ℝ) ≤ ((ℓ : ℤ) : ℝ) := by exact_mod_cast h1
  push_cast at h2
  rw [hT] at h2
  have h3 : ((hdeg E (.inl e.1) + hdeg E (.inr e.2) : ℕ) : ℝ) ≤ T + 1 := by
    push_cast
    by_contra h
    push Not at h
    nlinarith
  rcases Nat.eq_zero_or_pos (hdeg E (.inl e.1) + hdeg E (.inr e.2)) with h0 | h0
  · omega
  · have h4 : ((hdeg E (.inl e.1) + hdeg E (.inr e.2) - 1 : ℕ) : ℝ) ≤ T := by
      rw [Nat.cast_sub h0]; push_cast at h3 ⊢; linarith
    have h5 := Nat.le_floor h4
    unfold tfl
    omega

lemma T_nonneg (hT : (r : ℝ) = T * ℓ) (hℓ : 0 < ℓ) : 0 ≤ T := by
  have hl : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have : (0 : ℝ) ≤ T * ℓ := by rw [← hT]; positivity
  by_contra h; push Not at h; nlinarith

lemma xR_pos {e : α × β} (h : IsPos E T e) : xR E T e = beT T := by
  unfold xR beT alT
  have : ((hdeg E (.inl e.1) : ℕ) : ℝ) + hdeg E (.inr e.2) = tfl T + 1 := by
    have := h; unfold IsPos at this; exact_mod_cast this
  linarith

lemma xR_nonpos (hC : IsInducedCover E ℓ M) (hℓ : 0 < ℓ) (hT : (r : ℝ) = T * ℓ)
    {e : α × β} (he : e ∈ E) (h : ¬ IsPos E T e) :
    hdeg E (.inl e.1) + hdeg E (.inr e.2) ≤ tfl T ∧ xR E T e ≤ - alT T := by
  have h1 := deg_sum_le hC hℓ hT he
  unfold IsPos at h
  have h2 : hdeg E (.inl e.1) + hdeg E (.inr e.2) ≤ tfl T := by omega
  refine ⟨h2, ?_⟩
  unfold xR alT
  have : ((hdeg E (.inl e.1) : ℕ) : ℝ) + hdeg E (.inr e.2) ≤ tfl T := by exact_mod_cast h2
  linarith

/-! ## Inequality (6) -/

lemma hdeg_le_of_subset {F G : Finset (α × β)} (h : F ⊆ G) (y : α ⊕ β) :
    hdeg F y ≤ hdeg G y := by
  unfold hdeg; exact Finset.card_le_card (Finset.filter_subset_filter _ h)

lemma pc_le_hdeg (U : Finset (α ⊕ β)) (y : α ⊕ β) :
    pc E T U y ≤ hdeg (restrict U E) y := by
  classical
  unfold pc hdeg
  refine Finset.card_le_card (fun e he => ?_)
  rw [Finset.mem_filter] at he ⊢
  refine ⟨he.1, ?_⟩
  rcases recv_endpoint he.2 with h | h
  · exact Or.inl h.symm
  · exact Or.inr h.symm

lemma pc_pos {U : Finset (α ⊕ β)} {e : α × β} (he : e ∈ restrict U E) {y : α ⊕ β}
    (hy : Recv E T e y) : 1 ≤ pc E T U y := by
  classical
  unfold pc
  exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hy⟩⟩

/-- The receiver sum of a positive edge inside `U` is at most `2 - 4 / D_e`. -/
lemma recv_sum_le {U : Finset (α ⊕ β)} {e : α × β} (he : e ∈ restrict U E)
    (hpos : IsPos E T e) :
    ∑ y ∈ U.filter (fun y => Recv E T e y), incy E T y (pc E T U y) ≤
      2 - 4 / ((hdeg (restrict U E) (.inl e.1) : ℝ) + hdeg (restrict U E) (.inr e.2)) := by
  classical
  have hin := inside_restrict U E e he
  have ha1 : 1 ≤ hdeg (restrict U E) (.inl e.1) := hdeg_pos_inl he
  have hb1 : 1 ≤ hdeg (restrict U E) (.inr e.2) := hdeg_pos_inr he
  have hD : (2 : ℝ) ≤ (hdeg (restrict U E) (.inl e.1) : ℝ) + hdeg (restrict U E) (.inr e.2) := by
    have : 2 ≤ hdeg (restrict U E) (.inl e.1) + hdeg (restrict U E) (.inr e.2) := by omega
    exact_mod_cast this
  have hpa := pc_le_hdeg (E := E) (T := T) U (.inl e.1)
  have hpb := pc_le_hdeg (E := E) (T := T) U (.inr e.2)
  have hdab : hdeg E (.inl e.1) + hdeg E (.inr e.2) = tfl T + 1 := hpos
  rcases lt_trichotomy (hdeg E (.inr e.2)) (hdeg E (.inl e.1)) with hlt | heq | hgt
  · -- receiver `inl a` only
    have hrec : Recv E T e (.inl e.1) := ⟨hpos, Or.inl ⟨rfl, hlt.le⟩⟩
    have hfil : U.filter (fun y => Recv E T e y) = {.inl e.1} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨-, h⟩
        rcases h.2 with ⟨h1, -⟩ | ⟨h1, h2⟩
        · exact h1
        · omega
      · rintro rfl; exact ⟨hin.1, hrec⟩
    rw [hfil, Finset.sum_singleton]
    have hns : ¬ SymV E T (.inl e.1) := by unfold SymV; omega
    have hp1 := pc_pos he hrec
    unfold incy incG
    rw [ite_eq_right hns]
    have h1 : ((pc E T U (.inl e.1) : ℕ) : ℝ) + 1 ≤
        (hdeg (restrict U E) (.inl e.1) : ℝ) + hdeg (restrict U E) (.inr e.2) := by
      have : pc E T U (.inl e.1) + 1 ≤ hdeg (restrict U E) (.inl e.1) + hdeg (restrict U E) (.inr e.2) := by omega
      exact_mod_cast this
    have hp : (0 : ℝ) < (pc E T U (.inl e.1) : ℝ) + 1 := by positivity
    have := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 4 by norm_num) hp h1
    linarith
  · -- symmetric edge
    have hra : Recv E T e (.inl e.1) := ⟨hpos, Or.inl ⟨rfl, heq.le⟩⟩
    have hrb : Recv E T e (.inr e.2) := ⟨hpos, Or.inr ⟨rfl, heq.ge⟩⟩
    have hfil : U.filter (fun y => Recv E T e y) = {.inl e.1, .inr e.2} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨-, h⟩; exact recv_endpoint h
      · rintro (rfl | rfl)
        · exact ⟨hin.1, hra⟩
        · exact ⟨hin.2, hrb⟩
    rw [hfil, Finset.sum_pair Sum.inl_ne_inr]
    have hsa : SymV E T (.inl e.1) := by unfold SymV; omega
    have hsb : SymV E T (.inr e.2) := by unfold SymV; omega
    unfold incy incF
    rw [ite_eq_left hsa, ite_eq_left hsb]
    have hp1 := pc_pos he hra
    have hq1 := pc_pos he hrb
    have hp : (1 : ℝ) ≤ (pc E T U (.inl e.1) : ℝ) := by exact_mod_cast hp1
    have hq : (1 : ℝ) ≤ (pc E T U (.inr e.2) : ℝ) := by exact_mod_cast hq1
    have hpq : (pc E T U (.inl e.1) : ℝ) + (pc E T U (.inr e.2) : ℝ) ≤
        (hdeg (restrict U E) (.inl e.1) : ℝ) + hdeg (restrict U E) (.inr e.2) := by
      have : pc E T U (.inl e.1) + pc E T U (.inr e.2) ≤
          hdeg (restrict U E) (.inl e.1) + hdeg (restrict U E) (.inr e.2) := by
        omega
      exact_mod_cast this
    set p : ℝ := (pc E T U (.inl e.1) : ℝ)
    set q : ℝ := (pc E T U (.inr e.2) : ℝ)
    have h1 : 4 / ((hdeg (restrict U E) (.inl e.1) : ℝ) + hdeg (restrict U E) (.inr e.2)) ≤ 4 / (p + q) :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) hpq
    have h2 : 4 / (p + q) ≤ 1 / p + 1 / q := by
      rw [div_add_div _ _ (by linarith) (by linarith), div_le_div_iff₀ (by linarith)
        (by positivity)]
      nlinarith [sq_nonneg (p - q)]
    linarith
  · -- receiver `inr b` only
    have hrec : Recv E T e (.inr e.2) := ⟨hpos, Or.inr ⟨rfl, hgt.le⟩⟩
    have hfil : U.filter (fun y => Recv E T e y) = {.inr e.2} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨-, h⟩
        rcases h.2 with ⟨h1, h2⟩ | ⟨h1, -⟩
        · omega
        · exact h1
      · rintro rfl; exact ⟨hin.2, hrec⟩
    rw [hfil, Finset.sum_singleton]
    have hns : ¬ SymV E T (.inr e.2) := by unfold SymV; omega
    have hp1 := pc_pos he hrec
    unfold incy incG
    rw [ite_eq_right hns]
    have h1 : ((pc E T U (.inr e.2) : ℕ) : ℝ) + 1 ≤
        (hdeg (restrict U E) (.inl e.1) : ℝ) + hdeg (restrict U E) (.inr e.2) := by
      have : pc E T U (.inr e.2) + 1 ≤ hdeg (restrict U E) (.inl e.1) + hdeg (restrict U E) (.inr e.2) := by omega
      exact_mod_cast this
    have hp : (0 : ℝ) < (pc E T U (.inr e.2) : ℝ) + 1 := by positivity
    have := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 4 by norm_num) hp h1
    linarith

/-- **Inequality (6)**: `(2 - x_e) φ_e ≤ 4 (D_e - x_e) / D_e` for every edge inside `U`. -/
theorem charge_le (hC : IsInducedCover E ℓ M) (hℓ : 0 < ℓ) (hT : (r : ℝ) = T * ℓ)
    {U : Finset (α ⊕ β)} {e : α × β} (he : e ∈ restrict U E) :
    (2 - xR E T e) * charge E T U e ≤
      4 * (((hdeg (restrict U E) (.inl e.1) : ℝ) + hdeg (restrict U E) (.inr e.2)) - xR E T e) /
        ((hdeg (restrict U E) (.inl e.1) : ℝ) + hdeg (restrict U E) (.inr e.2)) := by
  classical
  have hT0 := T_nonneg hT hℓ
  have heE : e ∈ E := restrict_subset U E he
  set D : ℝ := (hdeg (restrict U E) (.inl e.1) : ℝ) + hdeg (restrict U E) (.inr e.2) with hDdef
  have ha1 : 1 ≤ hdeg (restrict U E) (.inl e.1) := hdeg_pos_inl he
  have hb1 : 1 ≤ hdeg (restrict U E) (.inr e.2) := hdeg_pos_inr he
  have hD2 : (2 : ℝ) ≤ D := by
    have : 2 ≤ hdeg (restrict U E) (.inl e.1) + hdeg (restrict U E) (.inr e.2) := by omega
    simp only [hDdef]; exact_mod_cast this
  have hDE : D ≤ (hdeg E (.inl e.1) : ℝ) + hdeg E (.inr e.2) := by
    have h1 := hdeg_le_of_subset (restrict_subset U E) (.inl e.1)
    have h2 := hdeg_le_of_subset (restrict_subset U E) (.inr e.2)
    have : hdeg (restrict U E) (.inl e.1) + hdeg (restrict U E) (.inr e.2) ≤ hdeg E (.inl e.1) + hdeg E (.inr e.2) := by
      omega
    simp only [hDdef]; exact_mod_cast this
  have hDpos : 0 < D := by linarith
  have hrhs : 4 * (D - xR E T e) / D = 4 - 4 / D * xR E T e := by field_simp
  rw [hrhs]
  unfold charge
  split_ifs with hp
  · rw [xR_pos hp]
    have hR := recv_sum_le he hp
    set R := ∑ y ∈ U.filter (fun y => Recv E T e y), incy E T y (pc E T U y)
    have hk := one_add_alT_mul_kap hT0
    have hb := beT_pos T
    have h2 : 2 - beT T = 1 + alT T := by unfold beT; ring
    rw [h2]
    have : (1 + alT T) * (2 + kap T * R) = 2 * (1 + alT T) + beT T * R := by
      rw [mul_add, ← mul_assoc, hk]; ring
    rw [this]
    have h3 : beT T * R ≤ beT T * (2 - 4 / D) := mul_le_mul_of_nonneg_left hR hb.le
    unfold beT at h3 ⊢
    nlinarith
  · obtain ⟨hdt, hx⟩ := xR_nonpos hC hℓ hT heE hp
    have hal := alT_nonneg hT0
    set x := xR E T e
    have hla := laT_nonneg hT0
    -- `λ (2 - x) ≥ 2 - 4 / D`
    have key : 2 - 4 / D ≤ laT T * (2 - x) := by
      have hDt : D ≤ (tfl T : ℝ) := by
        have : ((hdeg E (.inl e.1) : ℕ) : ℝ) + hdeg E (.inr e.2) ≤ tfl T := by exact_mod_cast hdt
        linarith
      unfold laT
      split_ifs with ht
      · have : (tfl T : ℝ) ≤ 2 := by exact_mod_cast ht
        have hD : D = 2 := by linarith
        rw [hD]; norm_num
      · have h1 : 4 / (tfl T : ℝ) ≤ 4 / D := div_le_div_of_nonneg_left (by norm_num) hDpos hDt
        have h2 : (2 - 4 / (tfl T : ℝ)) / (2 + alT T) * (2 + alT T) = 2 - 4 / (tfl T : ℝ) := by
          field_simp
        have hl0 : 0 ≤ (2 - 4 / (tfl T : ℝ)) / (2 + alT T) := by
          have := laT_nonneg hT0; unfold laT at this; rwa [ite_eq_right ht] at this
        have h3 : (2 - 4 / (tfl T : ℝ)) / (2 + alT T) * (2 + alT T) ≤
            (2 - 4 / (tfl T : ℝ)) / (2 + alT T) * (2 - x) :=
          mul_le_mul_of_nonneg_left (by linarith) hl0
        linarith
    have hx0 : x ≤ 0 := by linarith
    nlinarith [mul_le_mul_of_nonpos_left key hx0]

/-! ## Inequality (7) -/

lemma pc_split {U S : Finset (α ⊕ β)} (hS : S ⊆ U) (y : α ⊕ β) (hy : y ∈ S) :
    pc E T U y = pc E T S y +
      ((crossing S (restrict U E)).filter (fun e => Recv E T e y)).card := by
  classical
  have h := sum_decomp S (inside_restrict U E) (fun e => if Recv E T e y then (1 : ℝ) else 0)
  rw [restrict_restrict hS, restrict_restrict (Finset.sdiff_subset (s := U) (t := S))] at h
  have h0 : (restrict (U \ S) E).sum (fun e => if Recv E T e y then (1 : ℝ) else 0) = 0 := by
    refine Finset.sum_eq_zero (fun e he => ?_)
    rw [ite_eq_right]
    intro hr
    have hin := inside_restrict (U \ S) E e he
    rcases recv_endpoint hr with rfl | rfl
    · exact (Finset.mem_sdiff.mp hin.1).2 hy
    · exact (Finset.mem_sdiff.mp hin.2).2 hy
  rw [h0, add_zero] at h
  simp only [Finset.sum_boole] at h
  unfold pc
  exact_mod_cast h

lemma pc_split' {U S : Finset (α ⊕ β)} (hS : S ⊆ U) (y : α ⊕ β) (hy : y ∈ U \ S) :
    pc E T U y = pc E T (U \ S) y +
      ((crossing S (restrict U E)).filter (fun e => Recv E T e y)).card := by
  classical
  have h := sum_decomp S (inside_restrict U E) (fun e => if Recv E T e y then (1 : ℝ) else 0)
  rw [restrict_restrict hS, restrict_restrict (Finset.sdiff_subset (s := U) (t := S))] at h
  have h0 : (restrict S E).sum (fun e => if Recv E T e y then (1 : ℝ) else 0) = 0 := by
    refine Finset.sum_eq_zero (fun e he => ?_)
    rw [ite_eq_right]
    intro hr
    have hin := inside_restrict S E e he
    rcases recv_endpoint hr with rfl | rfl
    · exact (Finset.mem_sdiff.mp hy).2 hin.1
    · exact (Finset.mem_sdiff.mp hy).2 hin.2
  rw [h0, zero_add] at h
  simp only [Finset.sum_boole] at h
  unfold pc
  exact_mod_cast h

/-- **Inequality (7)**: `Φ(U) ≤ Φ(S) + Φ(U \ S) + ∑_{e crossing} φ_e`. -/
theorem Phi_decomp (hT0 : 0 ≤ T) {U S : Finset (α ⊕ β)} (hS : S ⊆ U) :
    Phi E T U ≤ Phi E T S + Phi E T (U \ S) +
      ∑ e ∈ crossing S (restrict U E), charge E T U e := by
  classical
  set X := crossing S (restrict U E)
  have hcr : ∀ y, ((X.filter (fun e => Recv E T e y)).card : ℝ) =
      ∑ e ∈ X, if Recv E T e y then (1 : ℝ) else 0 := by
    intro y; rw [Finset.sum_boole]
  -- the vertex part
  have hC : Cpot E T U ≤ Cpot E T S + Cpot E T (U \ S) +
      kap T * ∑ e ∈ X, ∑ y ∈ U.filter (fun y => Recv E T e y), incy E T y (pc E T U y) := by
    unfold Cpot
    rw [← mul_add, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (kap_nonneg hT0)
    have hpt : ∀ y ∈ U, Fy E T y (pc E T U y) ≤
        (if y ∈ S then Fy E T y (pc E T S y) else Fy E T y (pc E T (U \ S) y)) +
          ((X.filter (fun e => Recv E T e y)).card : ℝ) * incy E T y (pc E T U y) := by
      intro y hy
      split_ifs with hyS
      · have h := pc_split (E := E) (T := T) hS y hyS
        have := Fy_sub_le (E := E) (T := T) y (show pc E T S y ≤ pc E T U y by omega)
        rw [h] at this ⊢; push_cast at this ⊢; linarith
      · have hy' : y ∈ U \ S := Finset.mem_sdiff.mpr ⟨hy, hyS⟩
        have h := pc_split' (E := E) (T := T) hS y hy'
        have := Fy_sub_le (E := E) (T := T) y (show pc E T (U \ S) y ≤ pc E T U y by omega)
        rw [h] at this ⊢; push_cast at this ⊢; linarith
    calc ∑ y ∈ U, Fy E T y (pc E T U y)
        ≤ ∑ y ∈ U, ((if y ∈ S then Fy E T y (pc E T S y) else Fy E T y (pc E T (U \ S) y)) +
          ((X.filter (fun e => Recv E T e y)).card : ℝ) * incy E T y (pc E T U y)) :=
          Finset.sum_le_sum hpt
      _ = (∑ y ∈ S, Fy E T y (pc E T S y) + ∑ y ∈ U \ S, Fy E T y (pc E T (U \ S) y)) +
          ∑ e ∈ X, ∑ y ∈ U.filter (fun y => Recv E T e y), incy E T y (pc E T U y) := by
          rw [Finset.sum_add_distrib]
          congr 1
          · rw [← Finset.sum_sdiff hS, add_comm]
            congr 1
            · refine Finset.sum_congr rfl (fun y hy => ?_)
              rw [ite_eq_left hy]
            · refine Finset.sum_congr rfl (fun y hy => ?_)
              rw [ite_eq_right (Finset.mem_sdiff.mp hy).2]
          · simp only [hcr, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun e _ => ?_)
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl (fun y _ => ?_)
            split_ifs <;> simp
  -- the edge part
  have hE := sum_decomp S (inside_restrict U E)
    (fun e => 2 + laT T * (if IsPos E T e then 0 else xR E T e))
  rw [restrict_restrict hS, restrict_restrict (Finset.sdiff_subset (s := U) (t := S))] at hE
  have hconv : ∀ W : Finset (α ⊕ β), 2 * ((restrict W E).card : ℝ) +
      laT T * ∑ e ∈ (restrict W E).filter (fun e => ¬ IsPos E T e), xR E T e =
      (restrict W E).sum (fun e => 2 + laT T * (if IsPos E T e then 0 else xR E T e)) := by
    intro W
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
      Finset.sum_filter]
    congr 1
    · ring
    · congr 1
      refine Finset.sum_congr rfl (fun e _ => ?_)
      split_ifs <;> simp_all
  have hch : ∑ e ∈ X, charge E T U e = X.sum (fun e => 2 + laT T * (if IsPos E T e then 0 else
      xR E T e)) + kap T * ∑ e ∈ X, ∑ y ∈ U.filter (fun y => Recv E T e y),
        incy E T y (pc E T U y) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    unfold charge
    split_ifs with hp
    · ring
    · have : U.filter (fun y => Recv E T e y) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro y _ h; exact hp h.1
      rw [this, Finset.sum_empty]; ring
  unfold Phi
  rw [hconv U, hconv S, hconv (U \ S), hch, hE]
  linarith

/-! ## The good column for an arbitrary charge -/

/-- If every edge of `F` satisfies `(2 - x_e) φ_e ≤ 4 (D_e - x_e)/D_e`, some column `c` takes both
values on `U` and `|U| ∑_{e split by c} φ_e ≤ 4 A_c B_c`. -/
theorem exists_good_col_charge (hC : IsInducedCover E ℓ M) (hℓ : 0 < ℓ) (hT : (r : ℝ) = T * ℓ)
    {U : Finset (α ⊕ β)} {F : Finset (α × β)}
    (hFE : F ⊆ E) (hin : Inside U F) (hne : F.Nonempty) (φ : α × β → ℝ)
    (hφ : ∀ e ∈ F, (2 - xR E T e) * φ e ≤
      4 * (((hdeg F (.inl e.1) : ℝ) + hdeg F (.inr e.2)) - xR E T e) /
        ((hdeg F (.inl e.1) : ℝ) + hdeg F (.inr e.2))) :
    ∃ c, 0 < cntBit M U c true ∧ 0 < cntBit M U c false ∧
      (U.card : ℝ) * ∑ e ∈ F.filter (fun e => bit M (.inl e.1) c ≠ bit M (.inr e.2) c), φ e ≤
        4 * cntBit M U c true * cntBit M U c false := by
  obtain ⟨e0, he0⟩ := hne
  have hU : 0 < U.card := Finset.card_pos.mpr ⟨_, (hin e0 he0).1⟩
  have hN : (0 : ℝ) < U.card := by exact_mod_cast hU
  have hl : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  set Dv : α × β → ℝ := fun e => (hdeg F (.inl e.1) : ℝ) + hdeg F (.inr e.2)
  have hxe : ∀ e, (xe M e : ℝ) = ℓ * xR E T e := by
    intro e
    have h := xe_cov hC e
    have h' : (xe M e : ℝ) = ((ℓ * ((hdeg E (.inl e.1) : ℤ) + hdeg E (.inr e.2)) - r : ℤ) : ℝ) := by
      rw [h]
    push_cast at h'
    rw [h', hT]; unfold xR; ring
  have hdist : ∀ e ∈ F, (ℓ : ℝ) * (Dv e - xR E T e) =
      ∑ c, (wv M F c (.inl e.1) - wv M F c (.inr e.2)) ^ 2 := by
    intro e he
    have h := card_W_ne_cov hC hFE he
    have hpt : ∀ c, (wv M F c (.inl e.1) - wv M F c (.inr e.2)) ^ 2 =
        if W M F c (.inl e.1) ≠ W M F c (.inr e.2) then 1 else 0 := by
      intro c
      unfold wv
      cases W M F c (.inl e.1) <;> cases W M F c (.inr e.2) <;> simp
    rw [Finset.sum_congr rfl (fun c _ => hpt c), Finset.sum_boole]
    simp only [Dv]
    have : (((univ.filter (fun c => W M F c (.inl e.1) ≠ W M F c (.inr e.2))).card : ℤ) : ℝ) =
        (((ℓ : ℤ) * ((hdeg F (.inl e.1) : ℤ) + hdeg F (.inr e.2)) - xe M e : ℤ) : ℝ) := by
      rw [h]
    push_cast at this
    rw [hxe e] at this
    linarith
  have hstep1 : (ℓ : ℝ) * ∑ e ∈ F, (2 - xR E T e) * φ e ≤
      4 * ∑ c, (cntBit M U c true : ℝ) * cntBit M U c false / U.card := by
    calc (ℓ : ℝ) * ∑ e ∈ F, (2 - xR E T e) * φ e
        = ∑ e ∈ F, (ℓ : ℝ) * ((2 - xR E T e) * φ e) := by rw [Finset.mul_sum]
      _ ≤ ∑ e ∈ F, 4 * ((ℓ : ℝ) * (Dv e - xR E T e) / Dv e) := by
          refine Finset.sum_le_sum (fun e he => ?_)
          have h' := mul_le_mul_of_nonneg_left (hφ e he) hl.le
          have e1 : (ℓ : ℝ) * (4 * (Dv e - xR E T e) / Dv e) =
              4 * ((ℓ : ℝ) * (Dv e - xR E T e) / Dv e) := by ring
          simp only [Dv] at e1 ⊢
          linarith
      _ = 4 * ∑ c, ∑ e ∈ F, (wv M F c (.inl e.1) - wv M F c (.inr e.2)) ^ 2 / Dv e := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl (fun e he => ?_)
          rw [hdist e he, Finset.sum_div]
      _ ≤ 4 * ∑ c, (cntBit M U c true : ℝ) * cntBit M U c false / U.card := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun c _ => ?_)) (by norm_num)
          rw [← sum_wv_dev_cov hC hin hU c]
          exact laplace hin (wv M F c) _
  have hSp := sum_split_cov hC hFE φ
  set Sp : Fin r → ℝ := fun c =>
    ∑ e ∈ F.filter (fun e => bit M (.inl e.1) c ≠ bit M (.inr e.2) c), φ e
  set Q : Fin r → ℝ := fun c => 4 * (cntBit M U c true : ℝ) * cntBit M U c false
  have htot : ∑ c, (U.card : ℝ) * Sp c ≤ ∑ c, Q c := by
    rw [← Finset.mul_sum]
    have e1 : ∑ c, Sp c = (ℓ : ℝ) * ∑ e ∈ F, (2 - xR E T e) * φ e := by
      simp only [Sp]; rw [hSp, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun e _ => by rw [hxe e]; ring)
    rw [e1]
    have e2 : ∑ c, Q c = (U.card : ℝ) *
        (4 * ∑ c, (cntBit M U c true : ℝ) * cntBit M U c false / U.card) := by
      simp only [Q]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      field_simp
    rw [e2]
    exact mul_le_mul_of_nonneg_left hstep1 hN.le
  by_contra hcon
  push Not at hcon
  have hall : ∀ c, Q c ≤ (U.card : ℝ) * Sp c := by
    intro c
    by_cases hA : 0 < cntBit M U c true
    · by_cases hB : 0 < cntBit M U c false
      · exact (hcon c hA hB).le
      · have hB0 : cntBit M U c false = 0 := by omega
        have hempty : F.filter (fun e => bit M (.inl e.1) c ≠ bit M (.inr e.2) c) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro e he
          have h0 : ∀ y ∈ U, bit M y c = true := by
            intro y hy
            by_contra hy'
            have : 0 < cntBit M U c false := by
              unfold cntBit
              exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, by simpa using hy'⟩⟩
            omega
          rw [h0 _ (hin e he).1, h0 _ (hin e he).2]; simp
        simp only [Q, Sp, hempty, hB0, Finset.sum_empty, Nat.cast_zero, mul_zero, le_refl]
    · have hA0 : cntBit M U c true = 0 := by omega
      have hempty : F.filter (fun e => bit M (.inl e.1) c ≠ bit M (.inr e.2) c) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro e he
        have h0 : ∀ y ∈ U, bit M y c = false := by
          intro y hy
          by_contra hy'
          have : 0 < cntBit M U c true := by
            unfold cntBit
            exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, by simpa using hy'⟩⟩
          omega
        rw [h0 _ (hin e he).1, h0 _ (hin e he).2]; simp
      simp only [Q, Sp, hempty, hA0, Finset.sum_empty, Nat.cast_zero, mul_zero, zero_mul,
        le_refl]
  obtain ⟨c0, hc0⟩ := exists_mem_cov hC hℓ (hFE he0)
  have hten := (ten_iff_cov hC (hFE he0) c0).mpr hc0
  have hA0 : 0 < cntBit M U c0 true := by
    unfold cntBit
    exact Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨(hin e0 he0).1, hten.1⟩⟩
  have hB0 : 0 < cntBit M U c0 false := by
    unfold cntBit
    exact Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨(hin e0 he0).2, hten.2⟩⟩
  have hlt : ∑ c, Q c < ∑ c, (U.card : ℝ) * Sp c :=
    Finset.sum_lt_sum (fun c _ => hall c) ⟨c0, Finset.mem_univ _, hcon c0 hA0 hB0⟩
  linarith

/-! ## Proposition 12 -/

/-- **Proposition 12**: `Φ(U) ≤ |U| log₂ K(U)` for every set `U` of vertices. -/
theorem Phi_le (hC : IsInducedCover E ℓ M) (hℓ : 0 < ℓ) (hT : (r : ℝ) = T * ℓ) :
    ∀ U : Finset (α ⊕ β), Phi E T U ≤ (U.card : ℝ) * logb 2 (nCodes M U : ℝ) := by
  classical
  have hT0 := T_nonneg hT hℓ
  intro U
  induction U using Finset.strongInduction with
  | H U ih =>
    set F := restrict U E with hFdef
    have hFE : F ⊆ E := restrict_subset U E
    have hin : Inside U F := inside_restrict U E
    rcases F.eq_empty_or_nonempty with hF | hF
    · have hpc : ∀ y, pc E T U y = 0 := by
        intro y; unfold pc; rw [← hFdef, hF]; rfl
      have h0 : Phi E T U = 0 := by
        unfold Phi Cpot
        rw [← hFdef, hF]
        simp only [Finset.card_empty, Nat.cast_zero, mul_zero, Finset.filter_empty,
          Finset.sum_empty, zero_add, hpc]
        have : ∀ y, Fy E T y 0 = 0 := by intro y; unfold Fy fF gF; split_ifs <;> simp
        simp [this]
      rw [h0]
      exact mul_nonneg (by positivity) (logb_nat_nonneg _)
    obtain ⟨c, hA, hB, hc⟩ := exists_good_col_charge hC hℓ hT hFE hin hF (charge E T U)
      (fun e he => charge_le hC hℓ hT he)
    set S := U.filter (fun y => bit M y c = true) with hSdef
    have hSU : S ⊆ U := Finset.filter_subset _ _
    have hsd : U \ S = U.filter (fun y => bit M y c = false) := by
      rw [hSdef, ← Finset.filter_not]
      exact Finset.filter_congr (fun y _ => by simp)
    have hcr : crossing S F =
        F.filter (fun e => bit M (.inl e.1) c ≠ bit M (.inr e.2) c) := by
      unfold crossing
      refine Finset.filter_congr (fun e he => ?_)
      have h := hin e he
      simp only [hSdef, Finset.mem_filter, h.1, h.2, true_and]
      cases bit M (.inl e.1) c <;> cases bit M (.inr e.2) c <;> simp
    have hss1 : S ⊂ U := by
      rw [Finset.ssubset_iff_of_subset hSU]
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hB
      rw [Finset.mem_filter] at hy
      exact ⟨y, hy.1, fun h => by
        rw [(Finset.mem_filter.mp h).2] at hy; exact Bool.noConfusion hy.2⟩
    have hss2 : U \ S ⊂ U := by
      rw [Finset.ssubset_iff_of_subset Finset.sdiff_subset]
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hA
      exact ⟨y, (Finset.mem_filter.mp hy).1, fun h => (Finset.mem_sdiff.mp h).2 hy⟩
    have i1 := ih S hss1
    have i2 := ih (U \ S) hss2
    have hcodes : nCodes M U = nCodes M S + nCodes M (U \ S) := by
      unfold nCodes
      have hU : U = S ∪ (U \ S) := (Finset.union_sdiff_of_subset hSU).symm
      conv_lhs => rw [hU]
      rw [Finset.image_union, Finset.card_union_of_disjoint]
      rw [Finset.disjoint_left]
      intro w hw hw'
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨z, hz, hyz⟩ := Finset.mem_image.mp hw'
      rw [hsd, Finset.mem_filter] at hz
      have hy' := (Finset.mem_filter.mp hy).2
      have := congrFun hyz c
      rw [hz.2, hy'] at this
      exact Bool.noConfusion this
    have hNS : S.card = cntBit M U c true := rfl
    have hNS' : (U \ S).card = cntBit M U c false := by rw [hsd]; rfl
    have hK1 : 0 < nCodes M S := by
      unfold nCodes
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hA
      exact Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem _ hy⟩
    have hK0 : 0 < nCodes M (U \ S) := by
      unfold nCodes
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hB
      rw [← hsd] at hy
      exact Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem _ hy⟩
    have hlog := split_log (U \ S).card S.card (nCodes M (U \ S)) (nCodes M S)
      (by rw [hNS']; exact hB) (by rw [hNS]; exact hA) hK0 hK1
    have hcardU : (U.card : ℝ) = (U \ S).card + S.card := by
      have := Finset.card_sdiff_add_card_eq_card hSU
      exact_mod_cast this.symm
    have hdec := Phi_decomp (E := E) hT0 hSU
    rw [hcr] at hdec
    rw [← hNS, ← hNS'] at hc
    rw [hcodes, hcardU]
    rw [hcardU] at hc
    push_cast
    have hNpos : (0 : ℝ) < (U \ S).card + S.card := by
      have : (0 : ℝ) < S.card := by exact_mod_cast hNS ▸ hA
      positivity
    set Sp := ∑ e ∈ F.filter (fun e => bit M (.inl e.1) c ≠ bit M (.inr e.2) c), charge E T U e
    set a : ℝ := ((U \ S).card : ℝ)
    set b : ℝ := (S.card : ℝ)
    set L : ℝ := logb 2 ((nCodes M (U \ S) : ℝ) + nCodes M S)
    set L0 : ℝ := logb 2 (nCodes M (U \ S) : ℝ)
    set L1 : ℝ := logb 2 (nCodes M S : ℝ)
    have key : (a + b) * (Sp + b * L1 + a * L0) ≤ (a + b) * ((a + b) * L) := by
      nlinarith
    have key' := le_of_mul_le_mul_left key hNpos
    have hsum : (nCodes M S : ℝ) + nCodes M (U \ S) = nCodes M (U \ S) + nCodes M S := by ring
    rw [hsum]
    linarith

end InducedMatchingCovers
