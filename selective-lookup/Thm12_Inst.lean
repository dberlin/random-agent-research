module

public import Thm12_MapOK
public import Thm12_Gen

/-!
# Theorem 12: the data of a regime

Address scales `σ_i = λ (5/4)^i` (`L_i = b^σ_i`, `i < J`), table scales
`μ_j = (λ/2)(5/4)^j` (`j < JT0 λ P₀`, a number depending on `λ, P₀` only), and
`Thm12.exists_data`: the `Data` with one two-layer map per scale (from
`Thm12.map_ok`), `Ct_j = ⌈M / vt_j⌉` copies of every table map and `R = 1024`
repetitions.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped Classical

noncomputable section

namespace Thm12

open Thm6B (wt)

/-- Address scale exponents. -/
def sig (lam : ℝ) (i : ℕ) : ℝ := lam * (5 / 4 : ℝ) ^ i

/-- Address scale parameters `L_i = b^σ_i`. -/
def Lsc (lam : ℝ) (b i : ℕ) : ℝ := (b : ℝ) ^ sig lam i

/-- Table scale exponents. -/
def muT (lam : ℝ) (j : ℕ) : ℝ := lam / 2 * (5 / 4 : ℝ) ^ j

/-- Table scale parameters. -/
def Ltb (lam : ℝ) (b j : ℕ) : ℝ := (b : ℝ) ^ muT lam j

theorem exists_top (lam P0 : ℝ) (hlam : 0 < lam) : ∃ j : ℕ, P0 ≤ muT lam j := by
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (2 * P0 / lam) (by norm_num : (1 : ℝ) < 5 / 4)
  refine ⟨j, ?_⟩
  unfold muT
  rw [div_lt_iff₀' hlam] at hj
  nlinarith

/-- The number of table scales. -/
def JT0 (lam P0 : ℝ) : ℕ := if h : 0 < lam then Nat.find (exists_top lam P0 h) + 1 else 1

theorem JT0_top (lam P0 : ℝ) (hlam : 0 < lam) : P0 ≤ muT lam (JT0 lam P0 - 1) := by
  unfold JT0
  simp only [hlam, ↓reduceDIte, Nat.add_sub_cancel]
  exact Nat.find_spec (exists_top lam P0 hlam)

theorem vS_le (c₁ M L : ℝ) (hc : 0 ≤ c₁) (hM : 0 ≤ M) (hL : 1 ≤ L) :
    vS c₁ M L ≤ ⌈c₁ * M⌉₊ := by
  unfold vS
  refine Nat.ceil_mono ?_
  have h1 : (1 : ℝ) ≤ L ^ (3 / 4 : ℝ) := Real.one_le_rpow hL (by norm_num)
  exact div_le_self (by positivity) h1

/-- **The data of a regime.** -/
theorem exists_data (lam P0 C : ℝ) (b B J : ℕ) (hC : 0 ≤ C)
    (hn : ((B * b : ℕ) : ℝ) ≤ C * 2 ^ b) (hn2 : ((2 ^ b : ℕ) : ℝ) ≤ C * 2 ^ b)
    (hsc : ∀ i : ℕ, i < J → 16 ≤ Lsc lam b i ∧ Lsc lam b i ^ (1.3 : ℝ) ≤ 2 ^ b ∧
      Lsc lam b i ^ (-(1 / 16 : ℝ)) ≤ (b : ℝ) ^ (-(lam / 16)))
    (htb : ∀ j : ℕ, j < JT0 lam P0 → 16 ≤ Ltb lam b j ∧ Ltb lam b j ^ (1.3 : ℝ) ≤ 2 ^ b ∧
      Ltb lam b j ^ (-(1 / 16 : ℝ)) ≤ 1 / 3) :
    ∃ D : Data b B, D.J = J ∧ D.JT = JT0 lam P0 ∧ D.R = 1024 ∧
      D.V = ⌈cOf C * 2 ^ b⌉₊ ∧ D.Vt = ⌈cOf C * 2 ^ b⌉₊ ∧
      (∀ i : Fin D.J, (D.am i).v = vS (cOf C) (2 ^ b) (Lsc lam b i) ∧
        (D.am i).K = KS (cOf C) (2 ^ b) (Lsc lam b i)) ∧
      (∀ i : Fin D.J, ∀ X : Fin (B * b) → Bool, WS (2 ^ b) (Lsc lam b i) ≤ wt X →
        wt X ≤ TS (2 ^ b) (Lsc lam b i) →
        |(∑ p : Fin (D.am i).v, tableSign (mapVal (D.am i).f (D.am i).h X p)) /
          (D.am i).v| ≤ (b : ℝ) ^ (-(lam / 16))) ∧
      (∀ j : Fin D.JT, (D.tm j).v = vS (cOf C) (2 ^ b) (Ltb lam b j) ∧
        (D.tm j).K = KS (cOf C) (2 ^ b) (Ltb lam b j) ∧
        D.Ct j = ⌈(2 : ℝ) ^ b / (D.tm j).v⌉₊) ∧
      (∀ j : Fin D.JT, ∀ X : Fin (2 ^ b) → Bool, WS (2 ^ b) (Ltb lam b j) ≤ wt X →
        wt X ≤ TS (2 ^ b) (Ltb lam b j) →
        |(∑ p : Fin (D.tm j).v, tableSign (mapVal (D.tm j).f (D.tm j).h X p)) /
          (D.tm j).v| ≤ 1 / 3) := by
  have hM : (0 : ℝ) < 2 ^ b := by positivity
  have hA : ∀ i : Fin J, ∃ (f : Fin (B * b) → Fin 16 → Fin (vS (cOf C) (2 ^ b) (Lsc lam b i)))
      (h : Fin (vS (cOf C) (2 ^ b) (Lsc lam b i)) → Fin (KS (cOf C) (2 ^ b) (Lsc lam b i)) →
        Fin (vS (cOf C) (2 ^ b) (Lsc lam b i))),
      ∀ X : Fin (B * b) → Bool, WS (2 ^ b) (Lsc lam b i) ≤ wt X →
        wt X ≤ TS (2 ^ b) (Lsc lam b i) →
        |(∑ p : Fin (vS (cOf C) (2 ^ b) (Lsc lam b i)), tableSign (mapVal f h X p)) /
          (vS (cOf C) (2 ^ b) (Lsc lam b i) : ℝ)| ≤ (b : ℝ) ^ (-(lam / 16)) := by
    intro i
    obtain ⟨h1, h2, h3⟩ := hsc i i.2
    exact map_ok (B * b) C (2 ^ b) (Lsc lam b i) _ hC hn hM h1 h2 h3
  have hT : ∀ j : Fin (JT0 lam P0), ∃ (f : Fin (2 ^ b) → Fin 16 →
      Fin (vS (cOf C) (2 ^ b) (Ltb lam b j)))
      (h : Fin (vS (cOf C) (2 ^ b) (Ltb lam b j)) → Fin (KS (cOf C) (2 ^ b) (Ltb lam b j)) →
        Fin (vS (cOf C) (2 ^ b) (Ltb lam b j))),
      ∀ X : Fin (2 ^ b) → Bool, WS (2 ^ b) (Ltb lam b j) ≤ wt X →
        wt X ≤ TS (2 ^ b) (Ltb lam b j) →
        |(∑ p : Fin (vS (cOf C) (2 ^ b) (Ltb lam b j)), tableSign (mapVal f h X p)) /
          (vS (cOf C) (2 ^ b) (Ltb lam b j) : ℝ)| ≤ 1 / 3 := by
    intro j
    obtain ⟨h1, h2, h3⟩ := htb j j.2
    exact map_ok (2 ^ b) C (2 ^ b) (Ltb lam b j) _ hC hn2 hM h1 h2 h3
  choose fA hA' hAp using hA
  choose fT hT' hTp using hT
  have hc0 : 0 ≤ cOf C := by unfold cOf; positivity
  refine ⟨{ J := J, V := ⌈cOf C * 2 ^ b⌉₊,
            am := fun i => ⟨_, _, fA i, hA' i⟩,
            hV := fun i => vS_le _ _ _ hc0 hM.le (by linarith [(hsc i i.2).1]),
            JT := JT0 lam P0, Vt := ⌈cOf C * 2 ^ b⌉₊,
            tm := fun j => ⟨_, _, fT j, hT' j⟩,
            hVt := fun j => vS_le _ _ _ hc0 hM.le (by linarith [(htb j j.2).1]),
            Ct := fun j => ⌈(2 : ℝ) ^ b / (vS (cOf C) (2 ^ b) (Ltb lam b j) : ℝ)⌉₊,
            R := 1024 }, rfl, rfl, rfl, rfl, rfl, fun i => ⟨rfl, rfl⟩, fun i => hAp i,
          fun j => ⟨rfl, rfl, rfl⟩, fun j => hTp j⟩

end Thm12

end

end SelectiveLookup
