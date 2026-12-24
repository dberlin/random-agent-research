module

public import WeightedGrowth
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted
open Finset
open scoped Classical

/-- The five ordered band pairs are HH, HJ, JH, HK, KH; `true` selects the right side. -/
def bandSide (j : Fin 5) (side : Bool) (m a : ℕ) : Prop :=
  match j.val, side with
  | 1, true | 2, false => m ≤ 2 * a ∧ a < m
  | 3, true | 4, false => 2 * a < m
  | _, _ => m ≤ a ∧ a < 2 * m

theorem band_small {j : Fin 5} {side : Bool} {m a : ℕ} (e : bandSide j side m a) :
    a ≤ 2 * m := by
  unfold bandSide at e
  split at e <;> omega

theorem band_pair {j : Fin 5} {m a b : ℕ} (x : bandSide j false m a)
    (y : bandSide j true m b) :
    m ≤ max a b ∧ max a b < 2 * m ∧ (3 ≤ j.val → m ≤ 2 * Nat.dist a b) := by
  unfold Nat.dist
  fin_cases j <;> simp [bandSide] at x y ⊢ <;> omega

private theorem dyadic_log {k a : ℕ} (lo : 2 ^ k ≤ a) (hi : a < 2 * 2 ^ k) :
    Nat.log 2 a = k :=
  Nat.log_eq_of_pow_le_of_lt_pow lo (by rw [pow_succ']; exact hi)

/-- Once the scale is fixed, only the smaller coordinate can be outside H. -/
private theorem band_slot {m a b : ℕ} (lo : m ≤ max a b) (hi : max a b < 2 * m) :
    ∃! j : Fin 5, bandSide j false m a ∧ bandSide j true m b := by
  refine ⟨if m ≤ a then
            (if m ≤ b then 0 else if m ≤ 2 * b then 1 else 3)
          else if m ≤ 2 * a then 2 else 4, ?_, ?_⟩
  · split_ifs <;> simp [bandSide] <;> omega
  · rintro j ⟨x, y⟩
    fin_cases j <;> simp [bandSide] at x y
    all_goals split_ifs <;> first | rfl | omega

theorem band_cover {N a b : ℕ} (ha : a ≤ N) (hb : b ≤ N) (ne : a ≠ b) :
    ∃! z : Fin 5 × Fin (N + 1),
      bandSide z.1 false (2 ^ z.2.val) a ∧ bandSide z.1 true (2 ^ z.2.val) b := by
  let k : Fin (N + 1) := ⟨Nat.log 2 (max a b),
    Nat.lt_succ_of_le ((Nat.log_le_self _ _).trans (max_le ha hb))⟩
  have lo : 2 ^ k.val ≤ max a b := Nat.pow_log_le_self _ (by omega)
  have hi : max a b < 2 * 2 ^ k.val := by
    rw [← pow_succ']
    exact Nat.lt_pow_succ_log_self (by decide) _
  obtain ⟨j, hj, uniq⟩ := band_slot lo hi
  refine ⟨(j, k), hj, ?_⟩
  rintro ⟨i, l⟩ ⟨x, y⟩
  have ⟨low, high, _⟩ := band_pair x y
  have eq : l = k := Fin.ext (dyadic_log low high).symm
  subst l
  exact Prod.ext (uniq i ⟨x, y⟩) rfl

/-- Near slots only see the dyadic scale of `a` or that of `2 * a`. -/
theorem near_card (N : ℕ) (j : Fin 5) (side : Bool) (a : ℕ) (hj : j.val < 3) :
    (univ.filter (fun k : Fin (N + 1) => bandSide j side (2 ^ k.val) a)).card ≤ 2 := by
  refine le_trans ?_ (card_le_two (a := Nat.log 2 a) (b := Nat.log 2 (2 * a)))
  refine card_le_card_of_injOn Fin.val ?_ (fun _ _ _ _ e => Fin.ext e)
  intro k hk
  have h := (mem_filter.mp hk).2
  have cases' : (2 ^ k.val ≤ a ∧ a < 2 * 2 ^ k.val) ∨
      (2 ^ k.val ≤ 2 * a ∧ 2 * a < 2 * 2 ^ k.val) := by
    fin_cases j <;> cases side <;> simp [bandSide] at hj h <;> omega
  apply mem_insert.mpr
  exact cases'.imp (fun h => (dyadic_log h.1 h.2).symm)
    (fun h => mem_singleton.mpr (dyadic_log h.1 h.2).symm)

#check bandSide
#check band_small
#check band_pair
#check band_cover
#check near_card
#print axioms bandSide
#print axioms band_small
#print axioms band_pair
#print axioms band_cover
#print axioms near_card
end PartialComposition.Weighted
