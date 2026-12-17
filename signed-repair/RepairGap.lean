module
public import RepairGraph
@[expose] public section
noncomputable section
namespace SignedRepair
open Finset

namespace Game
variable {I : Type} [Fintype I] (G : Game I)

/-- The printer can sum all ordered pairs, avoiding any choice of ordering. -/
theorem doubled (S : Finset I) : (∑ i ∈ S, ∑ j ∈ S, G.q i j) = 2 * G.Q S := by
  let f (i j : I) := if before i j then G.q i j else 0
  have he (i j : I) : G.q i j = f i j + f j i := by
    rcases lt_trichotomy (Fintype.equivFin I i) (Fintype.equivFin I j) with h|h|h
    · simp [f,before,h,not_lt.mpr h.le]
    · have := (Fintype.equivFin I).injective h; subst j; simp [f,G.diag]
    · simp [f,before,h,not_lt.mpr h.le,G.symm i j]
  calc
    _ = ∑ i ∈ S, ∑ j ∈ S, (f i j + f j i) := by
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => he i j
    _ = _ := by
      simp only [sum_add_distrib,two_mul]
      rw [sum_comm (f := fun i j => f j i)]
      rfl
end Game

namespace Graph
variable {n k r : ℕ} (g : Graph n)

theorem weight (k r : ℕ) : (game g k r).W univ = n+k+1 + Fintype.card (H n k r) * (k-1) := by
  rw [Game.W,← univ_disjSum_univ,sum_disjSum]
  simp [game,wt,V]

theorem k_le (k r : ℕ) : k ≤ (game g k r).W univ := by rw [weight]; omega

theorem positive (k r : ℕ) : 0 < (game g k r).M := by rw [Game.M,weight]; omega

theorem helperCharge (k r : ℕ) :
    Fintype.card (H n k r) * ((Fintype.card (H n k r) - 1) * (k-1)) ≤ 2 * (game g k r).Q univ := by
  rw [← Game.doubled,← univ_disjSum_univ,sum_disjSum]
  apply le_trans _ (Nat.le_add_left _ _)
  rw [← card_univ (α := H n k r), ← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro p _
  rw [sum_disjSum]
  apply le_trans _ (Nat.le_add_left _ _)
  let f (q : H n k r) := (game g k r).q (.inr p) (.inr q)
  change _ ≤ ∑ q, f q
  rw [← sum_erase_add _ f (mem_univ p)]
  have he (q) (hq : q ∈ univ.erase p) : f q = k-1 := by
    simp [f,game,charge,Ne.symm (mem_erase.mp hq).1]
  rw [sum_const_nat he,card_erase_of_mem (mem_univ p)]
  exact Nat.le_add_right _ _

theorem amplification (hk : 2 ≤ k) (r : ℕ) : r * (game g k r).W univ ≤ 4 * (game g k r).Q univ := by
  let p := Fintype.card (H n k r)
  have hp : p = (n+k+1)*((n+k+1)*(r+1)) := by simp [p,V]
  have hv : n+k+1 ≤ p := by rw [hp]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have hr : r+1 ≤ p := by
    rw [hp]; exact (Nat.le_mul_of_pos_left _ (by omega : 0 < n+k+1)).trans
      (Nat.le_mul_of_pos_left _ (by omega))
  have hw : (game g k r).W univ ≤ 2 * (p*(k-1)) := by
    rw [weight]
    have ht := Nat.le_mul_of_pos_right p (show 0 < k-1 by omega)
    change n+k+1 + p*(k-1) ≤ _; omega
  calc
    _ ≤ r * (2 * (p*(k-1))) := Nat.mul_le_mul_left _ hw
    _ = 2 * (p * (r * (k-1))) := by ring
    _ ≤ 2 * (p * ((p-1) * (k-1))) := by gcongr; omega
    _ ≤ 4 * (game g k r).Q univ := by
      have h : p * ((p-1)*(k-1)) ≤ 2 * (game g k r).Q univ := helperCharge g k r
      omega

theorem gap (hk : 2 ≤ k) {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1) (hr : 12*c < (1-c)*r) :
    c * (game g k r).B < (game g k r).M := by
  let G := game g k r
  have hw : (k:ℝ) ≤ G.W univ := by exact_mod_cast k_le g k r
  have hp : 0 < (G.W univ : ℝ) := by
    exact Nat.cast_pos.mpr (lt_of_lt_of_le (by omega : 0 < k) (k_le g k r))
  have ha : (r:ℝ) * G.W univ ≤ 4*(G.Q univ : ℝ) := by exact_mod_cast amplification g hk r
  change c * (G.B : ℝ) < G.M
  rw [Game.B,Game.M]; push_cast
  change c * (3 * (G.W univ : ℝ) + G.Q univ + k) < (G.W univ : ℝ) + G.Q univ
  linarith only [mul_lt_mul_of_pos_right hr hp,mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hc'.le),
    mul_le_mul_of_nonneg_left hw hc,mul_pos (sub_pos.mpr hc') hp]
end Graph
end SignedRepair
