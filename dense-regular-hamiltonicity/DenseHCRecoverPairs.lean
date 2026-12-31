module

public import DenseHCWalkGrowth
public import DenseHCWalkTrial
public import DenseHCDistance

@[expose] public section

namespace DenseHC.Factor.Walk
open Approx Circuit Finset
open scoped Classical

variable {V I : Type} [Fintype V] [Nonempty V] {R : DGraph V} {p : Labels V I}
  {u v τ c α ε : ℝ} {k : ℕ}

def agrees (p : Labels V I) : DGraph V := fun i j => p.row i = p.col j

theorem classify {δ β : ℝ} (hp : 0 < β) (gap : ∀ i j, p.row i = p.col j → β ≤ odd (internal R p) k i j)
    (A : DGraph V) (W : Flow V)
    (close : (2 * (k : ℝ) + 1) * distance A (internal R p) ≤ β / 4 * (δ / 2 * (Nat.card V : ℝ)^2))
    (good : entries (fun i j => β / 4 ≤ |W i j - odd A k i j|) ≤ δ / 2 * (Nat.card V : ℝ)^2) :
    distance (fun i j => β / 2 ≤ W i j) (agrees p) ≤ δ * (Nat.card V : ℝ) ^ 2 := by
  let F := fun i j => β / 4 ≤ |odd A k i j - odd (internal R p) k i j|
  let T := fun i j => β / 4 ≤ |W i j - odd A k i j|
  have small : entries F ≤ δ / 2 * (Nat.card V : ℝ)^2 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < β / 4)
    refine le_trans ?_ ((odd_stability _ _ _).trans close)
    rw [entries_sum,mul_sum]
    apply sum_le_sum; intro i _
    rw [mul_sum]
    apply sum_le_sum; intro j _
    by_cases bad : F i j
    · rw [ind,ite_eq_left bad,mul_one]; exact bad
    · rw [ind,ite_eq_right bad,mul_zero]; exact abs_nonneg _
  have all : distance (fun i j => β / 2 ≤ W i j) (agrees p) ≤ entries T + entries F := by
    rw [distance,entries_pair,entries_pair,entries_pair]
    apply size_union_le
    rintro ⟨i,j⟩ h
    by_contra! no
    have h₁ := abs_lt.mp (lt_of_not_ge (show ¬ T i j from no.1))
    have h₂ := abs_lt.mp (lt_of_not_ge (show ¬ F i j from no.2))
    apply h
    constructor
    · intro le
      by_contra ne
      linarith only [le,h₁.2,h₂.2,odd_support R p k i j ne]
    · intro eq; linarith only [h₁.1,h₂.1,gap i j eq]
  change entries T ≤ _ at good
  linarith only [all,small,good]

end DenseHC.Factor.Walk

namespace DenseHC.Factor.Design
open Walk Approx Circuit
open scoped Classical

variable {α : ℝ} (d : Design α)

/-- All tolerances here precede the order, degree and graph. Each scale has
one circuit valid simultaneously for every possible target of the estimate. -/
theorem recover_pairs (j : ℕ) {δ : ℝ} (dp : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℕ, ∀ n : ℕ, 0 < n →
      ∀ {X : Type} {S : Env X} {A : X → DGraph (Fin n)}, Ready S → Matrix S A →
      ∃ T B, Spent S T (C * n ^ 2) ∧ Matrix T B ∧
        ∀ x {G R D k} {p : Labels (Fin n) (Fin k)} {g}, d.Target G R D j ε p g →
          Regular R D → α * n ≤ D → distance (A x) R ≤ ε * (n : ℝ)^2 →
          distance (B x) (agrees p) ≤ δ * (n : ℝ)^2 := by
  let u := d.c * scale j
  have up : 0 < u := mul_pos d.small (scale_pos j)
  have ap := d.density
  let v := min u (α * u / 4)
  have vp : 0 < v := lt_min up (by positivity)
  obtain ⟨t,time⟩ := exists_nat_gt (2 / u)
  let β := (v*v)^t
  have bp : 0 < β := by unfold β; positivity
  let ε := min (u / 4) ((β * δ / 16) / (2 * (t : ℝ) + 1))
  have ep : 0 < ε := lt_min (by positivity) (by positivity)
  obtain ⟨r,rp,all⟩ := simultaneous (by positivity : 0 < β / 4) (by positivity : 0 < δ / 2)
  refine ⟨ε,ep,r*(2*t)+(24*r+14),?_⟩
  intro n hn X S A ready matrixA
  let _ : NeZero n := ⟨hn.ne'⟩
  obtain ⟨trial⟩ := trials (V := Fin n) t
  obtain ⟨tapes,good⟩ := all (Fin n) trial
  obtain ⟨T,paid,out⟩ := estimate_wire trial tapes ready matrixA rp (β / 2)
  rw [Fintype.card_fin] at paid
  refine ⟨T,_,paid,out,?_⟩
  intro x G R D k p g target reg deg close
  have card : Nat.card (Fin n) = n := by simp
  have nd := (mul_pos ap (show (0 : ℝ) < n by positivity)).trans_le deg
  have off : Flow.crossing (normalized R D) p ≤ ε * Nat.card (Fin n) := by rw [card]; exact target.off
  have ve : ε + v / α ≤ u / 2 := by
    have le : v / α ≤ u / 4 := (div_le_iff₀ ap).mpr (by
      linarith only [show v ≤ α * u / 4 from min_le_right _ _])
    linarith only [le,show ε ≤ u / 4 from min_le_left _ _]
  have tc : d.τ ≤ d.c := by linarith only [d.margin,d.small]
  have uc : u ≤ d.c := mul_le_of_le_one_right d.small.le (target.scale_le.trans d.tiny.le)
  have h := mix reg ap (by rw [card]; exact deg) nd off target.blocks vp (min_le_left _ _) uc d.tau tc ve
  refine le_trans ?_ (show δ * (Nat.card (Fin n) : ℝ)^2 ≤ δ * (n : ℝ)^2 by rw [card])
  refine classify bp (h.saturate t ((div_lt_iff₀ up).mp time)) (A x) _ ?_ (good (A x))
  have le := internal_distance (A x) nd off
  have du : (D : ℝ) ≤ Nat.card (Fin n) := Nat.cast_le.mpr reg.atMost
  have step := mul_le_mul_of_nonneg_right du (mul_nonneg ep.le (Nat.cast_nonneg (Nat.card (Fin n))))
  have close' : distance (A x) R ≤ ε * (Nat.card (Fin n) : ℝ)^2 := by rw [card]; exact close
  have b : distance (A x) (internal R p) ≤ 2 * ε * (Nat.card (Fin n) : ℝ)^2 := by
    linarith only [le,close',step]
  have ratio : ε * (2 * (t : ℝ) + 1) ≤ β * δ / 16 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  linarith only [mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 2 * (t : ℝ) + 1),
    mul_le_mul_of_nonneg_right ratio (sq_nonneg (Nat.card (Fin n) : ℝ))]

end DenseHC.Factor.Design
