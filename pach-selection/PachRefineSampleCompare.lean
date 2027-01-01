module

public import PachRefineSampleLoss
public import PachRefineSamplePower
public import PachRefineSampleSchedule
public import PachRefineSampleFinite

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Finset Real WithLp
attribute [local instance] Stable.fin Stable.ne
variable {d k : ℕ} {e ε c C : ℝ}

def centerRadius (d : ℕ) := (d:ℝ)^(-2/5:ℝ)
def floorPower (e : ℝ) := 1/4-e/2
def narrowPower (e : ℝ) := (1/6-e)/2+e/4

def comparisonAt (d : ℕ) (e c C : ℝ) : Prop :=
  ∀ (κ : Fin d → Type) [∀ i, Fintype (κ i)] (Q : ∀ i, κ i → Mat d)
    (y : ∀ i, κ i → Vec d) (L : ∀ i, κ i → ℝ),
    Lists Q y L (4*centerRadius d) → Comparison Q y (4*centerRadius d) (floorPower e)
      (narrowPower e) ((4*centerRadius d)^(1/6-e)) c C

lemma scheduled_bill {m G : ℝ} (S : PowerSchedule (k+1) e c)
    (he : 0 < e) (small : e < 1/100) (hε : e ≤ ε)
    (gain : m/4-4*C*((k+1:ℕ):ℝ)^(exponent ε) ≤ G) :
    totalBill (k+1:ℕ) (volumeFloor k) (ballKappa (k+1)) (2*retained (4*C+5) ε k)
      (((k+1:ℕ):ℝ)^(exponent ε)+m/4) ≤ exp G := by
  have large : 4 ≤ ((k+1:ℕ):ℝ) := by exact_mod_cast (by have := S.large; omega : 4 ≤ k+1)
  have hx := S.hx
  have absorb := S.absorb
  unfold volumeFloor
  rw [Nat.cast_add_one] at gain large hx absorb ⊢
  exact bill_retained large hx he small hε absorb gain

lemma scale_row {κ : Fin d → Type} (y : ∀ i, κ i → Vec d) (hd : 1 ≤ (d:ℝ))
    (he : 0 < e) (small : e < 1/100) (i : Fin d) :
    (floorRadius y (4*centerRadius d) (floorPower e) i)⁻¹ ≤ (d:ℝ) := by
  refine (inverse_floor hd (show 0 ≤ floorPower e by unfold floorPower; linarith) (le_max_right _ _)).trans ?_
  have h : 2*floorPower e/5 ≤ 1 := by unfold floorPower; linarith
  simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hd h

lemma compared_retention {Ω : Fin (k+1) → Type} [∀ i, Fintype (Ω i)]
    {X : ∀ i, Ω i → Vec (k+1)} {p : ∀ i, Ω i → ℝ}
    (he : 0 < e) (small : e < 1/100) (hε : e ≤ ε) (hc : 0 < C)
    (S : PowerSchedule (k+1) e c) (T : ShiftSchedule k) (compare : comparisonAt (k+1) e c C)
    (P : ∀ i, Pack (X i) (p i) (centerRadius (k+1)))
    (hp : ∀ i j, 0 ≤ p i j) (hs : ∀ i, ∑ j, p i j = 1)
    (unit : ∀ i j, ‖toLp 2 (X i j)‖ = 1) (det : ∀ J, (matrix X J).det ≠ 0)
    (iso : ∑ i, frameMoment (p i) (X i) = 1) :
    ∃ U : ∀ i, Finset (Ω i), (∀ i, retained (4*C+5) ε k ≤ ∑ j ∈ U i, p i j) ∧ HasCommonRay X U := by
  let x := ((k+1:ℕ):ℝ)
  let y := fun i => (P i).y
  let δ := 4*centerRadius (k+1)
  let m := ((narrow y δ (narrowPower e)).card:ℝ)
  have hd : 4 ≤ x := by unfold x; exact_mod_cast (by have := S.large; omega : 4 ≤ k+1)
  have one : 1 ≤ x := by linarith
  have rp : 0 < centerRadius (k+1) := by unfold centerRadius; positivity
  have large : 2 ≤ centerRadius (k+1)*x := large_radius hd
  have sm : centerRadius (k+1) ≤ 1 := by unfold centerRadius; linarith only [S.small]
  have fp : 0 ≤ floorPower e := by unfold floorPower; linarith
  have lp : 0 ≤ narrowPower e := by unfold narrowPower; linarith
  have nonneg : 0 ≤ m := by unfold m; positivity
  have high : m ≤ x := by
    exact Nat.cast_le.mpr ((Finset.card_le_univ (narrow y δ (narrowPower e))).trans_eq (Fintype.card_fin _))
  have lists := packLists P (show 2 ≤ x by linarith) large hs unit iso
  obtain ⟨ρ,lawρ,bound⟩ := compare (fun i => (P i).I) (fun i => (P i).Q) y (fun i => (P i).L) lists
  have gain := branch_payment one hc he small hε nonneg high S.rise (paidLog y δ (floorPower e))
  have cost := scheduled_bill S he small hε gain
  have tail := depth_bounds hd S.hx
  have size := displacement one nonneg he small hε S.absorb T.trim.ha T.upper tail.2
  obtain ⟨U,weight,common⟩ := finite_retention P (depth x) hd T.hb T.gap T.cap large sm T.pos
    T.volumeLower T.trim tail.1 hp hs unit det ρ lawρ bound
    (floor_scale_pos y (show 0 < δ from mul_pos (by norm_num) rp) (floorPower e))
    (packed_scale_upper P (Nat.succ_pos _) unit rp S.small fp) (scale_row y one he small)
    (energy_floor y one fp lp) (show 0 ≤ x^(exponent ε)+m/4 by positivity) size
    (mul_pos (by norm_num) (retained_pos (4*C+5) ε k)) cost
  exact ⟨U,fun i => (show retained (4*C+5) ε k = 2*retained (4*C+5) ε k/2 by ring).le.trans
    (weight i),common⟩

end PachSelection.Refine
