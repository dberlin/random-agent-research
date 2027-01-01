module
public import SmallLowerLegal

@[expose] public section
noncomputable section
namespace PartialComposition.SmallError
open Finset Spectral Round
open scoped Classical

variable {ι : Type} [Fintype ι] {J : ι → Type} [∀ i, Fintype (J i)]
  {g : (i : ι) → Promise (Cube (J i))} {f : Promise (Cube ι)}
  {r n D k j : ℕ} {ε : ℝ}

/-- The minimum-scale case uses just one representative from each of the two
legal fibers per block. This argument preserves the requested error exactly. -/
theorem restrict_cost (P : System g r) {p : Blocks J → ℝ}
    (h : Approx (blocks J) (composition f g) D p (1-2*ε)) : cost (ordinary ι) f ε ≤ D := by
  have e (i : ι) (s : Bool) : ∃ y,g i y=some s := by
    by_contra! missing
    have mass := (P i).selected_total s
    rw [sum_eq_zero (fun y _ => (P i).selected_support s _ (missing y))] at mass
    exact zero_ne_one mass
  choose u t using e
  let v := fun (z : Cube ι) i => u i (z i)
  have sub : ∀ i,Deg (ordinary ι).coord 1 (fun z => (blocks J).coord i (v z)) := by
    intro i
    let y := fun s => bit i.2 (u i.1 s)
    convert (Deg.constant (d:=1) ((y true+y false)/2)).add
      ((Deg.var (x:=(ordinary ι).coord) i.1).smul ((y true-y false)/2)) using 1
    funext z
    change y (z i.1) = _+_*sgn (z i.1)
    cases z i.1 <;> simp [sgn] <;> ring
  have d := h.1.subst v sub
  rw [mul_one] at d
  apply attained_le (p:=fun z => p (v z))
  refine ⟨d,fun z => h.2.1 _,fun z w legal => h.2.2 _ _ ?_⟩
  exact (complete_value f (x:=v z) (z:=z) (fun i => t i _)).trans legal

/-- Choose j+1 = ceil(d/3). A Taylor polynomial retaining the terms through j
would give a degree-3j approximant, contradicting the definition of d. -/
theorem scale_price (P : System g r) {p : Blocks J → ℝ}
    (h : Approx (blocks J) (composition f g) D p (1-2*ε)) (hε : 0 < ε) (he : ε ≤ 1/3)
    (fit : digits ε ≤ k * cost (ordinary ι) f ε) (l : 0 < n)
    (scale : 16384 * 2^(3*k) * n ≤ r) : cost (ordinary ι) f ε * n ≤ 3*D := by
  let d := cost (ordinary ι) f ε
  change d*n ≤ 3*D
  by_cases zero : d = 0
  · simp [zero]
  let t := (d-1)/3
  have lo : 3*t < d := by unfold t; omega
  have hi : d ≤ 3*(t+1) := by unfold t; omega
  have fits : digits ε ≤ 3*k*(t+1) := by
    calc
      _ ≤ k*d := fit
      _ ≤ k*(3*(t+1)) := Nat.mul_le_mul_left k hi
      _ = _ := by ring
  have high : n*(t+1) ≤ D := by
    apply Nat.le_of_not_lt
    intro small
    exact lo.not_ge (recovered P h hε he l scale small.le fits)
  calc
    _ ≤ 3*(t+1)*n := Nat.mul_le_mul_right n hi
    _ = 3*(n*(t+1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ high

theorem all_scales (P : System g r) {p : Blocks J → ℝ}
    (h : Approx (blocks J) (composition f g) D p (1-2*ε)) (hε : 0 < ε) (he : ε ≤ 1/3)
    (fit : digits ε ≤ k * cost (ordinary ι) f ε) :
    cost (ordinary ι) f ε * r ≤ (6 * (16384 * 2^(3*k))) * D := by
  let w := 16384 * 2^(3*k)
  have wp : 0 < w := by unfold w; positivity
  by_cases big : w ≤ r
  · let q := r / w
    have pos : 0 < q := Nat.div_pos big wp
    have scale : w*q ≤ r := Nat.mul_div_le _ _
    have price := scale_price P h hε he fit pos scale
    have hi : r ≤ w*q*2 := by
      have hit : r < w*(q+1) := Nat.lt_mul_div_succ r wp
      have low : w ≤ w*q := by simpa using Nat.mul_le_mul_left w (show 1 ≤ q from pos)
      rw [Nat.mul_add,mul_one] at hit
      omega
    calc
      _ ≤ cost (ordinary ι) f ε * (w*q*2) := Nat.mul_le_mul_left _ hi
      _ = (cost (ordinary ι) f ε * q) * (w*2) := by ring
      _ ≤ 3*D * (w*2) := Nat.mul_le_mul_right _ price
      _ = 6*w*D := by ring
  · have cap : r ≤ 6*w := by omega
    rw [Nat.mul_comm _ D]
    exact Nat.mul_le_mul (restrict_cost P h) cap

end PartialComposition.SmallError
