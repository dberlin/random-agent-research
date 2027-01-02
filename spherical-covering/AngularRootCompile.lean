module

public import AngularRootColumn

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Expansion
open Finset ChartGaussian.Moments.Mass.Taylor
open JetBall (zero one has_zero has_one fraction has_fraction)

namespace Stream

def sum (f : ℕ → Stream) : ℕ → Stream
  | 0 => constant zero
  | k+1 => (sum f k).add (f k)

lemma sum_has {f : ℕ → Stream} {p : ℕ → Column} {k : ℕ}
    (h : ∀ i ∈ range k, (f i).Has (p i)) : (sum f k).Has (fun l => ∑ i ∈ range k, p i l) := by
  induction k with
  | zero => simp only [range_zero,sum_empty]; exact fun _ => has_zero
  | succ k ih =>
    simp only [sum,sum_range_succ]
    exact (ih fun i hi => h i (range_mono (Nat.le_succ _) hi)).add (h k (by simp))

lemma Has.sub {a b : Stream} {p q : Column} (h : a.Has p) (k : b.Has q) :
    (a.add b.neg).Has (fun i => p i-q i) := by simpa only [sub_eq_add_neg] using h.add k.neg

end Stream

def coeff (a : List ℤ) (i : ℕ) := fraction (a[i]?.getD 0) scale

def power : ℕ → JetBall
  | 0 => one
  | j+1 => (power j).mul (root.byNat 46)

lemma power_at (j : ℕ) : (power j).Has ((Real.sqrt 6.5 / (46:ℝ))^j) := by
  induction j with
  | zero => rw [power,pow_zero]; exact has_one
  | succ j ih =>
    rw [power,pow_succ]
    exact ih.mul (root_at.byNat (by decide : 0 < 46))

def piece (a b z i j : ℕ) (dx : Bool) :=
  let v := (power j).times (i.choose j)
  (momentPacket (i+a-j) (j+b) (z+(i-j)) dx).mul v

def compile (h : List ℤ) (a b z : ℕ) (dx : Bool) :=
  Stream.sum (fun i => (Stream.sum (piece a b z i · dx) (i+1)).mul (coeff h i)) 31

lemma compile_at (h : List ℤ) {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) (z : ℕ) (dx : Bool) :
    (compile h a b z dx).Has (expand 46 6.5 30 (coefficients h) a b z dx) := by
  apply Stream.sum_has
  intro i hi
  apply Stream.Has.mul _ (has_fraction _ (by decide : 0 < scale))
  apply Stream.sum_has
  intro j hj
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  have h₀ := moment_at (by omega : i+a-j ≤ 31) (by omega : j+b ≤ 31) (z+(i-j)) dx
  rw [show i+a-j+(j+b) = i+a+b by omega] at h₀
  have h₁ := (power_at j).times (i.choose j)
  rw [mul_comm] at h₁
  exact h₀.mul h₁

def base (dx : Bool) := (guidePacket dx).mul (fraction price scale)

def core (dx : Bool) :=
  let v := (fraction 45 46).mul root
  let h := (compile hRow 1 0 1 dx).add ((compile hRow 0 1 0 dx).mul v).neg
  (base dx).add h.neg

def priceStream := (core false).add (momentPacket 0 0 0 false).neg

def partialStream := ((core true).add ((compile cRow 1 0 0 false).mul root).neg).add
  (momentPacket 0 0 0 true).neg

def balanceStream := ((compile cRow 0 1 0 false).mul root).add (compile bRow 0 0 0 false).neg

private lemma core_has (dx : Bool) : (core dx).Has (fun l => proposal.L*guide 46 6.5 dx l -
    (expand 46 6.5 30 proposal.H 1 0 1 dx l -
    (1-1/((46:ℕ):ℝ))*Real.sqrt 6.5*expand 46 6.5 30 proposal.H 0 1 0 dx l)) := by
  have v : (fraction 45 46).Has (1-1/((46:ℕ):ℝ)) := by
    convert has_fraction 45 (by decide : 0 < 46) using 1; norm_num
  exact ((guide_at dx).mul (has_fraction price (by decide : 0 < scale))).sub
    ((compile_at hRow (a := 1) (b := 0) le_rfl (by decide) 1 dx).sub
      ((compile_at hRow (a := 0) (b := 1) (by decide) le_rfl 0 dx).mul (v.mul root_at)))

theorem price_has : priceStream.Has (first 46 6.5 proposal.L 30 proposal.H) :=
  (core_has false).sub (moment_at (d := 0) (j := 0) (by decide) (by decide) 0 false)

theorem partial_has : partialStream.Has (second 46 6.5 proposal.L 30 proposal.H proposal.C) :=
  ((core_has true).sub ((compile_at cRow (a := 1) (b := 0) le_rfl (by decide) 0 false).mul root_at)).sub
    (moment_at (d := 0) (j := 0) (by decide) (by decide) 0 true)

theorem balance_has : balanceStream.Has (third 46 6.5 30 proposal.C proposal.B) :=
  ((compile_at cRow (a := 0) (b := 1) (by decide) le_rfl 0 false).mul root_at).sub
    (compile_at bRow (a := 0) (b := 0) (by decide) (by decide) 0 false)

end SphericalCovering.AngularLoss.AngularRoot.Cell.Expansion
