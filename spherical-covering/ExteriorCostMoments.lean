module

public import ExteriorCostRecurrence
public import ExteriorCostRing

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.FieldCost
open C16

/-! Store the rows newest first. Each step reads the row two orders back
and scans left to right, so no moment is defined by a branching recursion.
Two units at scale 2^64 cover the truncation residual of each recurrence;
the jet operations account separately for their own arithmetic errors. -/

namespace Jet

def firstMoment (χ r z : Jet) : Jet := (r-χ*z).inflate 2

def scanMoments (χ r : Jet) (prev : List Jet) : ℕ → ℕ → Jet → List Jet
  | 0, _, z => [z]
  | n+1, j, z =>
    let next := (r.scale (j+1) * prev[j]?.getD 0 - χ*z).inflate 2
    z :: scanMoments χ r prev n (j+1) next

def momentRows (t χ a b c : Jet) (h : ℕ → ℤ) : ℕ → List (List Jet)
  | 0 => [[b, firstMoment χ ((1-t).inv (h 1) 2) b], [a]]
  | m+1 =>
    let rows := momentRows t χ a b c h m
    let prev := rows[1]?.getD []
    let r := (1+t.scale m).inv (h (m+2)) 1
    let tr := t*r
    let z := (((1-tr)*prev[0]?.getD 0 - tr*χ)*c).inflate 2
    (z :: scanMoments χ r prev (m+1) 0 (firstMoment χ r z)) :: rows

/-- Recover the moment triangle through order 29 from its first two seeds.
The packed candidates `d` and `h m` target the reciprocals of `1-τ*x²`
and `1+(m-2)*τ` respectively, with `1 ≤ m ≤ 29`. -/
def moments (t χ a b : Jet) (d : ℤ) (h : ℕ → ℤ) : ℕ → ℕ → Jet :=
  let rows := momentRows t χ a b ((1-t*(χ*χ)).inv d 2) h 28
  fun m j => (rows[29-m]?.getD [])[j]?.getD 0

end Jet
open Jet (firstMoment scanMoments momentRows)

variable {s : Strip} {τ x w u v ν X Y : ℝ} {t χ a b c r z : Jet} {m : ℕ}

private lemma Jet.Holds.remainder {p : Jet} {y y' : ℝ} (hp : Jet.Holds X Y p y)
    (he : |y'-y| ≤ 1/10^19) : Jet.Holds X Y (p.inflate 2) y' :=
  hp.inflate (he.trans (by norm_num [Jet.unit]))

private lemma Jet.Holds.reciprocal {p : Jet} {y : ℝ} (hp : Jet.Holds X Y p y)
    (k : ℤ) {cap : ℕ} (hy : 0 < y) (hc : 1 ≤ (cap:ℝ)*y) :
    Jet.Holds X Y (p.inv k cap) y⁻¹ := by
  rw [← one_div]
  exact hp.inv k hy.ne' (by rw [abs_of_pos (one_div_pos.mpr hy), div_le_iff₀ hy]; exact hc)

private lemma Cell.holds_firstMoment (hc : Cell s τ x w u v ν) (hx : Jet.Holds X Y χ x)
    (hm : m+1 ≤ 29) (hr : Jet.Holds X Y r (1+((m:ℝ)-1)*τ)⁻¹)
    (hz : Jet.Holds X Y z (approxM τ u v x (m+1) 0)) :
    Jet.Holds X Y (firstMoment χ r z) (approxM τ u v x (m+1) 1) :=
  (hr.sub (hx.mul hz)).remainder (hc.approxM_one hm)

private lemma Cell.holds_scanMoments (hc : Cell s τ x w u v ν) (hx : Jet.Holds X Y χ x)
    (hm : m+2 ≤ 29) (hr : Jet.Holds X Y r (1+(m:ℝ)*τ)⁻¹) {prev : List Jet}
    (hp : ∀ j ≤ m, Jet.Holds X Y (prev[j]?.getD 0) (approxM τ u v x m j))
    (n j : ℕ) (hn : j+n = m+1) (hz : Jet.Holds X Y z (approxM τ u v x (m+2) (j+1))) :
    ∀ i ≤ n, Jet.Holds X Y ((scanMoments χ r prev n j z)[i]?.getD 0)
      (approxM τ u v x (m+2) (j+1+i)) := by
  induction n generalizing j z with
  | zero =>
    intro i hi
    obtain rfl := Nat.eq_zero_of_le_zero hi
    exact hz
  | succ n ih =>
    rintro (_ | i) hi
    · exact hz
    rw [scanMoments, List.getElem?_cons_succ, show j+1+(i+1) = j+1+1+i by omega]
    refine ih (j+1) (by omega) ?_ i (by omega)
    have hj : j ≤ m := by omega
    have hs := hr.scale (j+1)
    rw [Int.cast_add, Int.cast_natCast, Int.cast_one] at hs
    exact ((hs.mul (hp j hj)).sub (hx.mul hz)).remainder (hc.approxM_pair hm hj)

private lemma Cell.holds_momentRows (hc : Cell s τ x w u v ν) (ht : Jet.Holds X Y t τ)
    (hx : Jet.Holds X Y χ x) (ha : Jet.Holds X Y a (approxM τ u v x 0 0))
    (hb : Jet.Holds X Y b (approxM τ u v x 1 0)) (hd : Jet.Holds X Y c (1-τ*x^2)⁻¹)
    (h : ℕ → ℤ) (n : ℕ) (hn : n+1 ≤ 29) :
    ∀ m ≤ n+1, ∀ j ≤ m, Jet.Holds X Y
      (((momentRows t χ a b c h n)[n+1-m]?.getD [])[j]?.getD 0) (approxM τ u v x m j) := by
  induction n with
  | zero =>
    intro m hm j hj
    interval_cases m
    · obtain rfl := Nat.eq_zero_of_le_zero hj
      exact ha
    interval_cases j
    · exact hb
    apply hc.holds_firstMoment hx (by decide : 0+1 ≤ 29) _ hb
    rw [Nat.cast_zero, zero_sub, neg_one_mul, ← sub_eq_add_neg]
    exact (Jet.Holds.one.sub ht).reciprocal (h 1) (by linarith [hc.inv_dim.2])
      (by push_cast; linarith [hc.inv_dim.2])
  | succ n ih =>
    intro m hm j hj
    have ih' := ih (by omega)
    rw [momentRows]
    by_cases he : m = n+2
    · subst m
      rw [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      have hp := ih' n (by omega)
      rw [show n+1-n = 1 by omega] at hp
      have ht₀ := hc.inv_dim.1
      have hs := ht.scale n
      rw [Int.cast_natCast] at hs
      have hr := (Jet.Holds.one.add hs).reciprocal (h (n+2)) (cap := 1) (by positivity)
        (by rw [Nat.cast_one, one_mul]; exact le_add_of_nonneg_right (by positivity))
      have htr := ht.mul hr
      have hz := (((Jet.Holds.one.sub htr).mul (hp 0 (Nat.zero_le _))).sub
        (htr.mul hx)).mul hd
      have he := hc.approxM_zero hn
      rw [div_eq_mul_inv, mul_right_comm τ x] at he
      have hz' := hz.remainder he
      cases j with
      | zero => exact hz'
      | succ j =>
        rw [List.getElem?_cons_succ]
        have h₁ := hc.holds_firstMoment hx hn (r := (1+t.scale n).inv (h (n+2)) 1)
          (by rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]; exact hr) hz'
        simpa only [zero_add, add_comm 1 j] using
          hc.holds_scanMoments hx hn hr hp (n+1) 0 (zero_add _) h₁ j (by omega)
    · rw [show n+1+1-m = (n+1-m)+1 by omega, List.getElem?_cons_succ]
      exact ih' m (by omega) j hj

theorem Cell.holds_moments (hc : Cell s τ x w u v ν) (ht : Jet.Holds X Y t τ)
    (hx : Jet.Holds X Y χ x) (ha : Jet.Holds X Y a (approxM τ u v x 0 0))
    (hb : Jet.Holds X Y b (approxM τ u v x 1 0)) (d : ℤ) (h : ℕ → ℤ) :
    ∀ m ≤ 29, ∀ j ≤ m, Jet.Holds X Y (Jet.moments t χ a b d h m j) (approxM τ u v x m j) := by
  have hsq : x^2 ≤ 4 := by
    have h₂ : |x| ≤ 2 := abs_le.mpr
      ⟨le_trans (by cases s <;> norm_num [Roots.Table.row]) hc.abscissa.1,
       hc.abscissa.2.le.trans (by cases s <;> norm_num [Roots.Table.row])⟩
    simpa only [sq_abs, show (2:ℝ)^2 = 4 by norm_num] using
      pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  have htx := mul_le_mul hc.inv_dim.2 hsq (sq_nonneg _) (by norm_num)
  have hp := Jet.Holds.one.sub (ht.mul (hx.mul hx))
  rw [← sq] at hp
  exact hc.holds_momentRows ht hx ha hb
    (hp.reciprocal d (cap := 2) (by linarith) (by push_cast; linarith)) h 28 (by decide)

end SphericalCovering.AngularLoss.Exterior.FieldCost
