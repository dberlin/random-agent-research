module

public import AngularRootColumn
import all AngularRootStream

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Expansion
open Exterior.C14 ChartGaussian.Moments.Mass.Taylor
open ChartHighQuotient (rat rat_at)
open Exterior.C16 (Gcoef)

variable {d j l count : ℕ} {p : Column}

/-- Coefficients in the exit coordinate `y = x/3.5`. The factor `49/184`
is the square of this radius divided by the dimension. -/
def exitNum (d j l : ℕ) := 49*(45+d+l)*(j+l+1)
def exitDen (l : ℕ) := 184*(l+2)*(l+1)

private noncomputable def power (p : Column) (l : ℕ) := p l * (3.5:ℝ)^l

private lemma advance_power (hp : Steps d j p) (l : ℕ) :
    power p (l+2) = power p l * exitNum d j l / exitDen l := by
  rw [power,hp l,pow_add,power]
  unfold ratio invDim exitNum exitDen
  push_cast
  field_simp
  ring

private lemma shrink (hd : d ≤ 31) (hj : j ≤ 31) (hp : Steps d j p) (hl : 125 ≤ l) :
    |power p (l+2)| ≤ |power p l| := by
  have h : exitNum d j l ≤ exitDen l := by
    unfold exitNum exitDen
    apply le_trans (b := 49*(45+31+l)*(31+l+1))
    · gcongr
    nlinarith [Nat.mul_le_mul_right l hl]
  rw [advance_power hp,abs_div,abs_mul,Nat.abs_cast,Nat.abs_cast,
    div_le_iff₀ (by unfold exitDen; positivity)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (abs_nonneg _)

private lemma cap_has (hd : d ≤ 31) (hj : j ≤ 31) (hp : Steps d j p) (hl : 125 ≤ l)
    {a b : JetBall} (ha : a.Has (power p l)) (hb : b.Has (power p (l+1))) (i : ℕ) :
    (Stream.cap a b).Has (if l+i < 1122 then power p (l+i) else 0) := by
  have h (k : ℕ) : |(JetBall.scale:ℝ) * power p (l+k)| ≤
      ((max (a.mid.natAbs+a.err) (b.mid.natAbs+b.err):ℕ):ℝ) := by
    rw [Nat.cast_max]
    induction k using Nat.twoStepInduction with
    | zero => exact (Stream.bound ha).trans (le_max_left _ _)
    | one => exact (Stream.bound hb).trans (le_max_right _ _)
    | more k ih _ =>
      rw [← Nat.add_assoc,abs_mul]
      rw [abs_mul] at ih
      exact (mul_le_mul_of_nonneg_left (shrink hd hj hp (hl.trans (Nat.le_add_right l k)))
        (abs_nonneg _)).trans ih
  rw [JetBall.Has,Stream.cap,Int.cast_zero,sub_zero]
  split
  · exact h i
  rw [mul_zero,abs_zero]
  exact Nat.cast_nonneg _

def exitRun (d j : ℕ) : ℕ → ℕ → JetBall → JetBall → Stream
  | 0, _, a, b => .constant (Stream.cap a b)
  | k+1, l, a, b => .cons a (exitRun d j k (l+1) b ((a.times (exitNum d j l)).byNat (exitDen l)))

private lemma exitRun_has (hd : d ≤ 31) (hj : j ≤ 31) (hp : Steps d j p)
    (k : ℕ) (hl : 125 ≤ l+k) (hu : l+k ≤ 1122) {a b : JetBall}
    (ha : a.Has (power p l)) (hb : b.Has (power p (l+1))) :
    (exitRun d j k l a b).Has (fun i => if l+i < 1122 then power p (l+i) else 0) := by
  induction k generalizing l a b with
  | zero => exact cap_has hd hj hp hl ha hb
  | succ k ih =>
    intro i
    cases i with
    | zero =>
      simp only [Nat.add_zero,ite_eq_left (by omega : l < 1122)]
      exact ha
    | succ i =>
      have hc : ((a.times (exitNum d j l)).byNat (exitDen l)).Has (power p (l+2)) := by
        rw [advance_power hp]
        exact (ha.times _).byNat (by unfold exitDen; positivity)
      have h := ih (l := l+1) (by omega) (by omega) hb hc i
      simp only [show l+1+i = l+i.succ by omega] at h
      exact h

/-- Store only the requested prefix. The first two omitted parity terms
bound the entire remaining finite model, including its zero extension. -/
def exitPacket (d j count : ℕ) (seed : ℕ → JetBall) : Stream :=
  exitRun d j count 0 (seed 0) ((seed 1).mul (rat (7/2)))

lemma exitPacket_has (hd : d ≤ 31) (hj : j ≤ 31) (hl : 125 ≤ count) (hu : count ≤ 1122)
    (hp : Steps d j p) {seed : ℕ → JetBall} (ha : ∀ l, (seed l).Has (p l)) :
    (exitPacket d j count seed).Has (fun l => if l < 1122 then p l * (3.5:ℝ)^l else 0) := by
  have h₀ : (seed 0).Has (power p 0) := by simpa only [power,pow_zero,mul_one] using ha 0
  have h₁ : ((seed 1).mul (rat (7/2))).Has (power p 1) := by
    simpa only [power,pow_one,Rat.cast_div,Rat.cast_ofNat,show (3.5:ℝ) = 7/2 by norm_num] using
      (ha 1).mul (rat_at (7/2))
  simpa only [exitPacket,power,Nat.zero_add] using
    exitRun_has hd hj hp count (l := 0) (by omega) (by omega) h₀ h₁

def exitMomentStream (d j count : ℕ) : Stream :=
  exitPacket d j count (fun l => starting (coefficient (invDim 46) d j l))

lemma exitMomentStream_has (hd : d ≤ 31) (hj : j ≤ 31) (hl : 125 ≤ count) (hu : count ≤ 1122) :
    (exitMomentStream d j count).Has
      (fun l => if l < 1122 then coef 46 (d+j) j l * (3.5:ℝ)^l else 0) := by
  apply exitPacket_has hd hj hl hu (moment_steps _ _)
  intro l
  rw [← coefficient_eval (by norm_num : 3 < ((46:ℕ):ℝ))]
  exact starting_at _

def exitMoment (d j : ℕ) : Stream := exitMomentStream d j 256

def exitGuide : Stream := exitPacket 0 0 256 (fun l => rat (Gcoef (invDim 46) l))

lemma exitMoment_has (hd : d ≤ 31) (hj : j ≤ 31) :
    (exitMoment d j).Has (fun l => if l < 1122 then coef 46 (d+j) j l * (3.5:ℝ)^l else 0) :=
  exitMomentStream_has hd hj (by decide) (by decide)

lemma exitGuide_has : exitGuide.Has
    (fun l => if l < 1122 then (Gcoef (invDim 46) l:ℝ) * (3.5:ℝ)^l else 0) :=
  exitPacket_has (by decide) (by decide) (by decide) (by decide) guide_steps (fun _ => rat_at _)

end SphericalCovering.AngularLoss.AngularRoot.Cell.Expansion
