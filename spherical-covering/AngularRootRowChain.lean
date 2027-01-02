module

public import AngularRootPowerCompile
public import AngularRootRowLoss
public import AngularRootQuotientStream

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Expansion.RowChain
open Finset ChartGaussian.Moments.Mass.Taylor
local notation "Q" => Division.quotient (speed 46 6.5)

/-- In order: first U quotient, second U quotient, first V quotient. -/
abbrev State := Stream × Stream × Stream

def initial : State :=
  let z := Stream.constant JetBall.zero
  (z,z,z)

/-- State `n` precedes row `n` and remembers the preceding quotient row. -/
def Correct : ℕ → State → Prop
  | 0, s => s = initial
  | n+1, s => s.1.Has (Q OffAxis.Ugrid n) ∧ s.2.1.Has (Q (Q OffAxis.Ugrid) n) ∧
      s.2.2.Has (Q OffAxis.Vgrid n)

lemma initial_correct : Correct 0 initial := rfl

def stepRow (n : ℕ) (s : State) : State :=
  let u := (Ustream n).next s.1
  (u,u.next s.2.1,(Vstream n).next s.2.2)

lemma correct_succ {n : ℕ} {s : State} : Correct (n+1) s ↔
    s.1.Has (Q OffAxis.Ugrid n) ∧ s.2.1.Has (Q (Q OffAxis.Ugrid) n) ∧
      s.2.2.Has (Q OffAxis.Vgrid n) := Iff.rfl

theorem stepRow_correct {n : ℕ} {s : State} (h : Correct n s) : Correct (n+1) (stepRow n s) := by
  apply correct_succ.mpr
  cases n with
  | zero =>
    change s = initial at h
    subst s
    have hu := Stream.next_zero_has (f := OffAxis.Ugrid) (Ustream_has 0)
    exact ⟨hu,Stream.next_zero_has (f := Q OffAxis.Ugrid) hu,
      Stream.next_zero_has (f := OffAxis.Vgrid) (Vstream_has 0)⟩
  | succ n =>
    obtain ⟨h₁,h₂,h₃⟩ := correct_succ.mp h
    have hu := Stream.next_has (Ustream_has (n+1)) h₁
    exact ⟨hu,Stream.next_has hu h₂,Stream.next_has (Vstream_has (n+1)) h₃⟩

def ticks (D : List (List ℤ)) (i : ℕ) : List ℤ :=
  if i < 89 then (D[i]?.getD []).take 125 else []

/-- Evaluate a consecutive run, carrying only the last state and the two
accumulated integer losses. The first U quotient feeds the second on the
same row; only the latter is compared to the D lattice. -/
def run (D E : List (List ℤ)) (start : ℕ) (s : State) : ℕ → State × ℕ × ℕ
  | 0 => (s,0,0)
  | k+1 =>
    let r := run D E start s k
    let a := start+k
    let t := stepRow a r.1
    (t,r.2.1 + t.2.1.loss (ticks D a),r.2.2 + t.2.2.loss (ticks E a))

noncomputable def cost (p : ℕ → ℕ → ℝ) (D : List (List ℤ)) (n : ℕ) : ℝ :=
  ∑ a ∈ range n, ∑ j ∈ range 1123,
    |p a j - (if a < 89 ∧ j < 125 then (((D[a]?.getD [])[j]?.getD 0:ℤ):ℝ)/((2:ℤ)^64:ℤ) else 0)|

noncomputable def costU := cost (Q (Q OffAxis.Ugrid))
noncomputable def costV := cost (Q OffAxis.Vgrid)

private lemma tick_eq (D : List (List ℤ)) (a j : ℕ) :
    (if a < 89 ∧ j < 125 then (((D[a]?.getD [])[j]?.getD 0:ℤ):ℝ)/((2:ℤ)^64:ℤ) else 0) =
      (((ticks D a)[j]?.getD 0:ℤ):ℝ)/((2:ℤ)^64:ℤ) := by
  by_cases ha : a < 89
  · by_cases hj : j < 125 <;> simp [ticks,ha,hj]
  · simp [ticks,ha]

private lemma add_loss {p : ℕ → ℕ → ℝ} {D : List (List ℤ)} {a n k : ℕ} {v : Stream}
    (h : cost p D a ≤ cost p D n + (k:ℝ)/JetBall.scale) (hv : v.Has (p a)) :
    cost p D (a+1) ≤ cost p D n + ((k + v.loss (ticks D a) : ℕ):ℝ)/JetBall.scale := by
  rw [cost,sum_range_succ,Nat.cast_add,add_div,← add_assoc]
  refine add_le_add h ?_
  simp only [tick_eq]
  exact Stream.loss_le hv (ticks D a)

theorem run_correct {start : ℕ} {s : State} (h : Correct start s) (D E : List (List ℤ)) (count : ℕ) :
    Correct (start+count) (run D E start s count).1 ∧
    costU D (start+count) ≤ costU D start + ((run D E start s count).2.1 : ℝ)/JetBall.scale ∧
    costV E (start+count) ≤ costV E start + ((run D E start s count).2.2 : ℝ)/JetBall.scale := by
  induction count with
  | zero =>
    simp only [run,Nat.cast_zero,zero_div,add_zero]
    exact ⟨h,le_rfl,le_rfl⟩
  | succ k ih =>
    have ht := stepRow_correct ih.1
    obtain ⟨_,hu,hv⟩ := correct_succ.mp ht
    rw [run,Nat.add_succ]
    exact ⟨ht,add_loss ih.2.1 hu,add_loss ih.2.2 hv⟩

end SphericalCovering.AngularLoss.AngularRoot.Cell.Expansion.RowChain
