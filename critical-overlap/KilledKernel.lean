module
public import Escape
public import GridLaw

@[expose] public section
namespace CriticalOverlap.Walk
noncomputable section
open Real Finset
open scoped Classical
variable {α : Type} [Fintype α] (p : Walk α)

/-- Apply a payoff to the final headroom, killing paths that ever go negative. -/
def run (n : ℕ) (f : ℝ → ℝ) (h : ℝ) : ℝ :=
  p.avg n fun x => p.alive n h x * f (h + p.pos n x)

lemma run_step (n : ℕ) (f : ℝ → ℝ) {h : ℝ} (hh : 0 ≤ h) :
    p.run (n+1) f h = p.mean fun a => p.run n f (h + p.z a) := by
  rw [run, avg_succ]
  simp only [run, alive_cons p n hh, pos_cons, ← add_assoc]

lemma run_dead (n : ℕ) (f : ℝ → ℝ) {h : ℝ} (hh : h < 0) : p.run n f h = 0 := by
  have hx (x : Fin n → α) : ¬p.above n h x := fun he => by
    have := he 0
    simp at this
    exact hh.not_ge this
  simp [run, alive, hx]

lemma run_zero (f : ℝ → ℝ) {h : ℝ} (hh : 0 ≤ h) : p.run 0 f h = f h := by
  simp [run, alive, above, pos, hh]

lemma run_add (m n : ℕ) (f : ℝ → ℝ) (h : ℝ) :
    p.run (m+n) f h = p.run m (p.run n f) h := by
  induction m generalizing h with
  | zero =>
    rw [zero_add]
    rcases le_or_gt 0 h with hh|hh
    · rw [run_zero p _ hh]
    rw [run_dead p _ _ hh, run_dead p _ _ hh]
  | succ m ih =>
    rcases le_or_gt 0 h with hh|hh
    · rw [Nat.succ_add, run_step p _ _ hh, run_step p m _ hh]
      simp only [ih]
    rw [run_dead p _ _ hh, run_dead p _ _ hh]

def hit (u x : ℝ) : ℝ := if u ≤ x then 1 else 0

def upperTest (m T : ℕ) (A K D u : ℝ) : ℝ :=
  p.run m (fun x => p.avg T fun z => hit u (x + D + p.maxPos T z)) (A+K)

def lowerTest (m T : ℕ) (A D u : ℝ) : ℝ :=
  p.run m (fun x => p.avg T fun z => hit u (x - D - p.reversedSign.maxPos T z)) A

/-- Suffix peak expressed entirely in terms of the gap walk. -/
def wall (b : ℕ) (y : Fin b → α) := p.reversedSign.maxPos b y

end
end CriticalOverlap.Walk
