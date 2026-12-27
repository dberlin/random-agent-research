module
public import Mathlib.Algebra.Group.Submonoid.Basic
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Tactic.Abel
public import Mathlib.Order.Basic
public import Mathlib.Algebra.Group.Basic

/-! Splitting a positive evolution into excursions. The evolution `D + O`
has a part `D` staying on a side and a part `O` crossing. Iterating it for
`T` steps is dominated by `m` excursions of fewer than `b` steps each when
`T ≤ b` and `T ≤ m`, and conversely such excursions are dominated by `m * b`
steps. Inequalities are membership of the difference in a cone. -/

@[expose] public section
namespace QuantumSpaceGap.Renewal
variable {V : Type*} [AddCommGroup V] (C : AddSubmonoid V) (D O : V →+ V)

/-- Accumulated value of the source `u` over `T` steps of `D + O`. -/
def P (u : V) : ℕ → V
  | 0 => 0
  | T+1 => u + D (P u T) + O (P u T)

/-- Accumulated value over fewer than `b` steps without crossing. -/
def N (v : V) : ℕ → V
  | 0 => 0
  | b+1 => v + D (N v b)

/-- At most `m` excursions, each of fewer than `b` steps. -/
def Q (b : ℕ) (u : V) : ℕ → V
  | 0 => 0
  | m+1 => N D (u + O (Q b u m)) b

theorem N_add (v w : V) (b : ℕ) : N D (v + w) b = N D v b + N D w b := by
  induction b with
  | zero => simp [N]
  | succ b ih =>
    simp only [N, ih, map_add]
    abel

variable {C D O} (hD : ∀ v ∈ C, D v ∈ C) (hO : ∀ v ∈ C, O v ∈ C)
include hD

theorem N_mem {v : V} (hv : v ∈ C) (b : ℕ) : N D v b ∈ C := by
  induction b with
  | zero => exact C.zero_mem
  | succ b ih => exact C.add_mem hv (hD _ ih)

theorem N_step {v : V} (hv : v ∈ C) (b : ℕ) : N D v (b+1) - N D v b ∈ C := by
  induction b with
  | zero => simpa [N] using hv
  | succ b ih =>
    have e : N D v (b+2) - N D v (b+1) = D (N D v (b+1) - N D v b) := by
      rw [show N D v (b+2) = v + D (N D v (b+1)) from rfl,
        show N D v (b+1) = v + D (N D v b) from rfl, map_sub, map_add]
      abel
    rw [e]
    exact hD _ ih

theorem N_mono {v : V} (hv : v ∈ C) {b b' : ℕ} (le : b ≤ b') : N D v b' - N D v b ∈ C := by
  induction b', le using Nat.le_induction with
  | base => simp
  | succ b' _ ih =>
    have e : N D v (b'+1) - N D v b = (N D v (b'+1) - N D v b') + (N D v b' - N D v b) := by abel
    rw [e]
    exact C.add_mem (N_step hD hv b') ih

include hO

theorem P_mem {u : V} (hu : u ∈ C) (T : ℕ) : P D O u T ∈ C := by
  induction T with
  | zero => exact C.zero_mem
  | succ T ih => exact C.add_mem (C.add_mem hu (hD _ ih)) (hO _ ih)

theorem P_step {u : V} (hu : u ∈ C) (T : ℕ) : P D O u (T+1) - P D O u T ∈ C := by
  induction T with
  | zero => simpa [P] using hu
  | succ T ih =>
    have e : P D O u (T+2) - P D O u (T+1) =
        D (P D O u (T+1) - P D O u T) + O (P D O u (T+1) - P D O u T) := by
      rw [show P D O u (T+2) = u + D (P D O u (T+1)) + O (P D O u (T+1)) from rfl,
        show P D O u (T+1) = u + D (P D O u T) + O (P D O u T) from rfl]
      simp only [map_sub, map_add]
      abel
    rw [e]
    exact C.add_mem (hD _ ih) (hO _ ih)

theorem P_mono {u : V} (hu : u ∈ C) {T T' : ℕ} (le : T ≤ T') :
    P D O u T' - P D O u T ∈ C := by
  induction T', le using Nat.le_induction with
  | base => simp
  | succ T' _ ih =>
    have e : P D O u (T'+1) - P D O u T =
        (P D O u (T'+1) - P D O u T') + (P D O u T' - P D O u T) := by abel
    rw [e]
    exact C.add_mem (P_step hD hO hu T') ih

theorem Q_mem {u : V} (hu : u ∈ C) (b m : ℕ) : Q D O b u m ∈ C := by
  induction m with
  | zero => exact C.zero_mem
  | succ m ih => exact N_mem hD (C.add_mem hu (hO _ ih)) b

/-- First-crossing decomposition, as an inequality. -/
theorem first_crossing {u : V} (hu : u ∈ C) (T : ℕ) :
    N D (u + O (P D O u T)) (T+1) - P D O u (T+1) ∈ C := by
  induction T with
  | zero => simp [N, P]
  | succ T ih =>
    let v := u + O (P D O u (T+1))
    have e : N D v (T+2) - P D O u (T+2) = D (N D v (T+1) - P D O u (T+1)) := by
      rw [show N D v (T+2) = v + D (N D v (T+1)) from rfl,
        show P D O u (T+2) = u + D (P D O u (T+1)) + O (P D O u (T+1)) from rfl, map_sub]
      simp only [v]
      abel
    have split : N D v (T+1) - P D O u (T+1) =
        (N D (u + O (P D O u T)) (T+1) - P D O u (T+1)) +
          N D (O (P D O u (T+1) - P D O u T)) (T+1) := by
      have : v = (u + O (P D O u T)) + O (P D O u (T+1) - P D O u T) := by
        simp only [v, map_sub]
        abel
      rw [this, N_add]
      abel
    change N D v (T+2) - P D O u (T+2) ∈ C
    rw [e]
    apply hD
    rw [split]
    exact C.add_mem ih (N_mem hD (hO _ (P_step hD hO hu T)) _)

/-- `T` steps are covered by `m ≥ T` excursions of fewer than `b ≥ T` steps. -/
theorem steps_le_excursions {u : V} (hu : u ∈ C) {b : ℕ} (T m : ℕ) (hb : T ≤ b) (hm : T ≤ m) :
    Q D O b u m - P D O u T ∈ C := by
  induction T generalizing m with
  | zero => simpa [P] using Q_mem hD hO hu b m
  | succ T ih =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    let w := u + O (Q D O b u m)
    have hw : w ∈ C := C.add_mem hu (hO _ (Q_mem hD hO hu b m))
    have split : Q D O b u (m+1) - P D O u (T+1) =
        (N D w b - N D w (T+1)) + ((N D (u + O (P D O u T)) (T+1) - P D O u (T+1)) +
          N D (O (Q D O b u m - P D O u T)) (T+1)) := by
      have : w = (u + O (P D O u T)) + O (Q D O b u m - P D O u T) := by
        simp only [w, map_sub]
        abel
      have hN : N D w (T+1) = N D (u + O (P D O u T)) (T+1) +
          N D (O (Q D O b u m - P D O u T)) (T+1) := by
        rw [this, N_add]
      rw [show Q D O b u (m+1) = N D w b from rfl, hN]
      abel
    rw [split]
    exact C.add_mem (N_mono hD hw hb) (C.add_mem (first_crossing hD hO hu T)
      (N_mem hD (hO _ (ih m (by omega) (by omega))) _))

theorem excursion_le_steps {u : V} (hu : u ∈ C) (T b : ℕ) :
    P D O u (T+b) - N D (u + O (P D O u T)) b ∈ C := by
  induction b with
  | zero => simpa [N] using P_mem hD hO hu T
  | succ b ih =>
    let v := u + O (P D O u T)
    have e : P D O u (T+(b+1)) - N D v (b+1) =
        D (P D O u (T+b) - N D v b) + O (P D O u (T+b) - P D O u T) := by
      rw [show P D O u (T+(b+1)) = u + D (P D O u (T+b)) + O (P D O u (T+b)) from rfl,
        show N D v (b+1) = v + D (N D v b) from rfl]
      simp only [v, map_sub]
      abel
    change P D O u (T+(b+1)) - N D v (b+1) ∈ C
    rw [e]
    exact C.add_mem (hD _ ih) (hO _ (P_mono hD hO hu (Nat.le_add_right T b)))

/-- `m` excursions of fewer than `b` steps are covered by `m * b` steps. -/
theorem excursions_le_steps {u : V} (hu : u ∈ C) (b m : ℕ) :
    P D O u (m*b) - Q D O b u m ∈ C := by
  induction m with
  | zero => simp [P, Q]
  | succ m ih =>
    have split : P D O u ((m+1)*b) - Q D O b u (m+1) =
        (P D O u (m*b+b) - N D (u + O (P D O u (m*b))) b) +
          N D (O (P D O u (m*b) - Q D O b u m)) b := by
      have : u + O (P D O u (m*b)) =
          (u + O (Q D O b u m)) + O (P D O u (m*b) - Q D O b u m) := by
        simp only [map_sub]
        abel
      have hN : N D (u + O (P D O u (m*b))) b = N D (u + O (Q D O b u m)) b +
          N D (O (P D O u (m*b) - Q D O b u m)) b := by
        rw [this, N_add]
      rw [show Q D O b u (m+1) = N D (u + O (Q D O b u m)) b from rfl, Nat.succ_mul, hN]
      abel
    rw [split]
    exact C.add_mem (excursion_le_steps hD hO hu _ b) (N_mem hD (hO _ ih) b)

end QuantumSpaceGap.Renewal
