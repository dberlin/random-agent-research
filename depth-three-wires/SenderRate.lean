import SenderObstruction

namespace DepthThree.Sender.Chronology
open Hierarchy Placement
noncomputable section

/-- The manuscript convention starts with the ceiling logarithm. The next
function counts applications, including the zero-step case. -/
def lambda : ℕ → ℕ → ℕ
  | 0, n => Nat.clog 2 n
  | i+1, n => sInf {t : ℕ | (lambda i)^[t] n ≤ 1}

theorem lambda_eq (i : ℕ) : lambda i = inv i := by
  induction i with
  | zero =>
    funext n
    rw [lambda]
    exact le_antisymm
      (Nat.clog_le_of_le_pow (inverse_iff.mp (le_refl (inv 0 n))))
      (inverse_iff.mpr (Nat.le_pow_clog (by decide) n))
  | succ i ih =>
    funext n
    rw [lambda, ih]
    apply le_antisymm
    · exact Nat.sInf_le (s := {t : ℕ | (inv i)^[t] n ≤ 1})
        ((inverse_iterates i n _).mp le_rfl)
    · apply (inverse_iterates i n _).mpr
      exact Nat.sInf_mem (s := {t : ℕ | (inv i)^[t] n ≤ 1})
        ⟨inv (i+1) n, (inverse_iterates i n _).mp le_rfl⟩

theorem rate_even (k n : ℕ) (hk : 2 ≤ k) : rate (2*k) n = lambda (k-1) n := by
  simp only [rate, lambda_eq, show 2*k % 2 = 0 by omega, ↓reduceIte,
    show (2*k-4)/2 + 1 = k-1 by omega]

theorem rate_odd (k n : ℕ) (hk : 2 ≤ k) :
    rate (2*k+1) n = lambda (k-1) (lambda (k-1) n) := by
  simp only [rate, lambda_eq, show (2*k+1) % 2 ≠ 0 by omega, ↓reduceIte,
    show (2*k+1-4)/2 + 1 = k-1 by omega]

/-- Absorb a constant-factor layering overhead and integer rounding without
altering the inverse hierarchy index. -/
theorem absorb {n h W w C : ℕ} (big : ceilingAt h (divisor (h+2) h) < n)
    (lower : rate h n / divisor (h+2) h * n < W) (cost : W ≤ C*w) :
    n * rate h n < (2 * divisor (h+2) h * C) * w := by
  let d := divisor (h+2) h
  have dp : 0 < d := by unfold d divisor; omega
  have enough : d < rate h n := rate_gt.mpr big
  have hd : d ≤ d * (rate h n / d) := by
    exact Nat.le_mul_of_pos_right _ (Nat.div_pos enough.le dp)
  have rounded : rate h n ≤ 2*d*(rate h n / d) := by
    have := Nat.div_add_mod (rate h n) d
    have := Nat.mod_lt (rate h n) dp
    rw [mul_assoc]
    omega
  calc
    _ ≤ n * (2*d*(rate h n / d)) := Nat.mul_le_mul_left _ rounded
    _ = 2*d*(rate h n / d*n) := by ac_rfl
    _ < 2*d*(C*w) := Nat.mul_lt_mul_of_pos_left (lower.trans_le cost) (by positivity)
    _ = _ := by ac_rfl

abbrev Perm := Equiv.Perm (Fin 5)

/-- A left coset needs only one input substitution, not conjugations at
all word positions. -/
def letters {n : ℕ} (r : Perm) (i : Fin n) (g : G) : Perm :=
  if i.val = 0 then r * (g : Perm) else g

theorem product_letters {n : ℕ} (hn : 0 < n) (r : Perm) (z : Fin n → G) :
    (List.ofFn fun i => letters r i (z i)).prod = r * ((List.ofFn z).prod : Perm) := by
  cases n with
  | zero => omega
  | succ n =>
    have cast (l : List G) : (l.map (fun g : G => (g : Perm))).prod = (l.prod : Perm) := by
      induction l with
      | nil => rfl
      | cons a l ih => rw [List.map_cons, List.prod_cons, ih, List.prod_cons]; rfl
    have hc := cast (List.ofFn fun i : Fin n => z i.succ)
    simp only [List.map_ofFn, Function.comp_def] at hc
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
    simp only [letters, Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero]
    rw [hc, mul_assoc]
    rfl

theorem coset {n : ℕ} (hn : 0 < n) (r : Perm) (f : Perm → Bool)
    (varies : ∃ a b : G, f (r * a) ≠ f (r * b))
    (C : (Fin n → Perm) → Bool) (correct : ∀ x, C x = f (List.ofFn x).prod) :
    ∃ g : G → Bool, (∃ a b, g a ≠ g b) ∧
      ∀ z : Fin n → G, C (fun i => letters r i (z i)) = g (List.ofFn z).prod := by
  refine ⟨fun a => f (r * a), varies, fun z => ?_⟩
  rw [correct, product_letters hn]

end
end DepthThree.Sender.Chronology
