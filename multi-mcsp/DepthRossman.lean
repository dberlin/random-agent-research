module

public import DepthSyntax
public import DepthCorrelation

@[expose] public section
namespace Multi.DepthLadder
open Multi.ParityEdges

/-- External input, Rossman [7], Proposition 17 and Theorem 19, in
    dyadic node-count bands. The saving is rounded *down*. No parity,
    ladder, many-output or circuit-count assertion is part of the premise. -/
def Rossman (D R : ℕ) := ∀ b t : ℕ, 4 ≤ b → 1 ≤ t → ∀ f : Form b (D+1), f.nodes ≤ 2^t →
  ∃ r : Row b, (∀ x, (run x r).1 = true ↔ f.eval x) ∧
    leafCount r ≤ 20 * 2^(b - b / (R*t^D))

def inflated (D R : ℕ) := R * (2*(D+1))^D

private theorem unrolled_cap {t w : ℕ} (D : ℕ) (ht : 1 ≤ t) (hw : w ≤ 2^t) :
    (w+1)^(D+1) ≤ 2^((2*(D+1))*t) := by
  have step : w+1 ≤ 2^(2*t) := by
    have p : 0 < 2^t := by positivity
    calc
      _ ≤ 2^(t+1) := by rw [pow_succ]; omega
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  rw [show 2*(D+1)*t = (2*t)*(D+1) by ring,pow_mul]
  exact Nat.pow_le_pow_left step _

private theorem leaf_price {b j s : ℕ} (hs : 1 ≤ s) (hj : s*j ≤ b)
    {n : ℕ} (leaves : n ≤ 20 * 2^(b-b/s)) :
    (n : ℝ) / 2^b ≤ 20 / (2:ℝ)^j := by
  have low : j ≤ b/s := (Nat.le_div_iff_mul_le hs).mpr (by rw [mul_comm]; exact hj)
  have high : b/s ≤ b := Nat.div_le_self _ _
  have power : n * 2^j ≤ 20 * 2^b := by
    refine (Nat.mul_le_mul_right _ leaves).trans ?_
    rw [mul_assoc,← pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast power

/-- The complete external boundary for the paper's fixed-depth branch.
    R depends only on D; 2(D+1) accounts for the unrolled node count,
    including the additional equality gate. -/
theorem rossman_decay {D R : ℕ} (hd : 1 ≤ D) (hr : 1 ≤ R) (leaf : Rossman D R) :
    DepthDecay D (inflated D R) := by
  have positive : 1 ≤ inflated D R := Nat.mul_pos hr (by positivity)
  refine ⟨hd,positive,?_⟩
  intro b w t j hb _ ht hw hj F gate
  obtain ⟨f,sz,eq⟩ := gate.unroll
  have cap := sz.trans (unrolled_cap D ht hw)
  obtain ⟨r,ok,cost⟩ := leaf b (2*(D+1)*t) hb (Nat.succ_le_of_lt (by positivity)) f cap
  have scale : R * (2*(D+1)*t)^D = inflated D R * t^D := by
    rw [inflated,mul_pow,mul_assoc]
  rw [scale] at cost
  exact (tree_correlation (by omega) r F (fun x => (ok x).trans (eq x))).trans
    (leaf_price (Nat.mul_pos positive (by positivity)) hj cost)

end Multi.DepthLadder
