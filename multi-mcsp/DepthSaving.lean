module

public import DepthRossman
public import HardConsequence

@[expose] public section
noncomputable section
namespace Multi.DepthLadder
open Multi.ParityEdges

/-- Rossman's one-formula leaf estimate in real exponents. Here t is an
    upper bound on log₂ of the size, clamped below by one. -/
def Saving (D : ℕ) (c : ℝ) := ∀ b t : ℕ, 4 ≤ b → 1 ≤ t →
  ∀ f : Form b (D+1), f.nodes ≤ 2^t → ∃ (p : ℝ) (r : Row b),
    c / (t:ℝ)^D ≤ p ∧ (∀ x, (run x r).1 = true ↔ f.eval x) ∧
    (leafCount r : ℝ) ≤ 20 * 2^((1-p)*(b:ℝ))

private theorem round {b D t R : ℕ} {c p : ℝ} (ht : 1 ≤ t) (hR : 1 ≤ R)
    (hc : 1/(R:ℝ) ≤ c) (hp : c / (t:ℝ)^D ≤ p) :
    (1-p)*(b:ℝ) ≤ ((b-b/(R*t^D) : ℕ):ℝ) := by
  have bound : b/(R*t^D) ≤ b := Nat.div_le_self _ _
  have cnt : (↑(b/(R*t^D) : ℕ) : ℝ) * (R*t^D) ≤ b := by
    exact_mod_cast Nat.div_mul_le_self b (R*t^D)
  have coef : 1/((R:ℝ)*t^D) ≤ p := by
    rw [← div_div]
    exact (div_le_div_of_nonneg_right hc (by positivity)).trans hp
  have step := (le_div_iff₀ (by positivity : (0:ℝ) < R*t^D)).mpr cnt
  have approx := mul_le_mul_of_nonneg_right coef (Nat.cast_nonneg b)
  rw [div_mul_eq_mul_div,one_mul] at approx
  rw [Nat.cast_sub bound,sub_mul,one_mul]
  exact sub_le_sub_left (step.trans approx) _

theorem Saving.decay {D : ℕ} {c : ℝ} (leaf : Saving D c) (hD : 1 ≤ D) (hc : 0 < c) :
    ∃ R, DepthDecay D R := by
  obtain ⟨R,grow⟩ := exists_nat_gt (1/c)
  have pos : (0:ℝ) < R := lt_trans (by positivity) grow
  have hR : 1 ≤ R := Nat.cast_pos.mp pos
  have safe : 1/(R:ℝ) ≤ c := (div_le_iff₀ pos).mpr (by
    rw [mul_comm]; exact ((div_lt_iff₀ hc).mp grow).le)
  refine ⟨inflated D R,rossman_decay hD hR ?_⟩
  intro b t hb ht f size
  obtain ⟨p,r,hp,ok,small⟩ := leaf b t hb ht f size
  refine ⟨r,ok,?_⟩
  have powers := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (round (b := b) ht hR safe hp)
  rw [Real.rpow_natCast] at powers
  exact_mod_cast small.trans (mul_le_mul_of_nonneg_left powers (by norm_num : (0:ℝ) ≤ 20))

end Multi.DepthLadder

namespace Multi.Hard
open Filter Multi.DepthLadder

/-- The uniform fixed-depth consequence with *only* the one-formula
    external decision-tree theorem, and no supplied correlation inequality. -/
theorem saving_E {u B w : ℕ → ℕ} {C d : ℕ} {c : ℝ} (out : Tables u)
    (hC : 2 ≤ C) (small : Narrow C u) (good : ExactOnLadders out B) (uniform : Uniform out)
    (hD : 1 ≤ d) (hc : 0 < c) (leaf : Saving d c)
    (width : ∀ᶠ j in atTop, w j ≤ (dyadic j).n^C) (rows : DepthRows out w d) : HardInE := by
  obtain ⟨_,decay⟩ := leaf.decay hD hc
  exact depth_E out hC small good uniform decay width rows

end Multi.Hard
