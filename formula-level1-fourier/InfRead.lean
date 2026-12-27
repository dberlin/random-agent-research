module

public import InfNested

/-! The geometric sequence of exponents, and the read-r bound. We keep
real scales in the potential: for an integer leaf count a real cap is
exactly its floor, while the potential is slightly stronger this way. -/

@[expose] public section
namespace LevelOne.Inf
noncomputable section
open Finset Real Frag
variable {n r : ℕ} {M : ℝ}

def alpha (r j : ℕ) : ℝ := (1 - 1 / (4:ℝ)^j) / (1 - 1 / (4:ℝ)^r)

def scales (M : ℝ) (r j : ℕ) := M ^ alpha r j

def delta (r : ℕ) : ℝ := 1 / (2 * ((4:ℝ)^r - 1))

def exponent (r : ℕ) : ℝ := 1/2 - delta r

private theorem four (hr : 1 ≤ r) : 4 ≤ (4:ℝ)^r := by
  simpa using pow_le_pow_right₀ (by norm_num : 1 ≤ (4:ℝ)) hr

private theorem denom (hr : 1 ≤ r) : 0 < 1 - 1 / (4:ℝ)^r :=
  sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith [four hr]))

@[simp] theorem scales_root (M : ℝ) (hr : 1 ≤ r) : scales M r r = M := by
  unfold scales alpha; rw [div_self (denom hr).ne', rpow_one]

@[simp] theorem scales_zero (M : ℝ) (r : ℕ) : scales M r 0 = 1 := by simp [scales, alpha]

private theorem scales_one (hM : 1 ≤ M) (hr : 1 ≤ r) (j : ℕ) : 1 ≤ scales M r j := by
  apply one_le_rpow hM
  exact div_nonneg (sub_nonneg.mpr ((div_le_one (by positivity)).mpr
    (one_le_pow₀ (by norm_num)))) (denom hr).le

private theorem gap (hr : 1 ≤ r) {j : ℕ} (hj : j < r) :
    3 / (4:ℝ)^r ≤ alpha r (j+1) - alpha r j := by
  unfold alpha
  rw [← sub_div, le_div_iff₀ (denom hr)]
  have le : 3 / (4:ℝ)^r ≤ 3 / (4:ℝ)^(j+1) := by
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ (by norm_num) hj)
  refine (mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))).trans (le.trans_eq ?_)
  rw [pow_succ]; field_simp; ring

theorem separation (hM : 1 ≤ M) (hr : 1 ≤ r) (big : (2:ℝ) ^ ((4:ℝ)^r / 3) ≤ M)
    (j : ℕ) (hj : j < r) : 1 ≤ scales M r j ∧ 2 * scales M r j ≤ scales M r (j+1) := by
  refine ⟨scales_one hM hr j, ?_⟩
  have hp : 0 < M := by linarith
  have e : 2 ≤ M ^ (alpha r (j+1) - alpha r j) := by
    calc
      (2:ℝ) = ((2:ℝ) ^ ((4:ℝ)^r / 3)) ^ (3 / (4:ℝ)^r) := by
        rw [← rpow_mul (by norm_num), show (4:ℝ)^r / 3 * (3/(4:ℝ)^r) = 1 by field_simp, rpow_one]
      _ ≤ M ^ (3 / (4:ℝ)^r) := rpow_le_rpow (by positivity) big (by positivity)
      _ ≤ _ := rpow_le_rpow_of_exponent_le hM (gap hr hj)
  rw [rpow_sub hp] at e
  exact (le_div_iff₀ (rpow_pos_of_pos hp (alpha r j))).mp e

theorem floor_scales (hM : 1 ≤ M) (hr : 1 ≤ r) (big : (2:ℝ) ^ ((4:ℝ)^r / 3) ≤ M)
    (j : ℕ) (hj : j < r) :
    2 * ⌊scales M r j⌋₊ ≤ ⌊scales M r (j+1)⌋₊ ∧
    scales M r (j+1) / 2 ≤ (⌊scales M r (j+1)⌋₊ : ℝ) ∧
    (⌊scales M r (j+1)⌋₊ : ℝ) ≤ scales M r (j+1) := by
  obtain ⟨ha,hb⟩ := separation hM hr big j hj
  have ht : 2 ≤ scales M r (j+1) := by linarith
  refine ⟨Nat.le_floor ?_, ?_, Nat.floor_le (by linarith)⟩
  · push_cast; linarith [Nat.floor_le (show 0 ≤ scales M r j by linarith)]
  · linarith [Nat.lt_floor_add_one (scales M r (j+1))]

/-- The scalar part of the proof. The choice of `z` makes `z³` the
ratio of successive capacities and the final exponent independent of `j`. -/
theorem scale_budget (hM : 1 ≤ M) (hr : 1 ≤ r) (j : ℕ) :
    ScaleBound (scales M r) M (100 * M ^ exponent r) j := by
  have hm : 0 < M := by linarith
  let w := (alpha r (j+1) - alpha r j)/3
  let z := M^w
  have et : z^3 * scales M r j = scales M r (j+1) := by
    unfold scales z w
    rw [← rpow_mul_natCast hm.le, ← rpow_add hm]
    congr 1; push_cast; ring
  have eu : z^2 * M ^ exponent r * sqrt (scales M r j) = M := by
    have e : w*2 + exponent r + alpha r j * (1/2) = 1 := by
      have hd := (denom hr).ne'
      have hf : (4:ℝ)^r - 1 ≠ 0 := by linarith [four hr]
      unfold w exponent delta alpha
      rw [pow_succ]
      field_simp; ring
    unfold z scales
    rw [← rpow_mul_natCast hm.le, sqrt_eq_rpow, ← rpow_mul hm.le, ← rpow_add hm, ← rpow_add hm]
    push_cast; rw [e, rpow_one]
  refine ⟨scales_one hM hr j, z, by unfold z; positivity, ?_⟩
  intro p q _ _ hp hq
  have hX := scales_one hM hr j
  apply le_of_mul_le_mul_right _ (sqrt_pos.2 (by linarith : 0 < scales M r j))
  rw [← et] at hp
  calc
    _ = 2 * (scales M r j) * (z^3*p + 4*q) := by
      linear_combination 2 * (z^3*p + 4*q) * sq_sqrt (by linarith : 0 ≤ scales M r j)
    _ ≤ 100*M := by linarith
    _ = _ := by linear_combination -100 * eu

theorem decomposition (f : Formula n) (hr : 1 ≤ r)
    (big : (2:ℝ) ^ ((4:ℝ)^r / 3) ≤ f.leaves) :
    Nested f (scales f.leaves r) r [tree f] := by
  have hm : (1 : ℝ) ≤ f.leaves := by exact_mod_cast leaves_pos f
  exact nested (by rw [scales_root _ hr]; exact root f) (separation hm hr big)

theorem sqrt_bound {C : ℝ} (hc : 0 < C) (H : VarianceBound C) (f : Formula n) :
    total f.eval ≤ 2*C * sqrt f.leaves := by
  have h := H f 1 one_pos
  norm_num at h
  linarith only [h, mul_le_mul_of_nonneg_left (varB_le (bias f.eval))
    (show 0 ≤ C * sqrt f.leaves by positivity)]

private theorem guard (hr : 1 ≤ r) (hm : 0 < M) (small : M ≤ (2:ℝ)^((4:ℝ)^r / 3)) :
    sqrt M ≤ 2 * M ^ exponent r := by
  have hf := four hr
  have dp : 0 < delta r := by unfold delta; exact one_div_pos.mpr (by linarith)
  have e : M ^ delta r ≤ 2 := by
    refine (rpow_le_rpow hm.le small dp.le).trans ?_
    rw [← rpow_mul (by norm_num)]
    refine (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) ?_).trans_eq (rpow_one 2)
    unfold delta; rw [← div_eq_mul_one_div, div_le_iff₀ (by linarith)]; linarith
  have id : sqrt M = M ^ delta r * M ^ exponent r := by
    rw [sqrt_eq_rpow, ← rpow_add hm]; unfold exponent; congr 1; ring
  rw [id]; gcongr

/-- The read estimate already holds for the influence contributed by the
light coordinates, irrespective of the multiplicity of the others. -/
theorem light_bound {C : ℝ} (hc : 0 < C) (H : VarianceBound C) (f : Formula n)
    (hr : 1 ≤ r) (V : Finset (Fin n)) (h : ∀ i ∈ V, f.reads i ≤ r) :
    ∑ i ∈ V, influence f.eval i ≤ 100*C * r * (f.leaves : ℝ) ^ exponent r := by
  have hm : (1 : ℝ) ≤ f.leaves := by exact_mod_cast leaves_pos f
  rcases le_total ((2:ℝ)^((4:ℝ)^r / 3)) (f.leaves : ℝ) with big | small
  · let W := V.filter fun i => 0 < f.reads i
    have e : ∑ i ∈ W, influence f.eval i = ∑ i ∈ V, influence f.eval i := by
      refine sum_subset (filter_subset _ _) fun i hi hn => ?_
      have hf : f.reads i = 0 := by simpa [W, hi] using hn
      have g (x : Cube n) : f.eval x = f.eval (toggle i x) := by
        simpa using dependent (tree f) x (toggle i x) false (fun j hj => by
          have ne : j ≠ i := by rintro rfl; simp [hf] at hj
          simp [toggle, ne])
      exact expect_eq_zero fun x _ => by rw [diff, ite_eq_left (g x)]
    rw [← e]
    refine ((decomposition f hr big).charge hc H (B := 100 * (f.leaves : ℝ) ^ exponent r)
      (fun j _ => scale_budget hm hr j) (V := W) ?_).trans_eq (by ring)
    intro i hi
    obtain ⟨hi, hp⟩ := mem_filter.mp hi
    simp only [mass_cons, mass_nil, used, tree_occ, ite_eq_right hp.ne']
    have := h i hi; omega
  · refine (sum_le_univ_sum_of_nonneg (fun i => influence_nonneg f.eval i)).trans
      ((sqrt_bound hc H f).trans ?_)
    have he := guard hr (by linarith : (0:ℝ) < f.leaves) small
    have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
    have hr'' : 4*C ≤ 100*C*r := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left he hc.le, mul_le_mul_of_nonneg_right hr''
      (by positivity : 0 ≤ (f.leaves : ℝ) ^ exponent r)]

/-- Theorem 1. The constant is chosen before the dimension and the read cap. -/
theorem read_influence (tal : TalTail) : ∃ C : ℝ, 0 < C ∧ ∀ {n r : ℕ}, 1 ≤ r →
    ∀ f : Formula n, (∀ i, f.reads i ≤ r) → level f.eval ≤ total f.eval ∧
      total f.eval ≤ C * r * (f.leaves : ℝ) ^ (1/2 - 1 / (2 * ((4:ℝ)^r - 1)) : ℝ) := by
  obtain ⟨C, hc, H⟩ := variance_dual tal
  exact ⟨100*C, by positivity, fun hr f h => ⟨level_le _, light_bound hc H f hr univ fun i _ => h i⟩⟩

end
end LevelOne.Inf
