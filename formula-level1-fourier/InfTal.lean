module

public import InfTree
public import InfCube

/-! The sole external input is the exponential Fourier tail estimate of
Tal, FOCS 2014 (from Reichardt and the polynomial method). We use the
dual form of the variance bound, with a free positive scale `z`. -/

@[expose] public section
namespace LevelOne.Inf
noncomputable section
open Finset Real
variable {n : ℕ}

/-- Tal [1], allowing an arbitrary absolute prefactor. `tail f k` includes level `k`. -/
def TalTail : Prop := ∃ c A : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ {n : ℕ} (f : Formula n) (k : ℕ),
  1 ≤ k → tail f.eval k ≤ A * exp (-c * k / sqrt f.leaves)

theorem leaves_pos (f : Formula n) : 0 < f.leaves := by
  induction f <;> simp only [Formula.leaves] <;> omega

private theorem geometric (a : ℝ) (n : ℕ) :
    a * ∑ j ∈ range n, exp (-a * (j+1 : ℝ)) ≤ 1 := by
  have aux : a * ∑ j ∈ range n, exp (-a * (j+1 : ℝ)) ≤ 1 - exp (-a * n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, mul_add, Nat.cast_succ]
      have h := mul_le_mul_of_nonneg_right (add_one_le_exp a) (exp_pos (-a * (n+1 : ℝ))).le
      rw [← exp_add, show a + -a * (n+1 : ℝ) = -a * n by ring] at h
      linarith
  exact aux.trans (sub_le_self _ (exp_pos _).le)

private theorem interpolate {z a v A w : ℝ} (hz : 0 < z) (hv : 0 ≤ v) (hA : 0 ≤ A)
    (h : w ≤ v) (ht : w ≤ A * exp (-3 * a)) :
    z^2 * w ≤ (z^3 * v + A) * exp (-a) := by
  rw [add_mul]
  rcases le_total z (exp a) with e | e
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    calc
      _ ≤ z^2 * (A * exp (-3*a)) := mul_le_mul_of_nonneg_left ht (sq_nonneg _)
      _ ≤ exp a ^ 2 * (A * exp (-3*a)) := by gcongr
      _ = _ := by
        rw [sq, ← exp_add, mul_left_comm, ← exp_add, show a + a + -3*a = -a by ring]
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    calc
      _ ≤ z^2 * v := mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = z^2 * v * (exp a * exp (-a)) := by rw [← exp_add, add_neg_cancel, exp_zero, mul_one]
      _ ≤ z^2 * v * (z * exp (-a)) := by gcongr
      _ = _ := by ring

def VarianceBound (C : ℝ) : Prop := ∀ {n : ℕ} (f : Formula n) (z : ℝ), 0 < z →
  z^2 * total f.eval ≤ C * sqrt f.leaves * (z^3 * varB (bias f.eval) + 1)

/-- Lemma 2.1 in linear supporting-line form. The exponential sum is bounded
by telescoping, so there is no rounding or zero-variance exception. -/
theorem variance_dual (h : TalTail) : ∃ C : ℝ, 0 < C ∧ VarianceBound C := by
  obtain ⟨c, A, hc, hA, H⟩ := h
  have ha : 0 < A := by linarith
  refine ⟨3 * A / c, by positivity, ?_⟩
  intro n f z hz
  have hs : 0 < sqrt f.leaves := sqrt_pos.2 (by exact_mod_cast leaves_pos f)
  let a := c / (3 * sqrt f.leaves)
  have ap : 0 < a := by unfold a; positivity
  let v := varB (bias f.eval)
  have hv : 0 ≤ v := varB_nonneg (bias_mem _)
  rw [total_eq_tails, mul_sum]
  calc
    _ ≤ ∑ j ∈ range n, (z^3 * v + A) * exp (-a * (j+1 : ℝ)) := by
      refine sum_le_sum fun j _ => ?_
      rw [show -a * (j+1 : ℝ) = -(a * (j+1 : ℝ)) by ring]
      refine interpolate hz hv ha.le (tail_le _ (Nat.succ_pos j)) ?_
      have e := H f (j+1) (Nat.succ_pos _)
      rw [Nat.cast_succ, show -c * (j+1 : ℝ) / sqrt f.leaves = -3 * (a * (j+1 : ℝ)) by
        unfold a; ring] at e
      exact e
    _ ≤ (z^3 * v + A) * (1/a) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ((le_div_iff₀' ap).2 (geometric a n)) (by positivity)
    _ ≤ (A * (z^3 * v + 1)) * (1/a) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith [mul_le_mul_of_nonneg_right hA (show 0 ≤ z^3 * v by positivity)]
    _ = _ := by unfold a v; field_simp

/-- Optimize the dual estimate at a positive variance. -/
theorem optimize {I D v m : ℝ} (hd : 0 ≤ D) (hv : 0 ≤ v) (hm : 0 < m)
    (h : ∀ z : ℝ, 0 < z → z^2 * I ≤ D * (z^3 * v + m)) :
    I ≤ 2 * D * v ^ (2/3 : ℝ) * m ^ (1/3 : ℝ) := by
  rcases hv.eq_or_lt with e | hp
  · subst v
    rw [zero_rpow (by norm_num : (2/3 : ℝ) ≠ 0), mul_zero, zero_mul]
    by_contra! hi
    have h0 := h (sqrt (D*m/I + 1)) (by positivity)
    rw [sq_sqrt (by positivity), mul_zero, zero_add, add_mul, div_mul_cancel₀ _ hi.ne'] at h0
    linarith
  let z := (m / v) ^ (1/3 : ℝ)
  have hz : 0 < z := by unfold z; positivity
  have h3 : z^3 = m/v := by
    unfold z; rw [← rpow_mul_natCast (by positivity), show (1/3 : ℝ) * (↑(3:ℕ) : ℝ) = 1 by norm_num, rpow_one]
  apply le_of_mul_le_mul_left _ (show 0 < z^2 by positivity)
  refine (h z hz).trans_eq ?_
  rw [h3, div_mul_cancel₀ _ hp.ne']
  unfold z
  rw [← rpow_mul_natCast (by positivity), show (1/3 : ℝ) * (↑(2:ℕ) : ℝ) = 2/3 by norm_num,
    div_rpow hm.le hp.le]
  have e : m ^ (2/3 : ℝ) * m ^ (1/3 : ℝ) = m := by
    rw [← rpow_add hm, show (2/3 : ℝ) + 1/3 = 1 by norm_num, rpow_one]
  field_simp
  linear_combination -2 * D * e

theorem variance_weighted (h : TalTail) : ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (f : Formula n),
    total f.eval ≤ C * varB (bias f.eval) ^ (2/3 : ℝ) * sqrt f.leaves := by
  obtain ⟨C, hc, H⟩ := variance_dual h
  refine ⟨2*C, by positivity, fun f => ?_⟩
  have t := optimize (by positivity) (varB_nonneg (bias_mem f.eval)) (by norm_num : (0 : ℝ) < 1) (H f)
  rw [one_rpow] at t
  exact t.trans_eq (by ring)

/-- A Boolean restriction (also fixing the port) is either constant or
represented by a genuine formula no larger than the original fragment. -/
def Simple (l : ℕ) (f : Fn n) : Prop := (∃ b, f = fun _ => b) ∨
  ∃ g : Formula n, f = g.eval ∧ g.leaves ≤ l

private theorem simple_gate {l m : ℕ} {f g : Fn n} (b : Bool) (hf : Simple l f) (hg : Simple m g) :
    Simple (l+m) (fun x => Frag.op b (f x) (g x)) := by
  rcases hf with ⟨p, rfl⟩ | ⟨u, rfl, hu⟩ <;> rcases hg with ⟨q, rfl⟩ | ⟨v, rfl, hv⟩
  · exact .inl ⟨_, rfl⟩
  · cases b <;> cases p <;> simp [Frag.op] <;>
      first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨v, rfl, by omega⟩
  · cases b <;> cases q <;> simp [Frag.op] <;>
      first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨u, rfl, by omega⟩
  · cases b
    · exact .inr ⟨.disj u v, rfl, Nat.add_le_add hu hv⟩
    · exact .inr ⟨.conj u v, rfl, Nat.add_le_add hu hv⟩

def restrictedRun (u : Frag n) (S : Finset (Fin n)) (a : Cube n) (b : Bool) : Fn n :=
  fix (fun x => u.run x b) S a

theorem simple_run (u : Frag n) (S : Finset (Fin n)) (a : Cube n) (b : Bool) :
    Simple u.size (restrictedRun u S a b) := by
  induction u with
  | port => exact .inl ⟨b, rfl⟩
  | lit i p =>
    by_cases h : i ∈ S
    · exact .inr ⟨.lit i p, by funext x; simp [restrictedRun, fix, mix, h, Frag.run, Formula.eval], le_rfl⟩
    · exact .inl ⟨a i == p, by funext x; simp [restrictedRun, fix, mix, h, Frag.run]⟩
  | gate g u v hu hv => exact simple_gate g hu hv

theorem small_bound {C s : ℝ} (hc : 0 < C) (H : VarianceBound C) {l : ℕ} {f : Fn n}
    (hs : (l : ℝ) ≤ s) (h : Simple l f) (z : ℝ) (hz : 0 < z) :
    z^2 * total f ≤ C * sqrt s * (z^3 * varB (bias f) + 1) := by
  have hv := varB_nonneg (bias_mem f)
  rcases h with ⟨b, rfl⟩ | ⟨g, rfl, hl⟩
  · rw [total_const, mul_zero]; positivity
  · refine (H g z hz).trans ?_
    have le : (g.leaves : ℝ) ≤ s := le_trans (by exact_mod_cast hl : (g.leaves : ℝ) ≤ l) hs
    gcongr

end
end LevelOne.Inf
