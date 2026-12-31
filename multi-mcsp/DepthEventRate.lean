module
public import DepthSaving

@[expose] public section
noncomputable section
namespace Multi.DepthLadder
open Multi.ParityEdges Multi.TwistedLadder

/-- The ceiling is applied to the logarithm of the formula size, not
    to the saving in the exponent. This matters even at four switches. -/
private theorem formula_band {n C w d : ℕ} (hn : 2 ≤ n) (hw : w ≤ n^C) :
    1 ≤ Real.logb 2 n ∧ ∃ t : ℕ, 1 ≤ t ∧ (w+1)^(d+1) ≤ 2^t ∧
      (t : ℝ) ≤ ((((C+1)*(d+1) : ℕ) : ℝ)+1) * Real.logb 2 n := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have pos : (0:ℝ) < n := by linarith
  have one : 1 ≤ Real.logb 2 n := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by norm_num) hn'
    rwa [Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)] at h
  let a := (C+1)*(d+1)
  let t := ⌈(a:ℝ)*Real.logb 2 n⌉₊
  have ha : (0:ℝ) < a := by unfold a; positivity
  have logpos : 0 < Real.logb 2 n := zero_lt_one.trans_le one
  have high : (t:ℝ) ≤ ((a:ℝ)+1)*Real.logb 2 n := by
    rw [add_mul,one_mul]
    exact (Nat.ceil_lt_add_one (mul_pos ha logpos).le).le.trans (add_le_add le_rfl one)
  refine ⟨one,t,Nat.ceil_pos.mpr (mul_pos ha logpos),?_,high⟩
  have base : w+1 ≤ n^(C+1) := by
    rw [pow_succ]
    have plus := Nat.one_le_pow C n (by omega)
    exact (show w+1 ≤ n^C*2 by omega).trans (Nat.mul_le_mul_left _ hn)
  have eq : (2:ℝ)^((a:ℝ)*Real.logb 2 n) = (n:ℝ)^a := by
    rw [mul_comm,Real.rpow_mul (by norm_num),Real.rpow_logb (by norm_num) (by norm_num) pos,
      Real.rpow_natCast]
  have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (show (a:ℝ)*Real.logb 2 n ≤ t from Nat.le_ceil _)
  rw [eq,Real.rpow_natCast] at h
  refine (Nat.pow_le_pow_left base _).trans ?_
  rw [← pow_mul]
  exact_mod_cast h

/-- The exact real-exponent, finite `20 K` estimate of Theorem 12.
    No linear lower bound on the switch count and no large-size cutoff.
    The same positive constant works for every graph and event. -/
theorem Saving.events {d : ℕ} {c : ℝ} (leaf : Saving d c) (hc : 0 < c) (C : ℕ) :
    ∃ a : ℝ, 0 < a ∧ ∀ (P : Params) (m w : ℕ), m ≤ w → w ≤ P.n^C →
      ∀ out : Cube P.b → Fin m → Bool,
      (∀ i, Gate (edges P) w d (fun x => out x i = true)) → ∀ S : Finset (Fin m → Bool),
      |prob false (event out S) - prob true (event out S)| ≤
        (S.card:ℝ) * (20 * (2:ℝ)^(-(a * P.b / (Real.logb 2 P.n)^d))) := by
  let r : ℝ := (((C+1)*(d+1) : ℕ) : ℝ)+1
  have hr : 0 < r := by unfold r; positivity
  refine ⟨c/r^d,by positivity,?_⟩
  intro P m w count width out bits S
  have hn : 2 ≤ P.n := by
    have hb := P.b_ge_four
    have eq := P.n_eq
    omega
  obtain ⟨_,t,ht,cap,high⟩ := formula_band (d:=d) hn width
  refine event_bias (P:=P) (w:=w) (d:=d) ?_ out id Function.injective_id count bits S
  intro F gate
  obtain ⟨f,size,eq⟩ := gate.unroll
  obtain ⟨p,row,save,ok,leaves⟩ := leaf _ t P.b_ge_four ht f (size.trans cap)
  have scaled : c/r^d / (Real.logb 2 P.n)^d ≤ p := by
    rw [div_div]
    exact le_trans (div_le_div_of_nonneg_left hc.le (by positivity)
      (show (t:ℝ)^d ≤ r^d * (Real.logb 2 P.n)^d by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) high d)) save
  refine (tree_correlation P.b_pos row F (fun x => (ok x).trans (eq x))).trans ?_
  have cube : (2:ℝ)^P.b = (2:ℝ)^(P.b:ℝ) := by rw [Real.rpow_natCast]
  rw [div_le_iff₀ (by positivity),cube,mul_assoc,← Real.rpow_add (by norm_num)]
  refine leaves.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have h := mul_le_mul_of_nonneg_right scaled (Nat.cast_nonneg P.b)
  rw [div_mul_eq_mul_div] at h
  linarith only [h]

end Multi.DepthLadder
