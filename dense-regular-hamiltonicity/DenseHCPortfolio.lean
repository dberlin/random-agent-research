module

public import DenseHCFactor

@[expose] public section

namespace DenseHC.Factor
open Finset
open scoped Classical

/-- For a formal finite portfolio one can equivalently use t = 1/(j+1).
The only properties needed of powers of two are t ≤ ν < 2t and local finiteness. -/
noncomputable def scale (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)

theorem scale_pos (j : ℕ) : 0 < scale j := by unfold scale; positivity

theorem scale_anti : Antitone scale := by
  intro i j hij
  exact one_div_le_one_div_of_le (by positivity) (add_le_add (Nat.cast_le.mpr hij) le_rfl)

theorem scale_exists {x : ℝ} (hx : 0 < x) : ∃ j, scale j ≤ x := by
  obtain ⟨j,hj⟩ := exists_nat_gt (1 / x)
  refine ⟨j,?_⟩
  unfold scale
  rw [div_le_iff₀ (by positivity : 0 < (j : ℝ) + 1)]
  linarith [(div_lt_iff₀ hx).mp hj]

noncomputable def index (x : ℝ) := if h : 0 < x then Nat.find (scale_exists h) else 0

theorem scale_le {x : ℝ} (h : 0 < x) : scale (index x) ≤ x := by
  rw [index,dite_eq_left h]
  exact Nat.find_spec (scale_exists h)

theorem index_min {x : ℝ} {j : ℕ} (h : 0 < x) (le : scale j ≤ x) : index x ≤ j := by
  rw [index,dite_eq_left h]
  exact Nat.find_min' _ le

theorem scale_upper {x : ℝ} (h : 0 < x) (h1 : x < 1) : x < 2 * scale (index x) := by
  cases he : index x with
  | zero => simp [scale]; linarith
  | succ i =>
    have strict : x < scale i := lt_of_not_ge fun le => (Nat.not_succ_le_self i)
      (by have bound := index_min h le; omega)
    refine strict.trans_le ?_
    unfold scale
    rw [← mul_div_assoc,Nat.cast_succ,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) i]

noncomputable def lower (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => min (1 / 2) (f 0)
  | i + 1 => min (lower f i) (f (i + 1))

theorem lower_le (f : ℕ → ℝ) (i : ℕ) : lower f i ≤ f i := by
  cases i <;> rw [lower] <;> exact min_le_right _ _

theorem lower_anti (f : ℕ → ℝ) : Antitone (lower f) := by
  apply antitone_nat_of_succ_le
  intro i
  rw [lower]
  exact min_le_left _ _

theorem lower_pos {f : ℕ → ℝ} (hf : ∀ j, 0 < f j) (i : ℕ) : 0 < lower f i := by
  induction i with
  | zero => rw [lower]; exact lt_min (by norm_num) (hf _)
  | succ i ih => rw [lower]; exact lt_min ih (hf _)

theorem portfolio_function {f : ℕ → ℝ} (hf : ∀ j, 0 < f j) :
    MonotoneOn (fun x => lower f (index x)) (Set.Ioo 0 1) ∧
    Set.MapsTo (fun x => lower f (index x)) (Set.Ioo 0 1) (Set.Ioo 0 1) := by
  constructor
  · intro x hx y hy he
    exact lower_anti _ (index_min hy.1 ((scale_le hx.1).trans he))
  · intro x _
    exact ⟨lower_pos hf _,(lower_anti f (Nat.zero_le _)).trans_lt
      ((show lower f 0 ≤ 1 / 2 from min_le_left _ _).trans_lt (by norm_num))⟩

/-- Arbitrarily small positive tolerances may be chosen at each scale before
LPY. Only then is the finite bound on the scale indices obtained. -/
theorem portfolio (lp : LPY35) {α τ : ℝ} (ha : 0 < α) (ht : 0 < τ) (ht' : τ < 1)
    (f : ℕ → ℝ) (hf : ∀ j, 0 < f j) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n ≥ n₀, ∀ D : ℕ, α * n ≤ D →
      ∀ R : DGraph (Fin n), Legal false R → Regular R D →
      ∃ j ≤ n₀, scale j ≤ τ ∧ ∃ ρ ν : ℝ, 0 < ρ ∧ ρ ≤ f j ∧ scale j ≤ ν ∧ ν < 2 * scale j ∧
        ∃ k, ∃ p : Labels (Fin n) (Fin k), Partition R D ρ ν τ p := by
  obtain ⟨mon,maps⟩ := portfolio_function hf
  obtain ⟨n₀,h0,thm⟩ := lp α τ ha ht ht' _ mon maps
  refine ⟨n₀,h0,?_⟩
  intro n hn D hd R legal reg
  obtain ⟨ρ,ν,lo,le,high,tiny,_,k,p,part⟩ := thm n hn D hd R legal reg
  have rp := lt_of_lt_of_le (by positivity : 0 < 1 / (n₀ : ℝ)) lo
  have vp := rp.trans_le le
  have cutoff : scale n₀ ≤ 1 / (n₀ : ℝ) := one_div_le_one_div_of_le (by positivity) (by linarith)
  exact ⟨index ν,index_min vp (cutoff.trans (lo.trans le)),(scale_le vp).trans high,
    ρ,ν,rp,tiny.trans (lower_le _ _),scale_le vp,scale_upper vp (high.trans_lt ht'),k,p,part⟩

theorem common_cutoff (m : ℕ) (f : ℕ → ℕ) : ∃ n, ∀ j ≤ m, f j ≤ n := by
  refine ⟨∑ j ∈ range (m + 1), f j,?_⟩
  intro j hj
  exact single_le_sum (f := f) (fun i _ => Nat.zero_le _)
    (mem_range.mpr (Nat.lt_succ_of_le hj))

end DenseHC.Factor
