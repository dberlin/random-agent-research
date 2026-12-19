module

public import LexOrder
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.GCongr

@[expose] public section
namespace Noise
noncomputable section
open Filter Finset
open scoped Classical

/-- The scale in the statement uses real division, even for nondivisible gaps. -/
def tradeoff (K g : ℕ) : ℝ := min (K : ℝ) (((K : ℝ) / g)^2)

theorem scale_bounds {K g : ℕ} (hg : 1 ≤ g) (hk : g ≤ K) :
    (scale K g : ℝ) ≤ tradeoff K g ∧ tradeoff K g ≤ 4 * (scale K g : ℝ) := by
  have pos : (0:ℝ) < g := by exact_mod_cast hg
  have lo : (↑(K/g) : ℝ) ≤ (K:ℝ) / g := by
    apply (le_div_iff₀ pos).mpr
    exact_mod_cast Nat.div_mul_le_self K g
  have hi : (K:ℝ) / g ≤ 2 * ↑(K/g) := by
    apply (div_le_iff₀ pos).mpr
    have h := Nat.lt_mul_of_div_lt (Nat.lt_succ_self (K/g)) hg
    have hq := Nat.le_mul_of_pos_left g (Nat.div_pos hk hg)
    rw [Nat.succ_mul] at h
    have hn : K ≤ 2 * (K/g) * g := by rw [mul_assoc]; omega
    exact_mod_cast hn
  simp only [scale,tradeoff,Nat.cast_min,Nat.cast_pow]
  refine ⟨min_le_min le_rfl (pow_le_pow_left₀ (by positivity) lo 2),?_⟩
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4)]
  apply min_le_min
  · linarith [Nat.cast_nonneg (α := ℝ) K]
  · exact (pow_le_pow_left₀ (by positivity) hi 2).trans_eq (by ring)

private theorem code_le {n s : ℕ} (h : n ≤ s) (hs : 1 ≤ s) : circuitBits n s ≤ 20 * s^2 := by
  unfold circuitBits
  calc
    _ ≤ (2*s)*(10*s) := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by ring

private theorem polynomial_cost {n s c : ℕ} (hn : 1 ≤ n) (hs : n ≤ s) (hc : s ≤ n^c) :
    overhead n s ≤ 1000000000 * n^(c*8) := by
  have h : 1 ≤ s := hn.trans hs
  have h₂ : s ≤ s^2 := by nlinarith
  have h₇ : s^2 ≤ s^7 := Nat.pow_le_pow_right h (by decide)
  have hp := code_le hs h
  have ha : circuitBits n s + (2*n+4) + circuitBits n s + n + 4 ≤ 51*s^7 := by omega
  have hb : (n+2)*(16*(circuitBits n s + 1)*(128*(n+1)^2)^2) ≤ 300000000*s^7 := by
    calc
      _ ≤ (3*s)*(16*(21*s^2)*(128*(2*s)^2)^2) := by gcongr <;> omega
      _ = 264241152*s^7 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
  unfold overhead residualCost
  dsimp only
  calc
    _ ≤ (2*s)*(500000000*s^7) := Nat.mul_le_mul (by omega) (by omega)
    _ = 1000000000 * s^8 := by ring
    _ ≤ _ := by rw [pow_mul]; gcongr

private theorem eventually_count (c : ℕ) : ∀ᶠ n : ℕ in atTop,
    ∀ s, n ≤ s → s ≤ n^c → circuitBits (n/10) s < 2^(n/10) := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt (4*c) (show (1:ℝ) < 2 by norm_num)
  obtain ⟨m,hm⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/20)))
  filter_upwards [eventually_ge_atTop (10*m+120)] with n hn
  intro s hs hc
  let q := n/10
  have hq : 12 ≤ q := by unfold q; omega
  have hnq : n ≤ q^2 := by nlinarith [show n ≤ 10*q+9 by unfold q; omega]
  have hsmall : (q:ℝ)^(4*c) / 2^q < 1/20 := hm q (by unfold q; omega)
  have hpow : 20*(q:ℝ)^(4*c) < 2^q := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 20)] at hsmall
    linarith
  calc
    _ ≤ 20*s^2 := code_le (by omega) (by omega)
    _ ≤ 20*((q^2)^c)^2 := by gcongr; exact hc.trans (Nat.pow_le_pow_left hnq _)
    _ = 20*q^(4*c) := by rw [← pow_mul, ← pow_mul]; ring_nf
    _ < 2^q := by exact_mod_cast hpow

-- Use the same finite cube enumeration as the finite theorem.
local instance (priority := high) {t q a d : ℕ} : DecidableEq (Vars t q a d) :=
  fun _ _ => Classical.propDecidable _

/-- Both bounds for the very same lexicographic truth table. For every fixed
polynomial degree the assertion holds uniformly over all sufficiently large
input dimensions, gate budgets, radii and gaps in the stated ranges. -/
theorem one_pass_tradeoff (c : ℕ) : ∀ᶠ n : ℕ in atTop,
    ∀ s K g : ℕ, n ≤ s → s ≤ n^c → 1 ≤ g → g ≤ K → K ≤ 2^(n/4) →
    ∃ (t a d : ℕ) (order : List (Point t (n/10) a d)),
      Fintype.card (Vars t (n/10) a d) = n ∧ order.Nodup ∧ order.toFinset = univ ∧
      order.Pairwise (fun x y => lexKey x ≤ lexKey y) ∧
      (∃ (S : Type) (_ : Fintype S) (B : ℕ) (M : Machine (Point t (n/10) a d) S),
        Fintype.card S ≤ 2^B ∧ (B:ℝ) ≤ 1000000000 * (n:ℝ)^(c*8) * tradeoff K g ∧
        Solves (circuits (Vars t (n/10) a d) s) K g (M.run order)) ∧
      (∀ (S R : Type) [Fintype S] [Fintype R] (B : ℕ)
        (M : R → Machine (Point t (n/10) a d) S) (w : R → ℝ),
        Fintype.card S ≤ 2^B →
        Correct (circuits (Vars t (n/10) a d) s) K g w (fun z => (M z).run order) →
        tradeoff K g ≤ 18874368 * (B:ℝ)) := by
  filter_upwards [eventually_ge_atTop 100, eventually_count c] with n hn hcount
  intro s K g hs hp hg hk hm
  obtain ⟨t,a,d,dim,_,both⟩ := headline hn hs (hcount s hs hp) hg hk hm
  obtain ⟨l,r,cut,sorted⟩ := lex_cut t (n/10) a d
  obtain ⟨⟨S,fin,M,sz,sol⟩,lb⟩ := both l r cut
  obtain ⟨lo,hi⟩ := scale_bounds hg hk
  refine ⟨t,a,d,l ++ r,dim,cut.1,cut.2.1,sorted,⟨S,fin,_,M,sz,?_,sol⟩,?_⟩
  · have hu : (overhead n s : ℝ) ≤ 1000000000 * (n:ℝ)^(c*8) := by
      exact_mod_cast polynomial_cost (by omega) hs hp
    rw [Nat.cast_mul]
    exact mul_le_mul hu lo (by positivity) (by positivity)
  · intro U R _ _ B P w hB hok
    have h : (scale K g : ℝ) ≤ 4718592 * (B:ℝ) := by exact_mod_cast lb U R B P w hB hok
    linarith

#print axioms one_pass_tradeoff

end
end Noise
