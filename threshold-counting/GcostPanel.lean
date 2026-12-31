module

public import GcostPrecision
public import GcostRoster
public import GcostFinalGuard

@[expose] public section

/-! Polynomial setup and panel bounds. The scalar size supplied to Theorem 1 includes
the solver and sign scans; it is not inferred from the derived matrix L+E. -/

namespace ThresholdCounting.Gcost
open Finset Counted ProductPanel Guard7 ProjectionGuard ProjectionGuard.GuardPanel
open ThresholdCounting.ProjectionGuard.Gcost
open scoped Classical
noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 100000

def height (T d : ℕ) := (T^(2^d))^10000000

lemma pow_le_height {T : ℕ} (d : ℕ) {k : ℕ} (h : 2 ≤ T) (hk : k ≤ 10000000) :
    (T^(2^d))^k ≤ height T d := by
  unfold height
  generalize 10000000 = n at *
  exact Nat.pow_le_pow_right (by positivity) hk

lemma le_height {T : ℕ} (d : ℕ) {k : ℕ} (h : 2 ≤ T) (hk : k ≤ 10000000) :
    T^k ≤ height T d := by
  have hT : T ≤ T^(2^d) := Nat.le_self_pow (by positivity) T
  exact (Nat.pow_le_pow_left hT k).trans (pow_le_height d h hk)

lemma height_ge {T : ℕ} (d : ℕ) (h : 2 ≤ T) : T ≤ height T d :=
  (le_of_eq (pow_one T).symm).trans (le_height d h (by decide))

lemma panel_exp {T d : ℕ} (h : 2 ≤ T) :
    (T^210)^(18620 * 2^(max 1 d)) ≤ height T d := by
  unfold height
  rw [← pow_mul, ← pow_mul]
  apply Nat.pow_le_pow_right (by omega)
  have he := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show max 1 d ≤ d+1 by omega)
  rw [pow_succ] at he
  omega

/-- The charge of one orientation before materializing the table. -/
abbrev oriB (g G W m : ℕ) := orientationReads m + ((m + 1) * (m * (chg G W + chg G W + 1) + chg G W)
  + (m + 1) * (2 * (4 * ((2 * g + 1) * m) + 5) ^ 2))

lemma solver_poly {m v g T : ℕ} (ht : 2 ≤ T) (hm : m ≤ T) (hv : v ≤ T) (hg : g ≤ T) :
    stepBits g m v ≤ T^120 ∧ trialB g m v ≤ T^150 := by
  have : Fact (2 ≤ T) := ⟨ht⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have := pw_of_le hm
  have := pw_of_le hv
  have := pw_of_le hg
  have ha : allBits g m v ≤ T^45 := by
    unfold allBits etaBits nBits ucBits uBits gamB gvBits solveBits
    exact Pw.bound1 T _ ht (by decide)
  have := pw_of_pow ha
  have hs : stepBits g m v ≤ T^120 := by
    unfold stepBits stepUnit chg
    exact Pw.bound1 T _ ht (by decide)
  have := pw_of_pow hs
  refine ⟨hs, ?_⟩
  unfold trialB chg
  exact Pw.bound1 T _ ht (by decide)

variable {ι D K : Type} [Fintype ι] [Fintype D]
    [Fintype K] {d : ℕ} {L E : ι → D → ℚ} {θ : ι → ℚ}
    {β : K → ι → ℚ} {τ : K → ℚ} {μ : D → Bool → ℚ} {ε ξ : ℚ} {T : ℕ}

lemma patch_poly (h : Budget L E θ β τ μ ε T) :
    pcb L E θ ≤ T^160 ∧ oriB (pbits L E θ) (pG L E θ) (pW ι D) (Fintype.card ι) ≤ T^160 ∧
      offsetB (Fintype.card ι) (Fintype.card D) (gdata L E θ) ≤ T^30 := by
  have : Fact (2 ≤ T) := ⟨h.two⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have := pw_of_le h.rows
  have := pw_of_le h.cols
  have := pw_of_le h.gdata_le
  have hp : pbits L E θ ≤ T^20 := by
    unfold pbits offBits solveBits
    exact Pw.bound1 T _ h.two (by decide)
  have := pw_of_pow hp
  have hg : pG L E θ ≤ T^45 := by
    unfold pG ansBits
    exact Pw.bound1 T _ h.two (by decide)
  have := pw_of_pow hg
  unfold pcb patchCost oriB pW chg ansBits
  exact ⟨Pw.bound1 T _ h.two (by decide), Pw.bound1 T _ h.two (by decide),
    Pw.bound1 T _ h.two (by decide)⟩

lemma exec_poly_bound [DecidableEq ι] {ν : D → Bool → ℚ} (h : Budget L E θ β τ μ ε T) (p : Precision L ξ T)
    (hw : ∀ j b, scalarBits (ν j b) ≤ T) :
    execSize (L + E) θ β τ ν (perCall (realRows L) ξ) ≤ T^40 := by
  have hw' : (∑ j, ∑ b, scalarBits (ν j b)) ≤ Fintype.card D * (2*T) := by
    rw [← card_univ, ← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun j _ => ?_
    rw [Fintype.sum_bool, two_mul]
    exact Nat.add_le_add (hw _ _) (hw _ _)
  have : Fact (2 ≤ T) := ⟨h.two⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have := pw_of_le h.rows
  have := pw_of_le h.cols
  have := pw_of_le h.tests
  have := pw_of_le (le_refl T)
  have := pw_of_pow h.data
  have := pw_of_pow p.bits
  unfold execSize
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl hw') le_rfl) le_rfl).trans ?_
  exact Pw.bound1 T _ h.two (by decide)

variable [DecidableEq D] [DecidableEq ι] [DecidableEq K]

private lemma panel_base {x y : ℕ} (ht : 2 ≤ T) (hx : x ≤ T^20) (hy : y ≤ T) :
    T^200 + x + y ≤ T^210 := by
  have : Fact (2 ≤ T) := ⟨ht⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have := pw_of_le (le_refl T)
  have := pw_of_pow hx
  have := pw_of_le hy
  exact Pw.bound1 T _ ht (by decide)

private lemma panel_count {x n : ℕ} (d : ℕ) (ht : 2 ≤ T) (hx : x ≤ T^210) (hn : n ≤ 266) :
    x^n ≤ height T d := by
  refine (Nat.pow_le_pow_left hx n).trans ?_
  rw [← pow_mul]
  exact le_height d ht (by omega)

omit [DecidableEq D] [DecidableEq ι] [DecidableEq K] in
private lemma charge_bound (h : Budget L E θ β τ μ ε T) : patchCharge L E θ ≤ T^200 := by
  have : Fact (2 ≤ T) := ⟨h.two⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have := pw_of_le h.rows
  obtain ⟨hp, _, hco⟩ := patch_poly h
  have := pw_of_pow hp
  have := pw_of_pow hco
  have := pw_of_pow (solver_poly h.two h.rows h.cols h.gdata_le).1
  unfold patchCharge
  exact Pw.bound1 T _ h.two (by decide)

private lemma both_bounds {x y m n v w : ℕ} (d : ℕ) (ht : 2 ≤ T)
    (hex : x ≤ T^200) (hb : T^200 + y + m ≤ T^210)
    (hc : v ≤ (T^200 + y + m)^(18620 * 2^max 1 d)) (hlen : w ≤ (x+y+m)^n) (hn : n ≤ 266) :
    v ≤ height T d ∧ w ≤ height T d :=
  ⟨hc.trans ((Nat.pow_le_pow_left hb _).trans (panel_exp ht)),
   hlen.trans (panel_count d ht ((Nat.add_le_add (Nat.add_le_add hex (le_refl y))
     (le_refl m)).trans hb) hn)⟩

lemma panel_bounds (h : Budget L E θ β τ μ ε T) (p : Precision L ξ T)
    (sparse : ∀ i, (rowSupport (realRows E) i).card ≤ d) (hx : 0 < ξ) {ν : D → Bool → ℚ}
    (hw : ∀ j b, scalarBits (ν j b) ≤ T) (z : Term (realRows L))
    (a : SparseKey (realRows E) z.1.val) :
    let hd := perCall_pos (realRows L) hx
    (cguardA L E θ β τ sparse ν hd z a (RowPlan.spec E z.1.val) (PanelInput.spec L E θ β τ)).cost ≤ height T d ∧
      CScore.ecount (panelOrder D) (panelOrder (Label z.1.val K))
        (panelBits (L+E) β τ θ z.1.val) hd ≤ height T d := by
  intro hd
  have hs : PanelCost.size (panelBits (L+E) β τ θ z.1.val) ≤ T :=
    (size_le_star (bits (L+E) θ) (bits β τ) z.1).trans h.star
  have hex : execSize (L+E) θ β τ ν (perCall (realRows L) ξ) ≤ T^200 :=
    (exec_poly_bound h p hw).trans (Nat.pow_le_pow_right ((by decide : 1 ≤ 2).trans h.two)
      (by decide : 40 ≤ 200))
  have hg := cguardA_cost L E θ β τ sparse ν hd z a hex (charge_bound h)
  have hn := guard_execute_length (θ := θ) (L+E) β τ ν hd z
  have hb := panel_base h.two p.inv hs
  exact both_bounds (n := 266) d h.two hex hb hg hn le_rfl

end
end ThresholdCounting.Gcost
