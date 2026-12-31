module

public import GuardSparse2Bank
public import GuardSparse2Bounds

@[expose] public section

namespace ThresholdCounting.Gcost
open Finset Counted ProductPanel Guard7 ProjectionGuard ProjectionGuard.GuardPanel
open ProjectionGuard.Sparse2 ProjectionGuard.Gcost
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 100000

variable {ι D K : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D]
    [Fintype K] {L E : ι → D → ℚ} {θ : ι → ℚ} {d T : ℕ}
    {β : K → ι → ℚ} {τ : K → ℚ} {μ : D → Bool → ℚ} {ε : ℚ}

private lemma slot_arith {x y v : ℕ} (hv : 2 ≤ v) (hx : x ≤ v) (hy : y ≤ v) :
    x + 1 + (y + v*y) ≤ v^5 := by
  have : Fact (2 ≤ v) := ⟨hv⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have := pw_of_le hx
  have := pw_of_le hy
  have := pw_of_le (le_refl v)
  exact Pw.bound1 v _ hv (by decide)

private lemma store_arith {x y v : ℕ} (hv : 2 ≤ v) (hx : x ≤ v) (hy : y ≤ v) :
    x + y * (v^5 + 1) ≤ v^10 := by
  have : Fact (2 ≤ v) := ⟨hv⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have := pw_of_le hx
  have := pw_of_le hy
  have := pw_of_le (le_refl v)
  exact Pw.bound1 v _ hv (by decide)

private lemma bank_scale (d n : ℕ) (ht : 2 ≤ T) (hn : 170 ≤ n) (hm : n*10 ≤ 10000000) :
    ∃ v : ℕ, T^(2^d) ≤ v ∧ T^n ≤ v ∧ T^170 ≤ v ∧ v^10 ≤ height T d := by
  have hu : T ≤ T^(2^d) := Nat.le_self_pow (by positivity) _
  have hv := Nat.pow_le_pow_left hu n
  refine ⟨(T^(2^d))^n, Nat.le_self_pow (by omega) _, hv,
    (Nat.pow_le_pow_right (by omega) hn).trans hv, ?_⟩
  rw [← pow_mul]
  exact pow_le_height d ht hm

lemma sparseBank_bound (h : Budget L E θ β τ μ ε T)
    (H : SparseDiff (realRows L) (realRows E) d) (hd : 2^d ≤ T) :
    (sparseBank θ H).cost ≤ height T d := by
  let U := T^(2^d)
  have ht : T ≤ U := Nat.le_self_pow (by positivity) T
  have hu := h.two.trans ht
  obtain ⟨V, huv, ht5, ht170, hv10⟩ := bank_scale d 5000 h.two (by decide) (by decide)
  have hv := hu.trans huv
  have hs : (sparseSlots θ H).cost ≤ (sparseRoster L).toList.length * (V^5 + 1) := by
    unfold sparseSlots
    refine Families.cfillD_cost _ _ _ fun I => ?_
    simp only [bind_cost, pure_cost, Nat.add_zero]
    refine (compileSparse_cost θ H I).trans ((Nat.add_le_add (Nat.add_le_add h.cols le_rfl)
      (Nat.add_le_add (sparsePrepareCost_poly h.two h.gdata_le h.rows h.cols)
        ((sparseSheetsCost_poly h.two h.gdata_le h.rows h.cols hd).trans
          (Nat.mul_le_mul_right _ ((sparsePower h.a I).trans huv))))).trans ?_)
    exact slot_arith hv (ht.trans huv) ht5
  have hc := (cterms_cost h).trans ht170
  have hl := (sparseRoster_length L).trans (h.a.trans (ht.trans huv))
  exact (Nat.add_le_add le_rfl hs).trans ((store_arith hv hc hl).trans hv10)

#print axioms sparseBank_bound
end
end ThresholdCounting.Gcost
