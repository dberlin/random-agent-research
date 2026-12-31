module
public import TapeWidth

@[expose] public section
namespace ThresholdCounting.TapeConsumer.Validation
open AnsweringTape ProductPanel Finset Counted

/-- A separately accessible nonnegative integer, encoded by a unary length
prefix followed by exactly that many binary digits. Only G+1 prefix cells
are probed: an overlong bound accepts immediately, with no payload read. -/
def compareCap (G x b : ℕ) : Counted Bool :=
  let probes := min (Nat.clog 2 (b+1)) (G+1)
  if G < probes then ⟨true, G+1⟩
  else ⟨decide (x ≤ b), G+1 + G + opCost x b⟩

def capPrice (G : ℕ) := G+1 + G + opB G

theorem compare_spec {G x : ℕ} (b : ℕ) (hx : x ≤ 2^G) :
    ((compareCap G x b).val = true ↔ x ≤ b) ∧ (compareCap G x b).cost ≤ capPrice G := by
  by_cases short : Nat.clog 2 (b+1) ≤ G
  · have hb : b ≤ 2^G := (Nat.le_succ b).trans
      ((Nat.le_pow_clog (by decide : 1 < 2) _).trans (pow_le_pow_of short))
    have stop := not_lt.mpr ((min_le_left _ (G+1)).trans short)
    simp only [compareCap,ite_eq_right stop]
    exact ⟨by simp, Nat.add_le_add_left (opCost_nat hx hb) _⟩
  · have test : G < min (Nat.clog 2 (b+1)) (G+1) := lt_min (lt_of_not_ge short) (Nat.lt_succ_self _)
    have high : 2^G ≤ b := le_of_not_gt fun h => short (Nat.clog_le_of_le_pow h)
    simp only [compareCap,ite_eq_left test]
    exact ⟨by simp [hx.trans high],
      (Nat.le_add_right (G+1) G).trans (Nat.le_add_right _ _)⟩

variable {v : ℕ} (r : AnsweringTape.Record v v) (p d : ℕ)

/-- There is one scope comparison for every literal table, independently
of scope size or whether an earlier table is rejected. -/
def scopes : Counted Bool :=
  let test := fun i j => compareCap (4*r.length p) (r.table i j).scope.card d
  ⟨decide (∀ i j, (test i j).val = true), ∑ i, ∑ j, (test i j).cost⟩

private theorem scope_fits (i : Fin r.count) (j : Fin (r.terms i)) :
    (r.table i j).scope.card ≤ 2^(4*r.length p) := by
  have small := (card_le_univ (r.table i j).scope).trans ((Fintype.card_fin v).le.trans (v_bound r p))
  exact (small.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 4))).trans (le_two_pow_self _)

theorem scopes_val : (scopes r p d).val = true ↔ ∀ i j, (r.table i j).scope.card ≤ d := by
  simp only [scopes,decide_eq_true_eq]
  exact forall_congr' fun i => forall_congr' fun j => (compare_spec d (scope_fits r p i j)).1

theorem scopes_cost : (scopes r p d).cost ≤ r.length p * (r.length p * capPrice (4*r.length p)) := by
  have rows_le := count_bound r p
  rw [Order.length,Fintype.card_fin] at rows_le
  simp only [scopes]
  refine le_trans (b := ∑ _i : Fin r.count, r.length p * capPrice (4*r.length p)) ?_ ?_
  · refine sum_le_sum fun i _ => ?_
    have cells_le := tis_js (fair v) (letters v) (ord v) (rows r) (cells r) r.table r.threshold (eps p) i
    rw [Order.length,Fintype.card_fin] at cells_le
    have cell := sum_le_sum (s := univ) fun j _ => (compare_spec d (scope_fits r p i j)).2
    refine cell.trans ?_
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    exact Nat.mul_le_mul_right _ cells_le
  · rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    exact Nat.mul_le_mul_right _ rows_le

end ThresholdCounting.TapeConsumer.Validation
