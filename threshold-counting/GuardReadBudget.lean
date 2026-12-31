module
public import GuardCertifiedBudget
public import GuardQuery

@[expose] public section
noncomputable section
namespace ThresholdCounting.Gcost.CertifiedRows
open Counted ProductPanel ProjectionGuard

private lemma comparison_price {T m n g : ℕ} (big : 2 ≤ T) (hm : m ≤ T) (hn : n ≤ T)
    (hg : g ≤ T^3) : compareRowsB m n g ≤ T^40 := by
  have : Fact (2 ≤ T) := ⟨big⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have := pw_of_le hm
  have := pw_of_le hn
  have := pw_of_pow hg
  have sum : sumB n (m+n+n+1) g ≤ T^26 := by
    unfold sumB
    exact Pw.bound1 T _ big (by decide)
  have := pw_of_pow sum
  unfold compareRowsB
  exact Pw.bound1 T _ big (by decide)

variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] {L E : I → J → ℚ} {θ : I → ℚ} {β : K → I → ℚ} {τ : K → ℚ}
    {M : I → ℕ} {N : K → ℕ} {μ : J → Bool → ℚ} {ε : ℚ} {T : ℕ}

/-- Use the original circuit dictionaries. No inequality between its
canonical width product and the supplied one is needed: the read path
has no width-dependent panel and performs no denominator clearing. -/
lemma Paid.gates (h : Paid L E θ β τ M N μ ε T) (x : J → Bool) :
    (csumRows L E).cost + (Query.gates (L+E) θ β τ x).cost ≤ T^80 := by
  have w (i : I) (j : J) : Fits ((L+E) i j) (T+T+1) := (h.left i j).add (h.residual i j)
  have t (i : I) : Fits (θ i) (T+T+1) := (h.bottom i).mono (by omega)
  unfold Query.gates csumRows
  rw [bind_cost,tick_cost,bind_cost]
  refine (Nat.add_le_add (Nat.add_le_add le_rfl (ctotal2_cost (0:ℚ) (fun i j => cadd (L i j) (E i j))
    (fun i j => opCost_le' (h.left i j) (h.residual i j) le_rfl le_rfl)))
    (Nat.add_le_add (ccompareRows_cost x w t) (ccompareRows_cost _ h.top h.threshold))).trans ?_
  have : Fact (2 ≤ T) := ⟨h.big⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have := pw_of_le (le_refl T)
  have := pw_of_le h.rows
  have := pw_of_le h.cols
  have bot : T+T+1 ≤ T^3 := Pw.bound1 T _ h.big (by decide)
  have top : T ≤ T^3 := Nat.le_self_pow (by decide) _
  refine (Nat.add_le_add le_rfl (Nat.add_le_add
    (comparison_price h.big h.rows h.cols bot)
    (comparison_price h.big h.tests h.rows top))).trans ?_
  exact Pw.bound1 T _ h.big (by decide)

lemma Paid.read_cost (h : Paid L E θ β τ M N μ ε T) {m : ℕ} (ko : Order K)
    (xs : Fin m → J → Bool) (table : Certified.Records.Query) :
    (Query.ask L E θ β τ ko xs table).cost ≤ T^80 + EmpiricalAnswer.runB m
      (m + (T^80 + (ko.items.length*(ko.items.length+1) + table.length*(4*ko.items.length+8)))) := by
  simp only [Query.ask,bind_cost,csumRows_val]
  refine Nat.add_le_add ((Nat.le_add_right _ _).trans (h.gates (fun _ => false)))
    (EmpiricalAnswer.run_cost _ ?_)
  intro j
  simp only [Query.row,bind_cost,tick_cost]
  refine Nat.add_le_add le_rfl (Nat.add_le_add ((Nat.le_add_left _ _).trans (h.gates (xs j)))
    (Nat.add_le_add (cmapM_cost _ _ ?_) (Certified.Records.scan_cost _ _ _)))
  intro i _
  simp

end ThresholdCounting.Gcost.CertifiedRows
