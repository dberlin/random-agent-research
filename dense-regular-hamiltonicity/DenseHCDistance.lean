module

public import DenseHCRank
public import DenseHCRounds

@[expose] public section

namespace DenseHC.Factor.Approx
open scoped Classical
open Finset

variable {V : Type} [Fintype V] {A R G : DGraph V} {r : V ⊕ V → ℕ} {d : ℕ}

/-- The sum of discrepant edge lengths is exactly the rank-weighted sum of
copy deviations. Deficient columns have the opposite sign. -/
theorem length_identity (A : DGraph V) (reg : Regular R d) (r : V ⊕ V → ℕ) :
    (∑ i, ∑ j, span r A R i j) =
      (∑ i, row A d i * r (.inl i)) + ∑ j, - col A d j * r (.inr j) := by
  let E := fun i j => ind (A i j) - ind (R i j)
  have rows : ∀ i, ∑ j, E i j = row A d i := by
    intro i
    unfold E row
    rw [sum_sub_distrib,← size_sum,← size_sum,size_nat (R i),(reg i).1]
  have cols : ∀ j, ∑ i, E i j = col A d j := by
    intro j
    unfold E col
    rw [sum_sub_distrib,← size_sum,← size_sum,size_nat (fun i => R i j),(reg j).2]
  have eq : ∀ i j, span r A R i j = E i j * r (.inl i) + -(E i j * r (.inr j)) := by
    intro i j; unfold span E; ring
  simp_rw [eq,sum_add_distrib]
  congr 1
  · apply sum_congr rfl
    intro i _; rw [← sum_mul,rows]
  · rw [sum_comm]
    apply sum_congr rfl
    intro j _; rw [sum_neg_distrib,← sum_mul,cols,neg_mul]

private theorem young (x a n δ : ℝ) (ha : 0 ≤ a) (le : a ≤ 2 * n) :
    δ * (x * a) ≤ x ^ 2 + δ ^ 2 * n ^ 2 := by
  have sq := pow_le_pow_left₀ ha le 2
  linarith only [sq_nonneg (x - δ * a / 2),mul_le_mul_of_nonneg_left sq (sq_nonneg δ)]

theorem Rank.length_bound (rank : Rank A R r) (reg : Regular R d) (δ : ℝ) :
    δ * (∑ i, ∑ j, span r A R i j) ≤ energy A d + 2 * δ ^ 2 * (Nat.card V : ℝ) ^ 3 := by
  have line : ∀ (x : V → ℝ) (a : V → V ⊕ V),
      δ * (∑ i, x i * r (a i)) ≤ (∑ i, x i ^ 2) + δ ^ 2 * (Nat.card V : ℝ) ^ 3 := by
    intro x a
    have le := sum_le_sum (s := univ) fun i _ => young (x i) (r (a i)) (Nat.card V) δ
      (Nat.cast_nonneg _) (by exact_mod_cast rank.bounded (a i))
    rw [← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card] at le
    linarith only [le]
  have colBound := line (fun j => - col A d j) Sum.inr
  simp only [neg_sq] at colBound
  rw [length_identity A reg,energy]
  linarith only [line (row A d) Sum.inl,colBound]

theorem Rank.distance_bound (rank : Rank A R r) {u : ℝ} (hu : 0 ≤ u) :
    u * distance A R ≤ (∑ i, ∑ j, span r A R i j) + u * (Nat.card V * (2 * u)) := by
  have le := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => rank.arc hu i j
  simp_rw [sum_add_distrib,← mul_sum] at le
  have shortBound := sum_le_sum (s := univ) fun i _ => rank.near hu i
  rw [← entries,sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card] at shortBound
  rw [entries_sum] at shortBound
  rw [distance,entries_sum]
  exact le.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left shortBound hu))

noncomputable def tolerance (χ : ℝ) := (χ ^ 2 / 32) ^ 2

theorem Rank.close (rank : Rank A R r) (reg : Regular R d) {χ : ℝ} (pos : 0 < χ)
    (hn : 0 < Nat.card V) (small : energy A d ≤ tolerance χ * (Nat.card V : ℝ) ^ 3) :
    distance A R ≤ χ * (Nat.card V : ℝ) ^ 2 := by
  let n : ℝ := Nat.card V
  have np : 0 < n := by unfold n; positivity
  let u := χ * n / 4
  let δ := χ ^ 2 / 32
  have hp : 0 < δ := by unfold δ; positivity
  have hu : 0 < u := by unfold u; positivity
  have dist := mul_le_mul_of_nonneg_left (rank.distance_bound hu.le) hp.le
  have length := rank.length_bound reg δ
  apply le_of_mul_le_mul_left _ (mul_pos hp hu)
  unfold n at np
  unfold u δ n at dist ⊢
  unfold δ at length
  unfold tolerance at small
  linarith only [dist,length,small,mul_nonneg (pow_nonneg pos.le 4) (pow_nonneg np.le 3)]

/-- Accuracy holds for a closest factor of the graph. The chosen factor may
depend arbitrarily on the entire output matrix. -/
theorem approximate {χ : ℝ} (pos : 0 < χ) :
    ∃ m t : ℕ, ∃ hm : 0 < m, ∀ n ≥ m, ∀ d : ℕ, ∀ G : DGraph (Fin n),
      (∃ R, Contains G R ∧ Regular R d) →
      let A := run (tolerance χ) (bucket n hm) d G t
      Contains G A ∧ ∃ R, Contains G R ∧ Regular R d ∧ distance A R ≤ χ * (n : ℝ) ^ 2 := by
  have tp : 0 < tolerance χ := by unfold tolerance; positivity
  obtain ⟨m,t,hm,width,time⟩ := rounds tp
  refine ⟨m,t,hm,?_⟩
  intro n le d G feasible
  let _ : NeZero n := ⟨(hm.trans_le le).ne'⟩
  have s := schedule hm le width tp
  have act := run_actual (tolerance χ) (bucket n hm) d G t
  obtain ⟨R,sub,reg,acyclic⟩ := closest act feasible
  obtain ⟨r,rank⟩ := rank_exists acyclic
  have en := s.converges sub reg reg.atMost time
  have dist := rank.close reg pos s.order en
  rw [Nat.card_eq_fintype_card,Fintype.card_fin] at dist
  exact ⟨act,R,sub,reg,dist⟩

end DenseHC.Factor.Approx
