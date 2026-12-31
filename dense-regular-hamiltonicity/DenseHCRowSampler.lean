module

public import DenseHCTapes

@[expose] public section

namespace DenseHC.Factor.Sample
open Finset
open scoped Classical

variable {V I : Type} [Fintype V] [Fintype I]

theorem size_union_family {P : V → Prop} (Q : I → V → Prop) (h : ∀ i, P i → ∃ a, Q a i) :
    size P ≤ ∑ a, size (Q a) := by
  simp_rw [size_sum]
  rw [sum_comm (s := (univ : Finset I))]
  apply sum_le_sum
  intro i _
  by_cases hi : P i
  · obtain ⟨a,ha⟩ := h i hi
    exact (ind_mono (q := Q a i) fun _ => ha).trans
      (single_le_sum (fun j _ => ind_nonneg (Q j i)) (mem_univ a))
  · rw [ind,ite_eq_right hi]; exact sum_nonneg fun _ _ => ind_nonneg _

omit [Fintype I] in
theorem many {P : V → Prop} {w : V → ℝ} {u : ℝ} (nn : ∀ i, 0 ≤ w i)
    (h : ∀ i, P i → u ≤ w i) : u * size P ≤ ∑ i, w i := by
  rw [size_sum,mul_sum]
  apply sum_le_sum
  intro i _
  by_cases hi : P i
  · simpa only [ind,ite_eq_left hi,mul_one] using h i hi
  · simpa only [ind,ite_eq_right hi,mul_zero] using nn i

/-- One tuple per output index is enough. For *every* large set almost
all tuples hit it; for *every* tiny mask almost all tuples avoid it. -/
structure Rows {V : Type} [Fintype V] {r : ℕ} (t : V → Fin r → V) (c η q : ℝ) : Prop where
  hit : ∀ P : V → Prop, c * Nat.card V ≤ size P →
    size (fun i => ¬ ∃ j, P (t i j)) ≤ q * Nat.card V
  avoid : ∀ P : V → Prop, size P ≤ η * Nat.card V →
    size (fun i => ∃ j, P (t i j)) ≤ q * Nat.card V

theorem row_sampler {c q : ℝ} (cp : 0 < c) (qp : 0 < q) :
    ∃ r : ℕ, 0 < r ∧ ∃ η : ℝ, 0 < η ∧ ∀ (U : Type) [Fintype U] [Nonempty U],
      ∃ t : U → Fin r → U, Rows t c η q := by
  obtain ⟨h,hh⟩ := exists_nat_gt (2 / q)
  have hp : 0 < h := by exact_mod_cast lt_trans (by positivity : 0 < 2/q) hh
  let C : ℝ := 2 ^ h
  have hc : 0 < C := by unfold C; positivity
  obtain ⟨r,rp,tail⟩ := enough_trials cp hc
  let η : ℝ := min (c/2) (1 / (C * r))
  have ep : 0 < η := lt_min (by positivity) (by positivity)
  have ec : η < c := (min_le_left _ _).trans_lt (by linarith)
  have tiny : η * (C*r) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨r,rp,η,ep,?_⟩
  intro U _ _
  let P := fun (x : U → Bool) a => x a = true
  let F := fun (x : U → Bool) (_ : U) (y : Fin r → U) =>
    if c ≤ mass (P x) then ¬ ∃ j, P x (y j) else mass (P x) ≤ η ∧ ∃ j, P x (y j)
  have bound (x : U → Bool) (i : U) : C * mass (F x i) ≤ 1 := by
    by_cases large : c ≤ mass (P x)
    · refine (mul_le_mul_of_nonneg_left (mass_mono ?_) hc.le).trans (tail U (P x))
      intro y bad
      have miss : ¬ ∃ j, P x (y j) := by simpa only [F,ite_eq_left large] using bad
      have zero : mass (fun j => P x (y j)) = 0 := by
        have no : ∀ j, ¬ P x (y j) := not_exists.mp miss
        simp [mass,mean,ind,no]
      rw [zero,zero_sub,abs_neg,abs_of_nonneg (mass_range _).1]; exact large
    by_cases rare : mass (P x) ≤ η
    · have e : F x i = (fun y => ∃ j, P x (y j)) := by funext y; simp [F,large,rare]
      rw [e]
      have hit := count_hit (Fin r) (P x)
      rw [Nat.card_eq_fintype_card,Fintype.card_fin] at hit
      have le := hit.trans (mul_le_mul_of_nonneg_left rare (Nat.cast_nonneg _))
      have bound := mul_le_mul_of_nonneg_left le hc.le
      have change_type {D : Type} {a b : Fintype D} {Q : D → Prop}
          (h : C * @mass D a Q ≤ C * (r * η)) : C * @mass D b Q ≤ 1 := by
        rw [Subsingleton.elim b a]
        exact h.trans (by linarith only [tiny])
      exact change_type bound
    · have none : ∀ y, ¬ F x i y := by intro y; simp [F,large,rare]
      simp [mass,mean,ind,none]
  have width : Nat.card (U → Bool) ≤ 2 ^ (1 * Nat.card U) := by simp [Nat.card_eq_fintype_card]
  obtain ⟨t,ok⟩ := universal width (by push_cast; linarith [(div_lt_iff₀ qp).mp hh] :
    (1 : ℕ) + (1 : ℝ) ≤ h * q) hp F bound
  have trueBound (Q : U → Prop) :
      size (fun i => if c ≤ mass Q then ¬ ∃ j, Q (t i j) else mass Q ≤ η ∧ ∃ j, Q (t i j)) ≤
        q * Nat.card U := by
    let x := fun a => decide (Q a)
    have eq : P x = Q := by funext a; simp [P,x]
    have le := ok x
    unfold F at le; rw [eq] at le; exact le
  refine ⟨t,?_,?_⟩
  · intro Q large
    have le : c ≤ mass Q := by rw [mass_eq,le_div_iff₀ (denominator U)]; exact large
    simpa only [ite_eq_left le] using trueBound Q
  · intro Q small
    have le : mass Q ≤ η := by rw [mass_eq,div_le_iff₀ (denominator U)]; exact small
    simpa only [ite_eq_right (not_le.mpr (le.trans_lt ec)),le,true_and] using trueBound Q

/-- Reusable simultaneously for the exceptional templates and for the
error set of each individual nonexcluded coordinate. -/
def Halves {r b b' : ℕ} (t : Fin b' → Fin r → Fin b) (p : ℝ) :=
  ∀ P : Fin b → Prop, size P ≤ b / (100 : ℝ) →
    size (fun i => r / (10 : ℝ) < size (fun j => P (t i j))) ≤ p / 2 * b'

theorem half_sampler {p : ℝ} (pp : 0 < p) :
    ∃ r : ℕ, 0 < r ∧ ∀ b b' : ℕ, 0 < b → b ≤ 2*b' →
      ∃ t : Fin b' → Fin r → Fin b, Halves t p := by
  obtain ⟨r,rp,all⟩ := fixed (by norm_num : (0 : ℝ) < 1/20) (half_pos pp) 2
  refine ⟨r,rp,?_⟩
  intro b b' bp h
  let _ : NeZero b := ⟨bp.ne'⟩
  let _ : NeZero r := ⟨rp.ne'⟩
  have width : Nat.card (Fin b → Bool) ≤ 2 ^ (2 * Nat.card (Fin b')) := by
    simpa [Nat.card_eq_fintype_card] using Nat.pow_le_pow_right (by decide : 0 < 2) h
  obtain ⟨t,ok⟩ := all _ _ _ width (fun x _ i => x i = true)
  refine ⟨t,?_⟩
  intro P small
  have le := ok (fun i => decide (P i))
  simp only [decide_eq_true_eq,Nat.card_eq_fintype_card,Fintype.card_fin] at le
  refine (size_mono ?_).trans le
  intro i bad
  have high : 1 / 10 < mass (fun j => P (t i j)) := by
    rw [mass_eq,lt_div_iff₀ (denominator (Fin r)),Nat.card_eq_fintype_card,Fintype.card_fin]
    linarith
  have low : mass P ≤ 1 / 100 := by
    rw [mass_eq,div_le_iff₀ (denominator (Fin b)),Nat.card_eq_fintype_card,Fintype.card_fin]
    linarith
  exact (by linarith only [high,low] : 1/20 ≤ mass (fun j => P (t i j)) - mass P).trans (le_abs_self _)

end DenseHC.Factor.Sample
