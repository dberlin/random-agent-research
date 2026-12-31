module

public import DenseHCMoveAssignment
public import DenseHCAccurate

@[expose] public section

namespace DenseHC.Factor.Assign
open Finset
open scoped Classical

variable {V I : Type} {m : Menu V I} {q p r : Labels V I}

/-- The initial assignment keeps every allowed provisional label, or uses
one of the other allowed labels; if the menu is empty its value is immaterial. -/
def Starts (M : V → I → Prop) (q r : V → I) := ∀ i,
  (M i (q i) → r i = q i) ∧ ((∃ a, M i a) → M i (r i))

def Initial (m : Menu V I) (q r : Labels V I) := Starts m.row q.row r.row ∧ Starts m.col q.col r.col

theorem Initial.legal (h : Initial m q r) (ok : LegalAssignment m p) : LegalAssignment m r :=
  ⟨fun i => (h.1 i).2 ⟨_,ok.1 i⟩,fun i => (h.2 i).2 ⟨_,ok.2 i⟩⟩

variable [Fintype V]

theorem Starts.close {M : V → I → Prop} {f g t : V → I} (h : Starts M f g)
    (ok : ∀ i, M i (t i)) : errors f g ≤ errors f t := by
  apply size_mono
  intro i err equal
  exact err ((h i).1 (equal.symm ▸ ok i)).symm

theorem Initial.close (h : Initial m q r) (ok : LegalAssignment m p) : changes q r ≤ changes q p :=
  add_le_add (h.1.close ok.1) (h.2.close ok.2)

variable [Fintype I]

/-- Promise-free output invariant for a solver. It may return arbitrary labels
if no permitted complete assignment exists. -/
def Optimized (m : Menu V I) (q r : Labels V I) := ∀ p, LegalAssignment m p →
  LegalAssignment m r ∧ potential r ≤ potential p ∧ changes q r ≤ changes q p +
    2 * Fintype.card I * (potential p + 2 * changes q p)

theorem solution (r : ℕ → Labels V I) (start : Initial m q (r 0))
    (steps : ∀ t, t < Nat.card V → LegalAssignment m (r t) → Iteration m (r t) (r (t+1))) :
    Optimized m q (r (Nat.card V)) := by
  intro p ok
  have legal := start.legal ok
  have valid : ∀ t ≤ Nat.card V, LegalAssignment m (r t) := by
    intro t
    induction t with
    | zero => exact fun _ => legal
    | succ t ih => exact fun h => (steps t h (ih (Nat.le_of_succ_le h))).legal
  obtain ⟨good,minim,cost⟩ := optimize m r legal (fun t h => steps t h (valid t h.le))
  have near := start.close ok
  have upper : potential (r 0) ≤ potential p + 2 * changes q p := by
    linarith only [potential_change (r 0) p,changes_triangle (r 0) q p,changes_symm q (r 0),near]
  refine ⟨good,minim p ok,?_⟩
  exact (changes_triangle _ (r 0) _).trans (add_le_add near
    (cost.trans (mul_le_mul_of_nonneg_left upper (by positivity))))

theorem optimal_imbalance {b : ℕ} (better : potential r ≤ potential p) (imb : Imbalance p b) :
    Imbalance r b := by
  obtain ⟨s,peak⟩ := peak_set p
  exact imbalance_iff.mpr fun u => (excess_le r u).trans (better.trans
    (peak.le.trans (imbalance_iff.mp imb s)))

end DenseHC.Factor.Assign

namespace DenseHC.Factor.Design
open Assign
open scoped Classical

variable {α : ℝ} (d : Design α)

noncomputable def accuracy := d.c / (256 * (d.K + 1))

theorem accuracy_pos : 0 < d.accuracy := by have := d.small; unfold accuracy; positivity

def Ample (n : ℕ) := d.Large n ∧ 128 * (d.K : ℝ) * d.imbalanceCap ≤ d.c * n

theorem eventually_ample : ∃ M : ℕ, ∀ n ≥ M, d.Ample n := by
  obtain ⟨m,hm⟩ := d.eventually_large
  obtain ⟨k,hk⟩ := exists_nat_gt (128 * (d.K : ℝ) * d.imbalanceCap / d.c)
  refine ⟨max m k,?_⟩
  intro n hn
  have le := hk.trans_le (Nat.cast_le.mpr (show k ≤ n by omega))
  exact ⟨hm n (by omega),by linarith [(div_lt_iff₀ d.small).mp le]⟩

variable {d} {n k D j : ℕ} {ε : ℝ} {p q r : Labels (Fin n) (Fin k)}
  {G R : DGraph (Fin n)} {g : Fin k → Fin k}

theorem Target.optimized (t : d.Target G R D j ε p g) (sub : Contains G R) (large : d.Ample n)
    (close : changes (p.map g) q ≤ d.accuracy * n)
    (sol : Optimized (eligible G q (2 * (d.c * n))) q r) :
    Imbalance r d.imbalanceCap ∧ (Hamiltonian (virtual G r) ↔ Hamiltonian G) := by
  have truth := t.blocks.allowed sub g
  rw [Nat.card_eq_fintype_card,Fintype.card_fin,mul_assoc] at truth
  have le : (1 + 4 * k) * (d.accuracy * n) + 2 * k * (d.imbalanceCap : ℝ) ≤ d.editCap n := by
    have ratio : 256 * (d.K + 1) * d.accuracy = d.c := by
      unfold accuracy
      rw [mul_comm,div_mul_cancel₀ _ (by positivity)]
    have small := large.2
    have kp : (k : ℝ) ≤ d.K := Nat.cast_le.mpr t.count
    have bound := mul_le_mul_of_nonneg_right kp (mul_nonneg d.accuracy_pos.le (Nat.cast_nonneg n))
    unfold editCap
    linarith only [congrArg (· * (n : ℝ)) ratio,small,bound,
      mul_le_mul_of_nonneg_right kp (Nat.cast_nonneg d.imbalanceCap),
      mul_nonneg d.accuracy_pos.le (Nat.cast_nonneg n),mul_nonneg d.small.le (Nat.cast_nonneg n),
      mul_nonneg (Nat.cast_nonneg d.K : (0 : ℝ) ≤ d.K) (mul_nonneg d.accuracy_pos.le (Nat.cast_nonneg n))]
  have close' : changes (p.map g) q ≤ d.editCap n := by
    have nn := mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) (mul_nonneg d.accuracy_pos.le (Nat.cast_nonneg n))
    linarith [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) (Nat.cast_nonneg d.imbalanceCap)]
  have error : d.editCap n ≤ d.c * n := by
    unfold editCap; linarith [mul_nonneg d.small.le (Nat.cast_nonneg n)]
  have witness := accurate_feasible truth t.balanced close' error
  have ok : LegalAssignment (eligible G q (2 * (d.c * n))) (p.map g) :=
    ⟨witness.allowed.row,witness.allowed.col⟩
  obtain ⟨allowed,better,cost⟩ := sol _ ok
  have imb := optimal_imbalance better t.balanced
  have fit : changes q r ≤ d.editCap n := by
    obtain ⟨S,hS⟩ := peak_set (p.map g)
    have bound := hS.le.trans (imbalance_iff.mp t.balanced S)
    rw [Fintype.card_fin,changes_symm q (p.map g)] at cost
    linarith only [cost,le,close,mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg k),
      mul_le_mul_of_nonneg_left close (Nat.cast_nonneg k)]
  have choice : Selects G q d.imbalanceCap (2 * (d.c * n)) (d.editCap n) (some r) :=
    ⟨⟨allowed.1,allowed.2⟩,fit,imb⟩
  have card : Fintype.card (Fin k) ≤ d.K := by rw [Fintype.card_fin]; exact t.count
  have room : 2 * (budget d.K d.imbalanceCap + 2 * d.editCap n) +
      Fintype.card (Fin k × Fin k) < d.c * n := by
    have sz : (Fintype.card (Fin k × Fin k) : ℝ) ≤ (d.K : ℝ) ^ 2 := by
      rw [Fintype.card_prod,pow_two]; exact_mod_cast Nat.mul_le_mul card card
    exact (add_le_add le_rfl sz).trans_lt large.1.2.2
  have n3 := large.1.1
  let _ : Nontrivial (Fin n) := ⟨⟨⟨0,by omega⟩,⟨1,by omega⟩,fun e =>
    Nat.zero_ne_one (congrArg Fin.val e)⟩⟩
  have cap : budget d.K d.imbalanceCap < Fintype.card (Fin n) := by
    rw [Fintype.card_fin]; exact large.1.2.1
  exact ⟨imb,fun h => t.trueCompletion.mp (accurate_pass truth t.balanced close' error card cap
    room choice h),(virtual_contains _ _).tour⟩

end DenseHC.Factor.Design
