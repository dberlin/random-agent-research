module
public import WeightedRadical

@[expose] public section
namespace PartialComposition.Weighted
open Finset
open scoped Classical
noncomputable section

/-- Parity in the sign convention `true ↦ 1`. -/
def parityBit (r : ℕ) (x : Cube (Fin r)) : Bool := decide ((∏ j, bit j x) = 1)

theorem sgn_parityBit (r : ℕ) (x : Cube (Fin r)) :
    sgn (parityBit r x) = ∏ j, bit j x := by
  have h : |∏ j, bit j x| = 1 := by simp [abs_prod, bit, abs_sgn]
  rcases eq_or_eq_neg_of_abs_eq (by simpa using h : |∏ j, bit j x| = |(1 : ℝ)|) with e | e <;>
    norm_num [parityBit, sgn, e]

def parity (r : ℕ) : Promise (Cube (Fin r)) := fun x => some (parityBit r x)

section Orthogonality
variable {I : Type} [Fintype I] [DecidableEq I]

private def character (S : Finset I) (x : Cube I) := ∏ i ∈ S, bit i x

private theorem cancel_character {S : Finset I} (h : S.Nonempty) :
    ∑ x : Cube I, character S x = 0 := by
  obtain ⟨i, hi⟩ := h
  let flip : Cube I → Cube I := fun x j => if j = i then !(x j) else x j
  have inv : Function.Involutive flip := by
    intro x; funext j; by_cases e : j = i <;> simp [flip, e]
  have odd (x : Cube I) : character S (flip x) = -character S x := by
    have rest : character (S.erase i) (flip x) = character (S.erase i) x := by
      exact prod_congr rfl fun j hj => by simp [bit, flip, (mem_erase.mp hj).1]
    have split (y : Cube I) : character S y = bit i y * character (S.erase i) y :=
      (mul_prod_erase _ _ hi).symm
    rw [split, split x, rest]
    cases e : x i <;> simp [bit, flip, e, sgn]
  have eq := Equiv.sum_comp inv.toPerm (character S)
  change (∑ x, character S (flip x)) = _ at eq
  simp only [odd, sum_neg_distrib] at eq
  linarith

/-- Vanishing above a cutoff is stable under multiplication by a polynomial,
with the cutoff increasing by at most its degree. -/
private def Vanishes (k : ℕ) (q : Cube I → ℝ) :=
  ∀ S : Finset I, k < S.card → ∑ x, q x * character S x = 0

private theorem vanishes_mul {d k : ℕ} {p q : Cube I → ℝ}
    (hp : Deg bit d p) (hq : Vanishes k q) :
    Vanishes (d+k) (fun x => p x * q x) := by
  induction hp generalizing k q with
  | const a =>
    intro S hS
    simp only [zero_add] at hS
    rw [show (∑ x, a * q x * character S x) = a * ∑ x, q x * character S x by
      simp only [mul_assoc, mul_sum], hq S hS, mul_zero]
  | add _ _ ih jh =>
    intro S hS
    simp only [add_mul, sum_add_distrib, ih hq S hS, jh hq S hS, add_zero]
  | mul _ _ ih jh =>
    simp only [Nat.add_assoc, mul_assoc]
    exact ih (jh hq)
  | mono _ le ih => intro S hS; exact ih hq S (by omega)
  | var i =>
    intro S hS
    by_cases hi : i ∈ S
    · have e (x : Cube I) : bit i x * q x * character S x =
          q x * character (S.erase i) x := by
        have split : character S x = bit i x * character (S.erase i) x :=
          (mul_prod_erase _ _ hi).symm
        have sqr : bit i x ^ 2 = 1 := sgn_sq _
        rw [split]
        linear_combination q x * character (S.erase i) x * sqr
      simp only [e]
      exact hq _ (by rw [card_erase_of_mem hi]; omega)
    · have e (x : Cube I) : bit i x * q x * character S x =
          q x * character (insert i S) x := by
        unfold character; rw [prod_insert hi]; ring
      simp only [e]
      exact hq _ (by rw [card_insert_of_notMem hi]; omega)

private theorem vanishes_of_deg {d : ℕ} {p : Cube I → ℝ} (hp : Deg bit d p) :
    Vanishes d p := by
  have h : Vanishes (I := I) 0 (fun _ => 1) := by
    intro S hS
    simpa only [one_mul] using cancel_character (card_pos.mp hS)
  simpa only [Nat.add_zero, mul_one] using vanishes_mul hp h

end Orthogonality

theorem bdeg_parity (r : ℕ) : bdeg (parity r) = r := by
  apply le_antisymm
  · refine minimum (p := fun x => sgn (parityBit r x)) ⟨?_, fun x => (abs_sgn _).le, ?_⟩
    · simp only [sgn_parityBit]
      simpa only [card_univ, Fintype.card_fin] using!
        Deg.prod (x := bit) univ (bit (I := Fin r)) (fun j _ => Deg.var j)
    · intro x b e
      norm_num [← Option.some.inj e, ← sq, sgn_sq]
  · by_contra! lt
    obtain ⟨p, hp, _, good⟩ := optimal (ordinary _) (parity r)
    have zero := vanishes_of_deg (p := p) hp univ (by rw [card_univ, Fintype.card_fin]; exact lt)
    have pos : 0 < ∑ x, p x * character univ x := by
      refine sum_pos (fun x _ => ?_) univ_nonempty
      have h := good x (parityBit r x) rfl
      rw [sgn_parityBit, mul_comm] at h
      exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/3) h
    exact pos.ne' zero

variable {n : ℕ} (w : Fin n → ℕ)

private abbrev Input := Cube (Σ i, Fin (w i))
private def unpack (x : Input w) : Blocks (fun i => Fin (w i)) := fun i j => x ⟨i,j⟩

private def outputs (x : Blocks (fun i => Fin (w i))) : Cube (Fin n) :=
  fun i => parityBit (w i) (x i)

private theorem composition_parity (f : Promise (Cube (Fin n))) (x : Blocks (fun i => Fin (w i))) :
    composition f (fun i => parity (w i)) x = f (outputs w x) := by
  have h : ∃ z, complete (fun i => parity (w i)) x z := ⟨outputs w x, fun _ => rfl⟩
  rw [composition, dite_eq_left h]
  exact congrArg f (funext fun i => (Option.some.inj (h.choose_spec i)).symm)

/-- The fibre indicator multiplied by `2^n`. -/
private def kernel (z : Cube (Fin n)) (x : Input w) :=
  ∏ i, (1 + bit i z * bit i (outputs w (unpack w x)))

private theorem kernel_nonneg (z : Cube (Fin n)) (x : Input w) : 0 ≤ kernel w z x := by
  apply prod_nonneg
  intro i _
  unfold bit
  cases z i <;> cases outputs w (unpack w x) i <;> norm_num [sgn]

private theorem kernel_support {z : Cube (Fin n)} {x : Input w} (h : kernel w z x ≠ 0) :
    outputs w (unpack w x) = z := by
  funext i
  by_contra e
  apply h
  apply prod_eq_zero (mem_univ i)
  unfold bit
  cases a : outputs w (unpack w x) i <;> cases b : z i <;> simp [a, b] at e <;> norm_num [sgn]

private def fullBlocks (S : Finset (Fin n)) : Finset (Σ i, Fin (w i)) :=
  S.sigma fun _ => univ

private theorem card_fullBlocks (S : Finset (Fin n)) :
    (fullBlocks w S).card = ∑ i ∈ S, w i := by simp [fullBlocks, card_sigma]

/-- Expanding the fibre indicator tests only characters on unions of whole blocks. -/
private theorem kernel_sum (p : Input w → ℝ) (z : Cube (Fin n)) :
    ∑ x, kernel w z x * p x =
      ∑ S ∈ (univ : Finset (Fin n)).powerset,
        (∑ x, p x * character (fullBlocks w S) x) * character S z := by
  have expand (x : Input w) : kernel w z x =
      ∑ S ∈ (univ : Finset (Fin n)).powerset, character (fullBlocks w S) x * character S z := by
    unfold kernel
    rw [prod_one_add]
    apply sum_congr rfl
    intro S _
    rw [prod_mul_distrib, mul_comm]
    unfold character fullBlocks
    rw [prod_sigma]
    exact congrArg (· * ∏ i ∈ S, bit i z) (prod_congr rfl fun i _ => sgn_parityBit _ _)
  simp only [expand, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun S _ => sum_congr rfl fun x _ => by ring

private theorem kernel_mass (hw : ∀ i, 0 < w i) (z : Cube (Fin n)) :
    ∑ x, kernel w z x = (Fintype.card (Input w) : ℝ) := by
  have e := kernel_sum w (fun _ => 1) z
  simp only [mul_one, one_mul] at e
  rw [e, sum_eq_single ∅]
  · simp [character, fullBlocks, prod_sigma]
  · intro S _ hS
    have h : (fullBlocks w S).Nonempty := by
      rw [← card_pos, card_fullBlocks]
      exact sum_pos (fun i _ => hw i) (nonempty_iff_ne_empty.mpr hS)
    rw [cancel_character h, zero_mul]
  · simp

private theorem kernel_budget {D : ℕ} {p : Input w → ℝ} (hp : Deg bit D p) :
    Budget w bit D (fun z => ∑ x, kernel w z x * p x) := by
  have single (S : Finset (Fin n)) : Budget w bit (∑ i ∈ S, w i) (character S) := by
    unfold character
    induction S using Finset.induction_on with
    | empty => simp only [prod_empty]; exact Budget.constant _
    | insert i S hi ih =>
      simp only [prod_insert hi, sum_insert hi]
      exact (Budget.var i).mul ih
  simp only [kernel_sum]
  apply Budget.sum
  intro S _
  by_cases h : (∑ i ∈ S, w i) ≤ D
  · exact ((single S).mono h).smul _
  · have zero := vanishes_of_deg hp (fullBlocks w S) (by rw [card_fullBlocks]; omega)
    simp only [zero, zero_mul]
    exact Budget.constant _

private theorem substitute_parity {D : ℕ} {p : Cube (Fin n) → ℝ} (hp : Budget w bit D p) :
    Deg (blocks (fun i => Fin (w i))).coord D (fun x => p (outputs w x)) := by
  induction hp with
  | const => exact Deg.constant _
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => exact ih.mul jh
  | mono _ h ih => exact ih.mono h
  | var i =>
    simp only [bit, outputs, sgn_parityBit]
    simpa only [card_univ, Fintype.card_fin] using!
      Deg.prod (x := (blocks (fun i => Fin (w i))).coord) univ
        (fun j => (blocks (fun i => Fin (w i))).coord ⟨i,j⟩) (fun _ _ => Deg.var _)

/-- Ordinary bounded degree after parity substitution is exactly weighted bounded
degree, including for partial outer promises. -/
theorem parity_degree_iff (hw : ∀ i, 0 < w i) (f : Promise (Cube (Fin n))) (D : ℕ) :
    degree (blocks (fun i => Fin (w i))) (composition f (fun i => parity (w i))) ≤ D ↔
      ∃ p, Budget w bit D p ∧ (∀ z, |p z| ≤ 1) ∧
        ∀ z b, f z = some b → 1/3 ≤ sgn b * p z := by
  constructor
  · intro hd
    obtain ⟨q, hq, bound, good⟩ := optimal (blocks (fun i => Fin (w i)))
      (composition f (fun i => parity (w i)))
    let p := fun x => q (unpack w x)
    have hp : Deg bit D p := by
      simpa only [Nat.mul_one] using (hq.mono hd).subst (a := 1) (y := bit) (unpack w)
        (fun i => Deg.var i)
    let c := (Fintype.card (Input w) : ℝ)⁻¹
    have hc : 0 < c := by unfold c; positivity
    have mass (z : Cube (Fin n)) : c * ∑ x, kernel w z x = 1 := by
      rw [kernel_mass w hw]; exact inv_mul_cancel₀ (by positivity)
    refine ⟨_, (kernel_budget w hp).smul c, ?_, ?_⟩
    · intro z
      rw [abs_mul, abs_of_pos hc]
      refine le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hc.le) ?_
      refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) hc.le) (mass z).le
      rw [abs_mul, abs_of_nonneg (kernel_nonneg w z x)]
      exact mul_le_of_le_one_right (kernel_nonneg w z x) (bound _)
    · intro z b hb
      calc
        (1 : ℝ)/3 = c * ∑ x, kernel w z x * (1/3) := by rw [← sum_mul, ← mul_assoc, mass, one_mul]
        _ ≤ c * ∑ x, kernel w z x * (sgn b * p x) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) hc.le
          by_cases h : kernel w z x = 0
          · simp [h]
          apply mul_le_mul_of_nonneg_left _ (kernel_nonneg w z x)
          exact good (unpack w x) b (by rw [composition_parity, kernel_support w h, hb])
        _ = _ := by
          rw [mul_left_comm (sgn b), mul_sum (f := fun x => kernel w z x * p x)]
          exact congrArg (c * ·) (sum_congr rfl fun x _ => mul_left_comm _ _ _)
  · rintro ⟨p, hp, bound, good⟩
    refine minimum (p := fun x => p (outputs w x)) ⟨substitute_parity w hp, fun x => bound _, ?_⟩
    intro x b hb
    rw [composition_parity] at hb
    exact good _ _ hb

#check sgn_parityBit
#print axioms sgn_parityBit
#check parity_degree_iff
#check bdeg_parity
#print axioms parity_degree_iff
#print axioms bdeg_parity
end
end PartialComposition.Weighted
