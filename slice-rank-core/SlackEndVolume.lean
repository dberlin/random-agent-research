module

public import SlackEndSlots
public import SlackHigh
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular.Slack
open Classical Finset Joint Widths

variable {q n m : ℕ}

/-- The unexpanded high tuple occupies at most the restored high volume. -/
theorem hi_card (hn : 3 ≤ n) (hnm : n = m + 2) :
    Fintype.card (∀ i : Fin m, Hi q n i) ≤ high q n := by
  have split : Ico 2 n = insert 2 (Ico 3 n) := by
    ext i; simp only [mem_Ico, mem_insert]; omega
  rw [Fintype.card_pi]
  calc
    _ ≤ ∏ i : Fin m, raw q n (i.val+2) := by
      apply prod_le_prod
      intro i _
      change Fintype.card (Fin (width q (n^n) (i.val+2))) ≤ _
      rw [Fintype.card_fin, raw]
      exact Nat.le_add_right _ _
    _ = ∏ i ∈ Ico 2 n, raw q n i := by
      apply prod_bij (fun i _ => i.val+2)
      · intro i _; rw [mem_Ico]; omega
      · intro i _ j _ eq; exact Fin.ext (by omega)
      · intro i hi; rw [mem_Ico] at hi
        exact ⟨⟨i-2,by omega⟩, mem_univ _, by simp; omega⟩
      · intros; rfl
    _ = high q n := by rw [split, prod_insert (by simp)]; rfl

private theorem remaining (hnm : n = m + 2) (hq : 0 < q) (a : Fin m) :
    Fintype.card (Free (fun i : Fin m => Hi q n i ⊕ Fin q) (univ.erase a)) ≤ tail q n := by
  have h := SlackInterior.high_tail hnm hq (fun i => range (raw q n (i.val+2)))
    (fun i => (card_range _).le) a
  unfold Free
  rw [Fintype.card_pi, prod_coe_sort _ (fun i => Fintype.card (Hi q n i ⊕ Fin q))]
  simpa only [Hi, Fintype.card_sum, Fintype.card_fin, card_range, raw] using h

/-- A tuple on several strips is charged at only one witness. Its selected
letter comes from a low slot; all the other letters retain their full width. -/
theorem margin_card (hnm : n = m + 2) (hq : 0 < q) :
    Fintype.card (Margin q n m) ≤ m * low q n * tail q n := by
  let X := fun i : Fin m => Hi q n i ⊕ Fin q
  have le (i : Fin m) : width q (n^n) 1 ≤ width q (n^n) (i.val+2) :=
    monotone_width hq (pow_pos (by omega) _) (by omega)
  let read (i : Fin m) : LowSlot q n → X i := Sum.elim Sum.inr (fun a => .inl (Fin.castLE (le i) a))
  have witness (z : Margin q n m) : ∃ i a, read i a = z.val i := by
    obtain ⟨i, ⟨j, hj⟩ | ⟨j, hj, small⟩⟩ := z.property
    · exact ⟨i, .inl j, hj.symm⟩
    · exact ⟨i, .inr ⟨j.val, small⟩, hj.symm⟩
  choose pick letter found using witness
  let Z (i : Fin m) := LowSlot q n × Free X (univ.erase i)
  let pack : Margin q n m → Σ i, Z i := fun z => ⟨pick z, letter z, fun j => z.val j⟩
  let unpack (y : Σ i, Z i) (i : Fin m) : X i :=
    if h : i = y.1 then read i y.2.1 else y.2.2 ⟨i, mem_erase.mpr ⟨h, mem_univ _⟩⟩
  have back (z : Margin q n m) : unpack (pack z) = z.val := by
    funext i
    simp only [unpack, pack]
    split
    · rename_i e; subst i; exact found z
    · rfl
  apply (Fintype.card_le_of_injective pack (fun x y eq => Subtype.ext
    ((back x).symm.trans ((congrArg unpack eq).trans (back y))))).trans
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : Fin m, low q n * tail q n := by
      apply sum_le_sum
      intro i _
      unfold Z
      rw [Fintype.card_prod, lowSlot_card]
      exact Nat.mul_le_mul_left _ (remaining hnm hq i)
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]

/-- Two expanded low sides cost a factor four. An initial strip has width
at most `scale n` times the basic width `q`. -/
def slotFactor (n : ℕ) := 4 * scale n

theorem readings_le (hn : 3 ≤ n) (hnm : n = m + 2) (hq : 0 < q) (e : ℕ) :
    Fintype.card (RawSlot q n × RawSlot q n × Margin q n m) + neither q n +
      Fintype.card (RawSlot q n) * (columns q e * Fintype.card (∀ i : Fin m, Hi q n i) + remote q n) +
      Fintype.card (RawSlot q n)^2 * (ell q e * q * tail q n) ≤
      slotFactor n * (boundary q n e + neither q n + 2 * one q n e) := by
  have rawLe : Fintype.card (RawSlot q n) ≤ 2 * low q n := by
    rw [rawSlot_card]; have := low_twice hn q; omega
  have lo : 1 ≤ scale n := by unfold scale; omega
  have stretch : 1 ≤ slotFactor n := by unfold slotFactor; omega
  have margin := (margin_card hnm hq).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (show m ≤ n by omega)))
  have edge : Fintype.card (RawSlot q n × RawSlot q n × Margin q n m) +
      Fintype.card (RawSlot q n)^2 * (ell q e * q * tail q n) ≤ slotFactor n * boundary q n e := by
    rw [Fintype.card_prod, Fintype.card_prod]
    have expand : ell q e * q * tail q n ≤ n * scale n * (ell q e * q * tail q n) :=
      Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) lo)
    apply (Nat.add_le_add (Nat.mul_le_mul rawLe (Nat.mul_le_mul rawLe margin))
      (Nat.mul_le_mul (Nat.pow_le_pow_left rawLe 2) expand)).trans_eq
    unfold slotFactor boundary low
    ring
  have single : Fintype.card (RawSlot q n) *
      (columns q e * Fintype.card (∀ i : Fin m, Hi q n i) + remote q n) ≤ 2 * one q n e := by
    apply (Nat.mul_le_mul rawLe (Nat.add_le_add_right
      (Nat.mul_le_mul_left (columns q e) (hi_card hn hnm)) _)).trans_eq
    rw [one, mul_assoc]
  rw [mul_add (slotFactor n), mul_add (slotFactor n)]
  have a := Nat.le_mul_of_pos_left (neither q n) stretch
  have b := single.trans (Nat.le_mul_of_pos_left _ stretch)
  omega

#check hi_card
#print axioms hi_card
#check margin_card
#print axioms margin_card
#check slotFactor
#check readings_le
#print axioms readings_le
end SliceCore.Block.Rectangular.Slack
