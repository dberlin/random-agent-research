module

public import Aligned
import Mathlib.Logic.Equiv.Fin.Rotate

@[expose] public section
namespace MonoidRestrictions.Physical

/-- Split off the radix-`R` digit of weight `D`. Rotating this coordinate
moves the address by exactly `D` whenever the digit does not wrap. -/
theorem digits {N D R : ℕ} (hd : 0 < D) (hr : 0 < R) (dvd : R*D ∣ N) :
    ∃ (digit : Fin N ≃ Fin R × Fin (N/R)) (l r : Equiv.Perm (Fin N)), ∀ p : Fin N,
      (digit p).1.val = (p.val / D) % R ∧
      (0 < (digit p).1.val → (l p).val + D = p.val) ∧
      ((digit p).1.val + 1 < R → (r p).val = p.val + D) := by
  let Q := N / D / R
  have size : N = Q * R * D := by
    obtain ⟨q, hq⟩ := dvd
    unfold Q
    rw [hq, Nat.mul_right_comm R D q, Nat.mul_div_cancel _ hd,
      Nat.mul_div_cancel_left _ hr, Nat.mul_comm R q]
  have rest : Q * D = N / R := by
    rw [size, Nat.mul_comm Q R, Nat.mul_assoc, Nat.mul_div_cancel_left _ hr]
  -- Unpack an address as (digit, high part, low part).
  let e : Fin N ≃ Fin R × (Fin Q × Fin D) :=
    (finCongr size).trans <| finProdFinEquiv.symm.trans <|
      (Equiv.prodCongr (finProdFinEquiv.symm.trans (Equiv.prodComm _ _))
        (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)
  let digit := e.trans (Equiv.prodCongr (Equiv.refl _) (finProdFinEquiv.trans (finCongr rest)))
  let shift := e.trans ((Equiv.prodCongr (finRotate R) (Equiv.refl _)).trans e.symm)
  have step (a b : Fin R) (x : Fin Q × Fin D) (h : a.val + 1 = b.val) :
      (e.symm (a, x)).val + D = (e.symm (b, x)).val := by
    change x.2.val + D * (a.val + R * x.1.val) + D = x.2.val + D * (b.val + R * x.1.val)
    rw [← h, Nat.add_right_comm a.val 1, Nat.mul_succ, Nat.add_assoc]
  refine ⟨digit, shift.symm, shift, ?_⟩
  intro p
  have hp : (e.symm ((e p).1, (e p).2)).val = p.val := congrArg Fin.val (e.symm_apply_apply p)
  refine ⟨rfl, ?_, ?_⟩
  · intro h
    refine (step ((finRotate R).symm (e p).1) _ _ ?_).trans hp
    let _ : NeZero R := ⟨hr.ne'⟩
    change 0 < (e p).1.val at h
    rw [coe_finRotate_symm_of_ne_zero (Fin.val_ne_zero_iff.mp h.ne'), Nat.sub_add_cancel h]
  · intro h
    refine (step _ (finRotate R (e p).1) _ ?_).symm.trans (congrArg (· + D) hp)
    change (e p).1.val + 1 < R at h
    rw [finRotate_apply, Fin.val_add_one_of_lt' h]

end MonoidRestrictions.Physical
