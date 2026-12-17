import Switching

namespace Half
open Finset

/-- Each row consists of its coefficients and an independent bias bit. -/
abbrev HashSeed (q j : ℕ) := Fin j → (Fin q → Bool) × Bool

def parityDot {q : ℕ} (a x : Fin q → Bool) : Bool :=
  decide ((∑ i, (a i && x i).toNat) % 2 = 1)

/-- Keep the simultaneous solutions of the binary affine equations. -/
def keep (q j : ℕ) (r : HashSeed q j) (x : Fin q → Bool) : Bool :=
  decide (∀ i, parityDot (r i).1 x = (r i).2)

private theorem parity_update {q : ℕ} (a x : Fin q → Bool) (i : Fin q) :
    parityDot (Function.update a i true) x =
      if x i then !(parityDot (Function.update a i false) x)
      else parityDot (Function.update a i false) x := by
  have split (b : Bool) :
      (∑ k, (Function.update a i b k && x k).toNat) =
        (b && x i).toNat + ∑ k ∈ univ.erase i, (a k && x k).toNat := by
    rw [← add_sum_erase _ _ (mem_univ i), Function.update_self]
    exact congrArg (_ + ·) (sum_congr rfl fun k hk => by
      rw [Function.update_of_ne (mem_erase.mp hk).1])
  unfold parityDot
  simp only [split]
  cases x i
  · simp
  · apply Bool.eq_iff_iff.mpr
    simp
    omega

noncomputable section

private def fairBit : Law Bool where
  wt _ := 1/2
  nn _ := by norm_num
  total := by rw [Fintype.sum_bool]; norm_num

private def rowLaw (q : ℕ) : Law ((Fin q → Bool) × Bool) where
  wt r := (copies (Fin q) fairBit).wt r.1 * fairBit.wt r.2
  nn _ := mul_nonneg ((copies _ fairBit).nn _) (fairBit.nn _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, fairBit.total, mul_one, Law.total]

def hashLaw (q j : ℕ) : Law (HashSeed q j) := copies (Fin j) (rowLaw q)

private theorem row_av {q : ℕ} (f : (Fin q → Bool) × Bool → ℝ) :
    (rowLaw q).av f = (copies (Fin q) fairBit).av (fun a => fairBit.av (fun b => f (a,b))) := by
  simp only [Law.av, rowLaw, Fintype.sum_prod_type, mul_sum, mul_assoc]

private theorem bit_av (f : Bool → ℝ) : fairBit.av f = 1/2 * f true + 1/2 * f false :=
  Fintype.sum_bool _

private theorem one_row {q : ℕ} (x : Fin q → Bool) :
    (rowLaw q).av (fun r => if parityDot r.1 x = r.2 then 1 else 0) = 1/2 := by
  rw [row_av]
  have hit (v : Bool) : fairBit.av (fun b => if v = b then 1 else 0) = 1/2 := by
    rw [bit_av]; cases v <;> norm_num
  simp only [hit, Law.const]

/-- Resampling a differing coordinate toggles exactly one of the two parities. -/
private theorem pair_row {q : ℕ} (x y : Fin q → Bool) (h : x ≠ y) :
    (rowLaw q).av (fun r => if parityDot r.1 x = r.2 ∧ parityDot r.1 y = r.2 then 1 else 0) =
      (1/2)^2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  rw [row_av, ← resample fairBit i]
  have both (a : Fin q → Bool) : fairBit.av (fun c => fairBit.av (fun b =>
      if parityDot (Function.update a i c) x = b ∧ parityDot (Function.update a i c) y = b
      then 1 else 0)) = (1/2)^2 := by
    simp only [bit_av, parity_update]
    cases hx : x i <;> cases hy : y i <;> simp [hx, hy] at hi
    all_goals
      cases parityDot (Function.update a i false) x <;>
        cases parityDot (Function.update a i false) y <;> norm_num
  simp only [both, Law.const]

private theorem all_rows (q j : ℕ) (p : (Fin q → Bool) × Bool → Prop) [DecidablePred p] :
    (hashLaw q j).av (fun r => if ∀ i, p (r i) then 1 else 0) =
      ((rowLaw q).av (fun r => if p r then 1 else 0)) ^ j := by
  have e := Fintype.prod_sum (κ := fun _ : Fin j => (Fin q → Bool) × Bool)
    (fun _ r => (rowLaw q).wt r * (if p r then 1 else 0))
  simpa only [Law.av, hashLaw, copies, prod_const, card_univ, Fintype.card_fin,
    prod_mul_distrib, prod_boole, mem_univ, forall_const] using e.symm

theorem keep_av (q j : ℕ) (x : Fin q → Bool) :
    (hashLaw q j).av (fun r => if keep q j r x then 1 else 0) = (1/2 : ℝ)^j := by
  simpa only [keep, decide_eq_true_eq, one_row] using
    all_rows q j (fun r => parityDot r.1 x = r.2)

theorem keep_pair_av (q j : ℕ) (x y : Fin q → Bool) (h : x ≠ y) :
    (hashLaw q j).av (fun r => if keep q j r x && keep q j r y then 1 else 0) =
      ((1/2 : ℝ)^j)^2 := by
  rw [pow_right_comm]
  simpa only [keep, Bool.and_eq_true, decide_eq_true_eq, forall_and, pair_row x y h] using
    all_rows q j (fun r => parityDot r.1 x = r.2 ∧ parityDot r.1 y = r.2)

end
end Half
