module

public import BasisRows

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.RowBasis.Rows
open LocalRead Signal ParityPrice RecoveryBound
open scoped Classical
variable {N : ℕ} {v : Valid N} (R : Rows v)

/-- The matrix is applied to the syndrome, not to the physical label. -/
def mix (x : ℕ) : Label N := (word (labels N)).symm fun i => decide ((R.row i).val x = -1)

lemma coordinate (x : ℕ) (i : Fin (labels N)) :
    (R.mix x).val.testBit i.val = decide ((R.row i).val x = -1) := by
  rw [← word_bit,mix,Equiv.apply_symm_apply]

lemma triangular {x i : ℕ} (hi : i < labels N) (h : Low i x) :
    (R.mix x).val.testBit i = x.testBit i := by
  rw [R.coordinate x ⟨i,hi⟩,R.leading _ x h]
  change decide ((if x.testBit i then (-1:ℝ) else 1) = -1) = x.testBit i
  cases x.testBit i <;> norm_num

lemma low_image {x i : ℕ} (h : Low i x) : Low i (R.mix x).val := by
  intro j hj
  by_cases e : j < labels N
  · exact (R.triangular e (fun k hk => h k (hj.trans hk))).trans (h j hj)
  exact Nat.testBit_lt_two_pow ((R.mix x).isLt.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))

lemma linear (x y : ℕ) : (R.mix (x ^^^ y)).val = (R.mix x).val ^^^ (R.mix y).val := by
  let z : Label N := ⟨_,Nat.xor_lt_two_pow (R.mix x).isLt (R.mix y).isLt⟩
  change _ = z.val
  apply congrArg Fin.val
  apply (word (labels N)).injective
  rw [word_add (R.mix x) (R.mix y) z rfl]
  funext i
  simp only [word_bit,R.coordinate,Mask.add]
  by_cases a : (R.row i).val x = -1
  · by_cases b : (R.row i).val y = -1
    · norm_num [a,b]
    norm_num [a,(R.row i).sign _ b]
  · norm_num [(R.row i).sign _ a]

lemma mix_zero : (R.mix 0).val = 0 := by simpa using R.linear 0 0

lemma reduce (x : ℕ) : R.mix (x % 2^labels N) = R.mix x := by
  apply (word _).injective
  funext i
  simp only [word_bit,R.coordinate,Mask.trunc]

private lemma kernel {x : ℕ} (bound : x < 2^labels N) (vanish : (R.mix x).val = 0) : x = 0 := by
  have aux (k : ℕ) (hk : k ≤ labels N) (high : ∀ j, k ≤ j → x.testBit j = false) : x = 0 := by
    induction k with
    | zero => exact Nat.eq_of_testBit_eq fun j => by rw [high _ (Nat.zero_le _),Nat.zero_testBit]
    | succ k ih =>
      apply ih (by omega)
      intro j hj
      rcases hj.eq_or_lt with rfl|lt
      · have e := R.triangular (i:=k) (x:=x) (by omega) (fun j h => high j h)
        rw [vanish,Nat.zero_testBit] at e
        exact e.symm
      exact high j lt
  exact aux (labels N) le_rfl fun j hj =>
    Nat.testBit_lt_two_pow (bound.trans_le (Nat.pow_le_pow_right (by decide) hj))

lemma injective : Function.Injective (fun x : Label N => R.mix x.val) := by
  intro x y e
  change R.mix x.val = R.mix y.val at e
  have h := R.kernel (Nat.xor_lt_two_pow x.isLt y.isLt) (by rw [R.linear,e,Nat.xor_self])
  apply Fin.ext
  simpa only [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero,Nat.zero_xor] using
    congrArg (fun t => t ^^^ y.val) h

def permutation : Equiv.Perm (Label N) :=
  Equiv.ofBijective (fun x : Label N => R.mix x.val)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨R.injective,rfl⟩)

/-- Invert the change of basis for a physical address. -/
def restore (x : ℕ) := (R.permutation.symm (Fin.ofNat (2^labels N) x)).val

lemma restore_mix (x : ℕ) (hx : x < 2^labels N) : R.restore (R.mix x).val = x := by
  let z : Label N := ⟨x,hx⟩
  unfold restore
  rw [Fin.ofNat_val_eq_self]
  exact congrArg Fin.val (R.permutation.symm_apply_apply z)

lemma mix_restore (x : ℕ) (hx : x < 2^labels N) : (R.mix (R.restore x)).val = x := by
  exact (congrArg Fin.val (R.permutation.apply_symm_apply (Fin.ofNat _ x))).trans (Nat.mod_eq_of_lt hx)

end PartialComposition.Secret.Linear.RowBasis.Rows
