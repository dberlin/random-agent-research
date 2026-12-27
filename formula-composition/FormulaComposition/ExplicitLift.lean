module

public import FormulaComposition.Shrinkage
public import FormulaComposition.GoodKeys
public import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace FormulaComposition

open Finset Real

variable {n q t m p : ℕ} {F : Type} [Field F]

/-- Input slots for the key, parity blocks, and ignored padding. -/
abbrev Slots (q t m p : ℕ) := (Fin t × Fin q) ⊕ ((Fin q × Fin m) ⊕ Fin p)

namespace BinaryChart

variable (e : BinaryChart q F)

def pack (idx : Fin n ≃ Slots q t m p) (a : Fin t → F) (w : Fin p → Bool)
    (z : MatrixBits q m) (i : Fin n) : Bool :=
  Sum.elim (fun j => e.encode.symm (a j.1) j.2)
    (Sum.elim (fun j => z j.1 j.2) w) (idx i)

def unpackKey (idx : Fin n ≃ Slots q t m p) (x : Fin n → Bool) (j : Fin t) : F :=
  e.encode (fun i => x (idx.symm (.inl (j, i))))

def unpackData (idx : Fin n ≃ Slots q t m p) (x : Fin n → Bool) : MatrixBits q m :=
  fun j i => x (idx.symm (.inr (.inl (j, i))))

def unpackPad (idx : Fin n ≃ Slots q t m p) (x : Fin n → Bool) (i : Fin p) : Bool :=
  x (idx.symm (.inr (.inr i)))

/-- The Boolean function on exactly n bits; a fixed family of charts and
slot numberings fixes the function independently of all hardness parameters. -/
noncomputable def explicit (idx : Fin n ≃ Slots q t m p) (x : Fin n → Bool) : Bool :=
  e.code (e.unpackKey idx x) (parities (unpackData idx x))

def packEquiv (idx : Fin n ≃ Slots q t m p) :
    ((Fin t → F) × (Fin p → Bool) × MatrixBits q m) ≃ (Fin n → Bool) where
  toFun r := e.pack idx r.1 r.2.1 r.2.2
  invFun x := (e.unpackKey idx x, unpackPad idx x, unpackData idx x)
  left_inv := by
    rintro ⟨a, w, z⟩
    apply Prod.ext
    · funext i; simp [pack, unpackKey]
    · apply Prod.ext
      · funext i; simp [pack, unpackPad]
      · funext j i; simp [pack, unpackData]
  right_inv := by
    intro x; funext i
    obtain ⟨j, rfl⟩ := idx.symm.surjective i
    cases j with
    | inl j => simp [pack, unpackKey]
    | inr j => cases j <;> simp [pack, unpackPad, unpackData]

theorem explicit_pack (idx : Fin n ≃ Slots q t m p) (a : Fin t → F) (w : Fin p → Bool)
    (z : MatrixBits q m) : e.explicit idx (e.pack idx a w z) = e.code a (parities z) := by
  have he := (e.packEquiv idx).left_inv (a, w, z)
  change (e.unpackKey idx (e.pack idx a w z), _, unpackData idx (e.pack idx a w z)) = _ at he
  unfold explicit
  rw [show e.unpackKey idx (e.pack idx a w z) = a from congrArg Prod.fst he,
    show unpackData idx (e.pack idx a w z) = z from congrArg (fun r => r.2.2) he]

def fixInput (idx : Fin n ≃ Slots q t m p) (a : Fin t → F) (w : Fin p → Bool)
    (i : Fin n) : Formula (Fin q × Fin m) :=
  Sum.elim (fun j => .const (e.encode.symm (a j.1) j.2))
    (Sum.elim (fun j => .lit j true) (fun j => .const (w j))) (idx i)

theorem fixInput_leaves (idx : Fin n ≃ Slots q t m p) (a : Fin t → F) (w : Fin p → Bool)
    (i : Fin n) : (e.fixInput idx a w i).leaves ≤ 1 := by
  unfold fixInput
  cases idx i with
  | inl => exact Nat.zero_le _
  | inr j => cases j <;> simp [Formula.leaves]

theorem fixInput_eval (idx : Fin n ≃ Slots q t m p) (a : Fin t → F) (w : Fin p → Bool)
    (f : Formula (Fin n)) (z : MatrixBits q m) :
    (f.subst (e.fixInput idx a w)).eval (fun j => z j.1 j.2) = f.eval (e.pack idx a w z) := by
  rw [Formula.eval_subst]
  congr 1; funext i
  unfold fixInput pack
  cases idx i with
  | inl => rfl
  | inr j => cases j <;> rfl

variable [Fintype F]

theorem pack_average (idx : Fin n ≃ Slots q t m p) (f : (Fin n → Bool) → ℝ) :
    expUnif f = expUnif (fun a => expUnif (fun w => expUnif (fun z => f (e.pack idx a w z)))) := by
  let E := e.packEquiv idx
  have he : expUnif f = expUnif (fun r => f (E r)) := by
    unfold expUnif
    rw [Fintype.card_congr E]
    congr 1; exact (Fintype.sum_equiv E _ _ fun _ => rfl).symm
  rw [he]
  unfold expUnif
  simp_rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← sum_div]
  change (∑ a, ∑ w, ∑ z, f (e.pack idx a w z)) / _ =
    ((∑ a, ∑ w, ∑ z, f (e.pack idx a w z)) / _) / _ / _
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Transfer a common good-key set through the restriction distribution, with
all error terms visible. In particular the key is an input, not advice. -/
theorem explicit_lift [NeZero m] (idx : Fin n ≃ Slots q t m p) (hm : 16 ≤ m)
    {C B L M : ℝ} (hC : 0 ≤ C) (tal : TalAt C) (hB : 0 ≤ B) (hL : 0 < L)
    (bad : Finset (Fin t → F))
    (hc : ∀ a ∉ bad, ∀ A : Finset (Fin q), 10 * A.card ≤ q → ∀ c : Fin q → Bool,
      ∀ ψ : Formula (Fin q), (ψ.leaves : ℝ) ≤ L →
        |overlap (fun x => boolSign (ψ.eval x)) (fun x => e.phase a (pin A c x))| ≤ B)
    (f : RawFormula (Fin n)) (hf : (f.leaves : ℝ) ≤ M) :
    expUnif (fun x => boolInd (f.eval x == e.explicit idx x)) ≤ 1 / 2 +
      (B + exp (-(q : ℝ) / 25) + C * ((16 / (m : ℝ)) ^ 2 * M +
        (16 / (m : ℝ)) * sqrt M) / L + (bad.card : ℝ) / (2 ^ (q * t) : ℝ)) / 2 := by
  classical
  let P := (16 / (m : ℝ))
  let U := B + exp (-(q : ℝ) / 25) + C * (P ^ 2 * M + P * sqrt M) / L
  let G (x : Fin n → Bool) := boolSign (f.eval x) * boolSign (e.explicit idx x)
  have hP : 0 ≤ P := by unfold P; positivity
  have hM := (Nat.cast_nonneg f.leaves).trans hf
  have hU : 0 ≤ U := by unfold U; positivity
  have hfix (a : Fin t → F) (w : Fin p → Bool) :
      expUnif (fun z => G (e.pack idx a w z)) ≤ U + (if a ∈ bad then 1 else 0) := by
    by_cases h : a ∈ bad
    · rw [ite_eq_left h]
      apply expUnif_le_const
      intro z
      refine (le_abs_self _).trans ?_
      simp [G, abs_mul, hU]
    rw [ite_eq_right h, add_zero]
    let ψ := f.toNNF.subst (e.fixInput idx a w)
    have hl : (ψ.leaves : ℝ) ≤ M := by
      have hl := Formula.leaves_subst _ (e.fixInput_leaves idx a w) f.toNNF
      rw [RawFormula.leaves_toNNF] at hl
      exact (Nat.cast_le.mpr hl).trans hf
    obtain ⟨H, he, hs⟩ := tal q m hm ψ
    have ht := shrinkage_lift hm ψ (e.phase a) (e.abs_phase a) hL hB H he hs (hc a h)
    have heq (z : MatrixBits q m) : G (e.pack idx a w z) =
        boolSign (ψ.eval (fun j => z j.1 j.2)) * e.phase a (parities z) := by
      unfold G ψ phase
      rw [fixInput_eval, RawFormula.eval_toNNF, explicit_pack]
    simp_rw [heq]
    refine (le_abs_self _).trans (ht.trans ?_)
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hl (sq_nonneg P))
        (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hl) hP)) hC) hL.le)
  have hb : expUnif G ≤ U + (bad.card : ℝ) / (2 ^ (q * t) : ℝ) := by
    rw [e.pack_average idx]
    refine (expUnif_mono (fun a => expUnif_le_const (hfix a))).trans ?_
    rw [expUnif_add, expUnif_const]
    have he : (Fintype.card F : ℝ) = 2 ^ q := by rw [← Fintype.card_congr e.encode]; simp
    have hh : (Fintype.card (Fin t → F) : ℝ) = 2 ^ (q * t) := by
      rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, he, pow_mul]
    unfold expUnif
    rw [hh]
    simp
  have hid (x : Fin n → Bool) : boolInd (f.eval x == e.explicit idx x) = 1 / 2 + 1 / 2 * G x := by
    unfold G
    cases f.eval x <;> cases e.explicit idx x <;> norm_num [boolSign, boolInd]
  simp_rw [hid, expUnif_add, expUnif_const, expUnif_mul]
  change _ ≤ 1 / 2 + (U + (bad.card : ℝ) / (2 ^ (q * t) : ℝ)) / 2
  linarith

end BinaryChart

end FormulaComposition
