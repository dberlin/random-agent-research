module

public import FormulaComposition.Subcube
public import FormulaComposition.XorMoment
public import FormulaComposition.Johnson
import Mathlib.Tactic.NormNum

@[expose] public section

namespace FormulaComposition

variable {α β : Type}

/-- Substitution by constants and signed projections; no sharing is counted. -/
def Formula.subst (v : α → Formula β) : Formula α → Formula β
  | .const b => .const b
  | .lit i p => if p then v i else (v i).neg
  | .and l r => .and (l.subst v) (r.subst v)
  | .or l r => .or (l.subst v) (r.subst v)

theorem Formula.eval_subst (v : α → Formula β) (x : β → Bool) (f : Formula α) :
    (f.subst v).eval x = f.eval (fun i => (v i).eval x) := by
  induction f with
  | const => rfl
  | lit i p => cases p <;> simp [subst, eval, eval_neg]
  | and l r hl hr | or l r hl hr => simp [subst, eval, hl, hr]

theorem Formula.leaves_subst (v : α → Formula β) (hv : ∀ i, (v i).leaves ≤ 1)
    (f : Formula α) : (f.subst v).leaves ≤ f.leaves := by
  induction f with
  | const => exact le_rfl
  | lit i p => cases p <;> simpa [subst, leaves, leaves_neg] using hv i
  | and l r hl hr | or l r hl hr => exact Nat.add_le_add hl hr

variable {q m : ℕ}

abbrev MatrixBits (q m : ℕ) := Fin q → Fin m → Bool

noncomputable def parity (x : Fin m → Bool) : Bool := decide ((∏ j, boolSign (x j)) = -1)

@[simp] theorem sign_parity (x : Fin m → Bool) : boolSign (parity x) = ∏ j, boolSign (x j) := by
  have h : |∏ j, boolSign (x j)| = 1 := by simp [Finset.abs_prod]
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp h with h | h <;> norm_num [parity, h] <;> rfl

noncomputable def parities (z : MatrixBits q m) (j : Fin q) := parity (z j)

def restrictBits (σ w z : MatrixBits q m) : MatrixBits q m :=
  fun j i => if σ j i then z j i else w j i

def killed (σ : MatrixBits q m) : Finset (Fin q) :=
  Finset.univ.filter fun j => ∀ i, σ j i = false

/-- Toggle exactly one live coordinate in each surviving block. -/
def flipLive (σ : MatrixBits q m) (i : Fin q → Fin m) (y : Fin q → Bool)
    (z : MatrixBits q m) : MatrixBits q m := fun j a =>
  if a = i j ∧ σ j a then xor (y j) (z j a) else z j a

theorem flipLive_involution (σ : MatrixBits q m) (i : Fin q → Fin m) (y : Fin q → Bool) :
    Function.Involutive (flipLive σ i y) := by
  intro z; funext j a
  unfold flipLive
  split
  · cases y j <;> cases z j a <;> rfl
  · rfl

theorem flipLive_parity (σ w z : MatrixBits q m) (i : Fin q → Fin m)
    (hi : ∀ j ∉ killed σ, σ j (i j) = true) (y : Fin q → Bool) :
    parities (restrictBits σ w (flipLive σ i y z)) =
      pin (killed σ) (parities (restrictBits σ w z))
        (fun j => xor (y j) (parities (restrictBits σ w z) j)) := by
  funext j
  by_cases hj : j ∈ killed σ
  · have hk := (Finset.mem_filter.mp hj).2
    rw [pin, ite_eq_left hj, parities, parities]
    congr 1
    funext a; simp [restrictBits, hk]
  · rw [pin, ite_eq_right hj]
    have inj : Function.Injective boolSign := by
      intro a b; cases a <;> cases b <;> norm_num [boolSign]
    apply inj
    rw [sign_xor, parities, parities, sign_parity, sign_parity]
    have he (a : Fin m) : boolSign (restrictBits σ w (flipLive σ i y z) j a) =
        (if a = i j then boolSign (y j) else 1) * boolSign (restrictBits σ w z j a) := by
      by_cases ha : a = i j
      · subst a; simp [restrictBits, flipLive, hi j hj, sign_xor]
      · simp [restrictBits, flipLive, ha]
    simp_rw [he, Finset.prod_mul_distrib]
    simp

private theorem shift_average (c : Fin q → Bool) (f : (Fin q → Bool) → ℝ) :
    expUnif (fun y : Fin q → Bool => f (fun j => xor (y j) (c j))) = expUnif f := by
  let T (y : Fin q → Bool) := fun j => xor (y j) (c j)
  have hi : Function.Involutive T := by
    intro y; funext j; unfold T; cases y j <;> cases c j <;> rfl
  let e : Equiv.Perm (Fin q → Bool) := ⟨T, T, hi, hi⟩
  unfold expUnif; congr 1
  exact Fintype.sum_equiv e _ _ fun _ => rfl

/-- For each fixed restriction, averaging over the remaining independent bits
is exactly a mixture of uniform subcube experiments. The formula in each
experiment is obtained by signed literal substitution. -/
theorem parity_lift [NeZero m] (σ w : MatrixBits q m) (f : Formula (Fin q × Fin m))
    (g : (Fin q → Bool) → ℝ) (B : ℝ)
    (hc : ∀ c : Fin q → Bool, ∀ H : Formula (Fin q), H.leaves ≤ f.leaves →
      |overlap (fun y => boolSign (H.eval y)) (fun y => g (pin (killed σ) c y))| ≤ B) :
    |expUnif (fun z : MatrixBits q m => boolSign (f.eval (fun p => z p.1 p.2)) *
      g (parities (restrictBits σ w z)))| ≤ B := by
  classical
  have hex (j : Fin q) : ∃ a, j ∉ killed σ → σ j a = true := by
    by_cases hj : j ∈ killed σ
    · exact ⟨0, fun h => False.elim (h hj)⟩
    · simp [killed] at hj
      obtain ⟨a, ha⟩ := hj
      exact ⟨a, fun _ => ha⟩
  choose i hi using hex
  let F (z : MatrixBits q m) := boolSign (f.eval (fun p => z p.1 p.2)) *
    g (parities (restrictBits σ w z))
  have hflip (y : Fin q → Bool) : expUnif (fun z => F (flipLive σ i y z)) = expUnif F := by
    let e : Equiv.Perm (MatrixBits q m) :=
      ⟨flipLive σ i y, flipLive σ i y, flipLive_involution σ i y, flipLive_involution σ i y⟩
    unfold expUnif; congr 1
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  have hslice (z : MatrixBits q m) : |expUnif (fun y => F (flipLive σ i y z))| ≤ B := by
    let c := parities (restrictBits σ w z)
    let v : Fin q × Fin m → Formula (Fin q) := fun p =>
      if p.2 = i p.1 ∧ σ p.1 p.2 then .lit p.1 (c p.1 == z p.1 p.2) else .const (z p.1 p.2)
    have hv (p) : (v p).leaves ≤ 1 := by unfold v; split <;> simp [Formula.leaves]
    have h := hc c (f.subst v) (f.leaves_subst v hv)
    let H (x : Fin q → Bool) := boolSign ((f.subst v).eval x) * g (pin (killed σ) c x)
    change |expUnif H| ≤ B at h
    rw [← shift_average c H] at h
    have he (y : Fin q → Bool) : F (flipLive σ i y z) = H (fun j => xor (y j) (c j)) := by
      unfold F H
      rw [flipLive_parity σ w z i hi, Formula.eval_subst]
      have hpoint : (fun p : Fin q × Fin m => flipLive σ i y z p.1 p.2) =
          (fun p => (v p).eval (fun j => xor (y j) (c j))) := by
        funext p
        unfold v flipLive
        split
        · simp only [Formula.eval]
          cases y p.1 <;> cases c p.1 <;> cases z p.1 p.2 <;> rfl
        · rfl
      rw [hpoint]
    simp_rw [he]; exact h
  change |expUnif F| ≤ B
  have he : expUnif F = expUnif (fun z => expUnif (fun y => F (flipLive σ i y z))) := by
    rw [expUnif_swap]; simp_rw [hflip, expUnif_const]
  rw [he]
  have hc' : |(Fintype.card (MatrixBits q m) : ℝ)| = Fintype.card (MatrixBits q m) :=
    abs_of_nonneg (Nat.cast_nonneg _)
  rw [expUnif, abs_div, hc']
  refine (div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)).trans ?_
  exact expUnif_le_const hslice

end FormulaComposition
