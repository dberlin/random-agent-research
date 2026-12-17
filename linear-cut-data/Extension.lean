module
public import CutModel

@[expose] public section

namespace LinearCutData

variable {n : ℕ} (G : Network n) (T : ℕ)

/-- Integer cost before normalizing the parameter square. -/
def raw (l m : ℕ) (x : Cut n) : ℕ :=
  fixedCost G x + l * outside G.a x + m * outside G.b x

def Wins (x : Cut n) (l m : ℕ) : Prop := ∀ y, y ≠ x → raw G l m x < raw G l m y

def extra (i : Fin n) := 2*T^3 * G.a i

def back (i : Fin n) := extra G T i - 4*T * G.b i

def extend : Network (n+1) where
  a := Fin.cons T G.a
  b := Fin.cons (T^3) G.b
  sink := Fin.cons (3*T^4) (fun i => G.sink i + extra G T i)
  arc := Fin.cons (Fin.cons 0 (back G T)) (fun i => Fin.cons 0 (G.arc i))

def addBit (d : Bool) (x : Cut n) : Cut (n+1) := Fin.cons d x

theorem outside_cons (f : Fin n → ℕ) (u : ℕ) (x : Cut n) (d : Bool) :
    outside (Fin.cons u f) (addBit d x) = (if d then 0 else u) + outside f x := by
  unfold outside addBit
  rw [Fin.sum_univ_succ]
  simp

theorem fixed_extension (x : Cut n) (d : Bool) :
    fixedCost (extend G T) (addBit d x) =
      (if d then 3*T^4 + outside (back G T) x else 0) +
      (fixedCost G x + ∑ i, if x i then extra G T i else 0) := by
  unfold fixedCost
  rw [Fin.sum_univ_succ, ← Finset.sum_add_distrib]
  simp only [extend, Fin.cons_zero, Fin.cons_succ, outside_cons, ite_self, zero_add]
  have head : addBit d x 0 = d := by simp [addBit]
  rw [head]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have tail : addBit d x i.succ = x i := by simp [addBit]
  rw [tail]
  cases x i <;> simp [add_assoc, add_comm]

theorem flip_test (x : Cut n) (l m : ℕ) :
    raw (extend G T) l m (addBit false x) + (3*T^4 + outside (back G T) x) =
    raw (extend G T) l m (addBit true x) + (l*T + m*T^3) := by
  unfold raw
  rw [fixed_extension, fixed_extension]
  simp only [extend, outside_cons, Bool.false_eq_true, ↓reduceIte]
  ring

theorem translation_zero (x : Cut n) (l m : ℕ) :
    raw (extend G T) (l + 2*T^3) m (addBit false x) =
      raw G l m x + (∑ i, extra G T i) + ((l + 2*T^3)*T + m*T^3) := by
  have splitSum : (∑ i, if x i then extra G T i else 0) +
      2*T^3 * outside G.a x = ∑ i, extra G T i := by
    rw [outside, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases x i <;> simp [extra]
  unfold raw
  rw [fixed_extension, ← splitSum]
  simp only [extend, outside_cons, Bool.false_eq_true, ↓reduceIte]
  ring

theorem translation_one (h : ∀ i, 4*T * G.b i ≤ extra G T i) (x : Cut n) (l m : ℕ) :
    raw (extend G T) l (m + 4*T) (addBit true x) =
      raw G l m x + (∑ i, extra G T i) + 3*T^4 := by
  have splitSum : (∑ i, if x i then extra G T i else 0) +
      (outside (back G T) x + 4*T * outside G.b x) = ∑ i, extra G T i := by
    rw [outside, outside, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases x i <;> simp [back, Nat.sub_add_cancel (h i)]
  unfold raw
  rw [fixed_extension, ← splitSum]
  simp only [extend, outside_cons, ↓reduceIte]
  ring

/-- If the right head bit wins for each fixed tail and each such cost is
    translated by the same constant, the old strict optimum extends. -/
theorem lift_win {x : Cut n} {l m : ℕ} (win : Wins G x l m)
    (d : Bool) (u v c : ℕ)
    (translate : ∀ y, raw (extend G T) u v (addBit d y) = raw G l m y + c)
    (force : ∀ y, raw (extend G T) u v (addBit d y) < raw (extend G T) u v (addBit (!d) y)) :
    Wins (extend G T) (addBit d x) u v := by
  intro z hz
  let y : Cut n := fun i => z i.succ
  have ez : z = addBit (z 0) y := by
    funext i
    cases i using Fin.cases <;> simp [addBit, y]
  rw [ez] at hz ⊢
  by_cases h : z 0 = d
  · rw [h] at hz ⊢
    rw [translate, translate]
    exact Nat.add_lt_add_right (win y (fun e => hz (congrArg (addBit d) e))) c
  · have h' : z 0 = !d := by cases d <;> cases e : z 0 <;> simp_all
    rw [h']
    apply lt_of_le_of_lt _ (force y)
    rw [translate, translate]
    by_cases e : y = x
    · rw [e]
    · exact (Nat.add_lt_add_right (win y e) c).le

end LinearCutData
