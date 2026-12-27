module

public import Recursive
public import Taylor

@[expose] public section

/-! Rational products for recursive compression. Each touched factor loses all
pinned coordinates. Unread factors are left out of the recursive input. -/
namespace ThresholdCounting
open Finset
open scoped ComplexConjugate

variable {I : Type} {A : I → Type} {d : ℕ}

structure RationalFactor (A : I → Type) where
  scope : Finset I
  eval : Word A → ℚ × ℚ

def RationalFactor.Valid (t : RationalFactor A) (d : ℕ) : Prop :=
  t.scope.card ≤ d ∧ (∀ x, ‖phaseValue (t.eval x)‖ ≤ 1) ∧
    ∀ x y, (∀ i ∈ t.scope, x i = y i) → t.eval x = t.eval y

namespace ProductPanel

abbrev Test (A : I → Type) := List (RationalFactor A)

def Valid (l : Test A) (d : ℕ) := ∀ t ∈ l, t.Valid d

def mul (a b : ℚ × ℚ) : ℚ × ℚ := (a.1*b.1 - a.2*b.2, a.1*b.2 + a.2*b.1)

lemma phase_mul (a b : ℚ × ℚ) : phaseValue (mul a b) = phaseValue a * phaseValue b := by
  simp only [phaseValue,mul,Rat.cast_sub,Rat.cast_add,Rat.cast_mul]
  ring_nf
  rw [Complex.I_sq]; ring

def eval (x : Word A) : Test A → ℚ × ℚ
  | [] => (1, 0)
  | t :: l => mul (t.eval x) (eval x l)

noncomputable def value (l : Test A) (x : Word A) := phaseValue (eval x l)

@[simp] lemma value_nil (x : Word A) : value [] x = 1 := by simp [value,eval,phaseValue]

@[simp] lemma value_cons (t : RationalFactor A) (l : Test A) (x : Word A) :
    value (t :: l) x = phaseValue (t.eval x) * value l x := phase_mul _ _

lemma value_append (l r : Test A) (x : Word A) : value (l ++ r) x = value l x * value r x := by
  induction l <;> simp_all [mul_assoc]

lemma factors [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)]
    {l : Test A} (h : Valid l d) : Factors A d (value l) := by
  induction l with
  | nil => simpa only [show value ([] : Test A) = fun _ => 1 from funext value_nil] using
      (Factors.one (A := A) (d := d))
  | cons t l ih =>
    obtain ⟨hs,hb,hl⟩ := h t (by simp)
    rw [show value (t :: l) = fun x => phaseValue (t.eval x) * value l x from funext (value_cons t l)]
    exact (Factors.table t.scope _ hs hb (fun x y e => congrArg phaseValue (hl x y e))).mul
      (ih (fun s e => h s (List.mem_cons_of_mem _ e)))

def bar (t : RationalFactor A) : RationalFactor A :=
  ⟨t.scope, fun x => let z := t.eval x; (z.1, -z.2)⟩

lemma bar_eval (t : RationalFactor A) (x : Word A) :
    phaseValue ((bar t).eval x) = conj (phaseValue (t.eval x)) := by
  simp [phaseValue,bar]

lemma bar_valid {t : RationalFactor A} (h : t.Valid d) : (bar t).Valid d := by
  refine ⟨h.1, fun x => ?_, fun x y e => ?_⟩
  · rw [bar_eval]; simpa using h.2.1 x
  · simp only [bar,h.2.2 x y e]

lemma value_bar (l : Test A) (x : Word A) : value (l.map bar) x = conj (value l x) := by
  induction l <;> simp_all [bar_eval]

variable [DecidableEq I]

def active (S : Finset I) (x : Word A) : Test A → Test A
  | [] => []
  | t :: l =>
    if Disjoint t.scope S then active S x l
    else ⟨t.scope \ S, fun y => t.eval (pin S x y)⟩ :: active S x l

def unread (S : Finset I) : Test A → Test A
  | [] => []
  | t :: l => if Disjoint t.scope S then t :: unread S l else unread S l

lemma active_valid {l : Test A} (h : Valid l (d+1)) (S : Finset I) (x : Word A) :
    Valid (active S x l) d := by
  induction l with
  | nil => simp [Valid,active]
  | cons t l ih =>
    have tail := ih (fun s e => h s (List.mem_cons_of_mem _ e))
    rw [active]
    split
    · exact tail
    next hit =>
      intro u hu
      rcases List.mem_cons.mp hu with rfl|e
      · obtain ⟨i,hi,hs⟩ := not_disjoint_iff.mp hit
        obtain ⟨size,bound,loc⟩ := h t (by simp)
        refine ⟨?_,fun _ => bound _,fun y z e => loc _ _ ?_⟩
        · have a : t.scope \ S ⊆ t.scope.erase i := fun j hj => mem_erase.mpr
            ⟨by rintro rfl; exact (mem_sdiff.mp hj).2 hs,(mem_sdiff.mp hj).1⟩
          exact (card_le_card a).trans (by rw [card_erase_of_mem hi]; omega)
        · intro j hj
          by_cases hj' : j ∈ S
          · simp [pin,hj']
          · simp [pin,hj',e j (mem_sdiff.mpr ⟨hj,hj'⟩)]
      · exact tail u e

lemma split {l : Test A} (h : Valid l d) (S : Finset I) (x y : Word A) :
    value l (pin S x y) = value (active S x l) y * value (unread S l) y ∧
      ‖value (unread S l) y‖ ≤ 1 := by
  induction l with
  | nil => simp [active,unread]
  | cons t l ih =>
    obtain ⟨e,b⟩ := ih (fun s u => h s (List.mem_cons_of_mem _ u))
    obtain ⟨_,bound,loc⟩ := h t (by simp)
    rw [active,unread,value_cons,e]
    by_cases ht : Disjoint t.scope S
    · have a := loc (pin S x y) y (fun i hi => by simp [pin, disjoint_left.mp ht hi])
      rw [ite_eq_left ht,ite_eq_left ht,value_cons,a]
      exact ⟨mul_left_comm _ _ _, by rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) b).trans (bound _)⟩
    · rw [ite_eq_right ht,ite_eq_right ht,value_cons]
      exact ⟨(mul_assoc _ _ _).symm,b⟩

/-- The arguments are in Gram row/column order. Only the row is conjugated. -/
def child (l : Test A) (S : Finset I) (x y : Word A) : Test A :=
  active S y l ++ (active S x l).map bar

lemma child_valid {l : Test A} (h : Valid l (d+1)) (S : Finset I) (x y : Word A) :
    Valid (child l S x y) d := by
  intro t ht
  rcases List.mem_append.mp ht with a|a
  · exact active_valid h S y t a
  obtain ⟨s,e,rfl⟩ := List.mem_map.mp a
  exact bar_valid (active_valid h S x s e)

lemma child_value (l : Test A) (S : Finset I) (x y z : Word A) :
    value (child l S x y) z = value (active S y l) z * conj (value (active S x l) z) := by
  rw [child,value_append,value_bar]

lemma child_length (l : Test A) (S : Finset I) (x y : Word A) :
    (child l S x y).length ≤ 2 * l.length := by
  have bound (z : Word A) : (active S z l).length ≤ l.length := by
    induction l with
    | nil => simp [active]
    | cons t l ih => rw [active]; split <;> simp only [List.length_cons] <;> omega
  simp only [child,List.length_append,List.length_map,two_mul]
  exact Nat.add_le_add (bound y) (bound x)

/-- Only the real part of each recursive estimate enters the Gram matrix. -/
def realMean {m : ℕ} (l : Test A) (D : Fin m → Word A) : ℚ :=
  ((List.finRange m).map fun i => (eval (D i) l).1).sum / m

omit [DecidableEq I] in
lemma realMean_cast {m : ℕ} (l : Test A) (D : Fin m → Word A) :
    (realMean l D : ℝ) = (mix (uniform m) fun j => value l (D j)).re := by
  rw [realMean,← List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
  simp only [Rat.cast_div, Rat.cast_sum, Rat.cast_natCast, mix, Complex.re_sum,
    uniform, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul,sub_zero,← mul_sum]
  have e (z : ℚ × ℚ) : (phaseValue z).re = z.1 := by simp [phaseValue]
  simp only [value,e,div_eq_mul_inv,mul_comm]

end ProductPanel
end ThresholdCounting
