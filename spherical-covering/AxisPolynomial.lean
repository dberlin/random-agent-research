module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

@[expose] public section
namespace SphericalCovering.AxisPolynomial

/-! Low-degree coefficients come first. Nested dense lists keep integer
convolution executable by the kernel without quotient normalization. -/
namespace Dense
variable {α : Type}

def plus (add : α → α → α) : List α → List α → List α
  | [], q => q
  | p, [] => p
  | a::p, b::q => add a b :: plus add p q

def times (add mul : α → α → α) : List α → List α → List α
  | [], _ => []
  | _::_, [] => []
  | a::p, b::q => mul a b :: plus add (q.map (mul a)) (times add mul p (b::q))

noncomputable def eval (f : α → ℝ) (x : ℝ) : List α → ℝ
  | [] => 0
  | a::p => f a + x * eval f x p

variable {f : α → ℝ} {add mul : α → α → α} {neg : α → α} {x : ℝ} {ok : α → Bool}

lemma sum (h : ∀ a b, f (add a b) = f a + f b) (p q : List α) :
    eval f x (plus add p q) = eval f x p + eval f x q := by
  induction p generalizing q with
  | nil => simp [plus,eval]
  | cons a p ih =>
    cases q with
    | nil => simp [plus,eval]
    | cons b q => rw [plus,eval,eval,eval,h,ih]; ring

lemma opposite (h : ∀ a, f (neg a) = -f a) (p : List α) :
    eval f x (p.map neg) = -eval f x p := by
  induction p with
  | nil => simp [eval]
  | cons a p ih => rw [List.map_cons,eval,eval,h,ih]; ring

lemma scale (h : ∀ a b, f (mul a b) = f a * f b) (a : α) (q : List α) :
    eval f x (q.map (mul a)) = f a * eval f x q := by
  induction q with
  | nil => simp [eval]
  | cons b q ih => rw [List.map_cons,eval,eval,h,ih]; ring

lemma product (ha : ∀ a b, f (add a b) = f a + f b)
    (hm : ∀ a b, f (mul a b) = f a * f b) (p q : List α) :
    eval f x (times add mul p q) = eval f x p * eval f x q := by
  induction p with
  | nil => simp [times,eval]
  | cons a p ih =>
    cases q with
    | nil => simp [times,eval]
    | cons b q => rw [times,eval,sum ha,scale hm,ih,eval,eval,hm]; ring

lemma positive (h : ∀ a, ok a = true → 0 ≤ f a) (hx : 0 ≤ x) (p : List α) (hp : p.all ok = true) :
    0 ≤ eval f x p := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih =>
    obtain ⟨ha,ht⟩ := Bool.and_eq_true_iff.mp hp
    exact add_nonneg (h a ha) (mul_nonneg hx (ih ht))

end Dense

structure P where
  coeff : List (List ℤ)

namespace P

def X : P := ⟨[[],[1]]⟩
def Y : P := ⟨[[0,1]]⟩
def c (a : ℤ) : P := ⟨[[a]]⟩

def addRow := Dense.plus (α := ℤ) (· + ·)
def mulRow := Dense.times (α := ℤ) (· + ·) (· * ·)
def negRow (p : List ℤ) := p.map (-·)

instance : Add P := ⟨fun p q => ⟨Dense.plus addRow p.coeff q.coeff⟩⟩
instance : Neg P := ⟨fun p => ⟨p.coeff.map negRow⟩⟩
instance : Sub P := ⟨fun p q => p + -q⟩
instance : Mul P := ⟨fun p q => ⟨Dense.times addRow mulRow p.coeff q.coeff⟩⟩

def ok (p : P) : Bool := p.coeff.all (fun r => r.all (fun z => decide (0 ≤ z)))

noncomputable def row (y : ℝ) := Dense.eval (fun a : ℤ => (a:ℝ)) y
noncomputable def eval (p : P) (x y : ℝ) := Dense.eval (row y) x p.coeff

variable (p q : P) (x y : ℝ)

@[simp] lemma eval_X : X.eval x y = x := by simp [eval,row,X,Dense.eval]
@[simp] lemma eval_Y : Y.eval x y = y := by simp [eval,row,Y,Dense.eval]
@[simp] lemma eval_c (a : ℤ) : (c a).eval x y = a := by simp [eval,row,c,Dense.eval]

lemma row_add (u v : List ℤ) : row y (addRow u v) = row y u + row y v :=
  Dense.sum (f := fun z : ℤ => (z:ℝ)) Int.cast_add u v
lemma row_mul (u v : List ℤ) : row y (mulRow u v) = row y u * row y v :=
  Dense.product (f := fun z : ℤ => (z:ℝ)) Int.cast_add Int.cast_mul u v
lemma row_neg (u : List ℤ) : row y (negRow u) = -row y u :=
  Dense.opposite (f := fun z : ℤ => (z:ℝ)) Int.cast_neg u

@[simp] lemma eval_add : (p+q).eval x y = p.eval x y + q.eval x y :=
  Dense.sum (row_add y) _ _
@[simp] lemma eval_neg : (-p).eval x y = -p.eval x y :=
  Dense.opposite (row_neg y) _
@[simp] lemma eval_sub : (p-q).eval x y = p.eval x y - q.eval x y := by
  change (p + -q).eval x y = _
  rw [eval_add,eval_neg,sub_eq_add_neg]
@[simp] lemma eval_mul : (p*q).eval x y = p.eval x y * q.eval x y :=
  Dense.product (row_add y) (row_mul y) _ _

variable {x y}

theorem nonneg (h : p.ok = true) (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ p.eval x y := by
  apply Dense.positive (ok := fun r : List ℤ => r.all (fun z => decide (0 ≤ z))) _ hx _ h
  intro r hr
  exact Dense.positive (ok := fun z : ℤ => decide (0 ≤ z))
    (f := fun z : ℤ => (z:ℝ)) (fun z hz => by exact_mod_cast (of_decide_eq_true hz : 0 ≤ z)) hy r hr

end P
end SphericalCovering.AxisPolynomial
