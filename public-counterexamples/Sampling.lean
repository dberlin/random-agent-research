module
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Rational expectation, independent public retries, and a finite filter bound.
No computability assumptions enter the arithmetic. -/
namespace Public

structure Law (α : Type) where
  avg : (α → ℚ) → ℚ
  const : ∀ c, avg (fun _ => c) = c
  add : ∀ f g, avg (fun x => f x + g x) = avg f + avg g
  scale : ∀ c f, avg (fun x => c * f x) = c * avg f
  mono : ∀ {f g}, (∀ x, f x ≤ g x) → avg f ≤ avg g

namespace Law
variable {α β : Type}

def pure (a : α) : Law α where
  avg f := f a
  const _ := rfl
  add _ _ := rfl
  scale _ _ := rfl
  mono h := h a

def bind (D : Law α) (K : α → Law β) : Law β where
  avg f := D.avg fun x => (K x).avg f
  const c := by simp only [Law.const]
  add f g := by simp only [Law.add]
  scale c f := by simp only [Law.scale]
  mono h := D.mono fun x => (K x).mono h

theorem nonneg (D : Law α) {f : α → ℚ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ D.avg f :=
  (D.const 0).symm.le.trans (D.mono hf)

theorem upper (D : Law α) {f : α → ℚ} {c : ℚ} (hf : ∀ x, f x ≤ c) : D.avg f ≤ c :=
  (D.mono hf).trans (D.const c).le

def mass [DecidableEq α] (D : Law α) (x : α) := D.avg (fun y => if y = x then 1 else 0)

theorem charge [DecidableEq α] (D : Law α) (x : α) {f : α → ℚ} (hf : ∀ y, 0 ≤ f y) :
    f x * D.mass x ≤ D.avg f := by
  unfold mass
  rw [← D.scale]
  apply D.mono
  intro y
  by_cases h : y = x
  · simp [h]
  · simpa [h] using hf y
end Law

structure Score where
  s : ℚ
  h : ℚ
  s0 : 0 ≤ s
  s1 : s ≤ 1
  h0 : 0 ≤ h
  h1 : h ≤ 1

def exposed (d : ℚ) (z : Score) := if z.s ≤ d then z.h else 0

theorem exposed_nn (d : ℚ) (z : Score) : 0 ≤ exposed d z := by
  unfold exposed; split <;> first | exact z.h0 | exact le_rfl

def risk (d : ℚ) (D : Law Score) := D.avg (exposed d)

theorem risk_nn (d : ℚ) (D : Law Score) : 0 ≤ risk d D := D.nonneg (exposed_nn d)

/-- Independent retries. Telescoping the decreasing geometric series gives a
uniform bound even for instances on which the competitor almost never succeeds. -/
theorem retry_tail {x : ℚ} (x0 : 0 ≤ x) (x1 : x ≤ 1) (r : ℕ) :
    ((r : ℚ) + 1) * (x * (1 - x)^r) ≤ 1 - (1 - x)^(r+1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have decrease : (1 - x)^(r+1) ≤ (1 - x)^r := by
      rw [pow_succ]; nlinarith [pow_nonneg (sub_nonneg.mpr x1) r]
    have h := mul_le_mul_of_nonneg_left decrease
      (show 0 ≤ ((r : ℚ) + 1) * x by positivity)
    rw [Nat.cast_succ, pow_succ (1-x) (r+1)]
    linarith only [h, ih]

theorem rare_miss {x η : ℚ} (x0 : 0 ≤ x) (x1 : x ≤ 1) (r : ℕ)
    (many : 1 ≤ ((r : ℚ) + 1) * η) : x * (1 - x)^r ≤ η := by
  apply le_of_mul_le_mul_left _ (show (0 : ℚ) < r + 1 by positivity)
  exact (retry_tail x0 x1 r).trans (by linarith [pow_nonneg (sub_nonneg.mpr x1) (r+1)])

/-- `a` is the probability that one proposal passes the F test and a *single*
independent run of H succeeds. Its witness is discarded, not given to B. -/
structure Screen (d η : ℚ) where
  a : Score → ℚ
  pos : ∀ z, 0 ≤ a z
  sub : ∀ z, a z ≤ z.h
  keep : ∀ z, z.s ≤ d → z.h ≤ a z + η
  drop : ∀ z, 2*d < z.s → a z ≤ η

namespace Screen
variable {d η : ℚ} (S : Screen d η)

def win (r : ℕ) (z : Score) := S.a z * ((1 - (1 - z.h)^r) * (1 - z.s))

def retry (a w : ℚ) : ℕ → ℚ
  | 0 => 0
  | m+1 => w + (1-a) * retry a w m

def boosted (D : Law Score) (r : ℕ) := retry (D.avg S.a) (D.avg (S.win r)) r

theorem keep_mass (D : Law Score) (e0 : 0 ≤ η) : risk d D ≤ D.avg S.a + η := by
  calc
    _ ≤ D.avg (fun z => S.a z + η) := by
      apply D.mono
      intro z; unfold exposed; split
      · exact S.keep z ‹_›
      · exact add_nonneg (S.pos z) e0
    _ = _ := by rw [D.add, D.const]

theorem cost (d0 : 0 ≤ d) (e0 : 0 ≤ η) {r : ℕ} (many : 1 ≤ ((r : ℚ)+1)*η)
    (z : Score) : (1-2*d) * S.a z ≤ S.win r z + 2*η := by
  have sa : S.a z * z.s ≤ 2*d * S.a z + η := by
    by_cases h : 2*d < z.s
    · have h' := S.drop z h
      nlinarith [mul_le_mul_of_nonneg_left z.s1 (S.pos z), S.pos z]
    · nlinarith [mul_le_mul_of_nonneg_left (le_of_not_gt h) (S.pos z)]
  have tail := pow_nonneg (sub_nonneg.mpr z.h1) r
  have h := (mul_le_mul_of_nonneg_right (S.sub z) tail).trans (rare_miss z.h0 z.h1 r many)
  unfold win
  linarith only [sa, h, mul_nonneg (mul_nonneg (S.pos z) tail) z.s0]

theorem retry_lower {a w b : ℚ} (a1 : a ≤ 1) (h : b*a ≤ w) (r : ℕ) :
    b*(1 - (1-a)^r) ≤ retry a w r := by
  induction r with
  | zero => simp [retry]
  | succ r ih =>
    rw [retry, pow_succ]
    linarith only [h, mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr a1)]

/-- A noticeable exposed score gives an almost perfect public counterexample.
`η` is the statistical error and `r` is used for both retry loops. -/
theorem amplify (D : Law Score) (d0 : 0 < d) (d1 : d ≤ 1/4)
    (e0 : 0 ≤ η) {r : ℕ} (many : 1 ≤ ((r : ℚ)+1)*η)
    (large : 4*η ≤ d * risk d D) : 1-4*d ≤ S.boosted D r := by
  have a0 := D.nonneg S.pos
  have a1 := D.upper (fun z => (S.sub z).trans z.h1)
  have h : 2*η ≤ d * D.avg S.a := by
    nlinarith [mul_le_mul_of_nonneg_left (S.keep_mass D e0) d0.le]
  have avgCost := D.mono (S.cost d0.le e0 many)
  rw [D.scale, D.add, D.const] at avgCost
  have hwin : (1-3*d) * D.avg S.a ≤ D.avg (S.win r) := by linarith
  have ap : 0 < D.avg S.a := by
    by_contra! ha
    nlinarith [mul_nonpos_of_nonneg_of_nonpos d0.le ha,
      mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (r : ℚ)+1 by positivity) (show η ≤ 0 by nlinarith)]
  have small : (1-D.avg S.a)^r ≤ d := by
    apply le_of_mul_le_mul_left _ ap
    linarith [rare_miss a0 a1 r many]
  apply le_trans _ (retry_lower a1 hwin r)
  nlinarith [pow_nonneg (sub_nonneg.mpr a1) r]
end Screen

#print axioms Screen.amplify
end Public
