module
public import Sampling
@[expose] public section

/-! A reply contains F's verified success on the source circuit and, on
success, the next bit and the *inner* solver's success rate. The target is a
fresh circuit. Its public competitor draws its own source reply. -/
namespace Public

structure Reply where
  ok : Bool
  bit : Bool
  s : ℚ
  lo : 0 ≤ s
  hi : s ≤ 1

def Reply.score (x : Reply) : Score := ⟨x.s, x.s, x.lo, x.hi, x.lo, x.hi⟩

def Law.map {α β : Type} (D : Law α) (f : α → β) := D.bind fun x => Law.pure (f x)

def hit (x : Reply) : ℚ := if x.ok then 1 else 0

def mask : Option Bool → Reply → ℚ
  | none, x => hit x
  | some b, x => if x.bit = b then hit x else 0

def value (D : Law Reply) := D.avg hit

theorem split_bits (D : Law Reply) :
    value D = D.avg (mask (some false)) + D.avg (mask (some true)) := by
  rw [← D.add]
  unfold value
  congr 1
  funext x; cases h : x.bit <;> simp [mask,h]

def accident (d : ℚ) (x : Reply) := if d < x.s then hit x else 0

/-- A real success on a high-score instance is paid for by the uniform
random-tape union bound, all other successes by exposure against F itself. -/
theorem transfer (D : Law Reply) (b : Option Bool) (d : ℚ) :
    D.avg (fun x => mask b x * x.s) ≤
      risk d (D.map Reply.score) + D.avg (accident d) := by
  change _ ≤ D.avg (fun x => exposed d x.score) + _
  rw [← D.add]
  apply D.mono
  intro x
  have h : mask b x ≤ hit x := by
    cases b with
    | none => exact le_rfl
    | some b => simp only [mask,hit]; split_ifs <;> norm_num
  apply le_trans (mul_le_mul_of_nonneg_right h x.lo)
  by_cases hs : x.s ≤ d
  · simp only [exposed,Reply.score,accident,hs,not_lt.mpr hs,ite_true,ite_false,add_zero]
    unfold hit; split <;> simp [x.lo]
  · simp only [exposed,Reply.score,accident,hs,lt_of_not_ge hs,ite_true,ite_false,zero_add]
    unfold hit; split <;> simp [x.hi]

/-- A public one-shot reply on the target is a subset of a successful source
reply of the prescribed form, irrespective of the target tapes. -/
structure Target (base : ℚ) where
  score : Score
  subset : score.h ≤ base

theorem survive {s : ℚ} (s1 : s ≤ 1) (k : ℕ) :
    1 - k*s ≤ (1-s)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ,pow_succ]
    linarith only [mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr s1),
      mul_nonneg (Nat.cast_nonneg (α := ℚ) k) (sq_nonneg s)]

/-- These are exact marginal identities. Conditioning first on the independent
source reply gives probability (1-s)^k of passing the target's fresh tapes. -/
structure Edge (D : Law Reply) (b : Option Bool) (k : ℕ) (t : ℚ) where
  fresh : Law (Target (D.avg (mask b)))
  marginal : fresh.avg (fun y => y.score.s) = t
  independent : D.avg (fun x => mask b x * (1 - x.s)^k) = fresh.avg (fun y => y.score.h)

namespace Edge
variable {D : Law Reply} {b : Option Bool} {k : ℕ} {t : ℚ} (E : Edge D b k t)

theorem reuse : D.avg (fun x => mask b x * (1 - k*x.s)) ≤ E.fresh.avg (fun y => y.score.h) := by
  rw [← E.independent]
  apply D.mono
  intro x
  apply mul_le_mul_of_nonneg_left (survive x.hi k)
  cases b <;> simp only [mask,hit] <;> split_ifs <;> norm_num

def profile := E.fresh.map Target.score

theorem loss (d : ℚ) :
    D.avg (mask b) ≤ E.fresh.avg (fun y => y.score.h) +
      k * (risk d (D.map Reply.score) + D.avg (accident d)) := by
  have h : D.avg (mask b) ≤ E.fresh.avg (fun y => y.score.h) +
      k * D.avg (fun x => mask b x * x.s) := by
    apply le_trans _ (add_le_add_left E.reuse _)
    rw [← D.scale, ← D.add]
    apply D.mono
    intro x; exact le_of_eq (by ring)
  have h' := mul_le_mul_of_nonneg_left (transfer D b d) (Nat.cast_nonneg (α := ℚ) k)
  exact h.trans (by linarith only [h'])

/-- Markov's step with the conditional upper bound h ≤ base. -/
theorem clip {e : ℚ} (e0 : 0 < e) (low : t ≤ e/2) :
    E.fresh.avg (fun y => y.score.h) ≤ risk e E.profile + D.avg (mask b)/2 := by
  let a := D.avg (mask b)
  have a0 : 0 ≤ a := by
    apply D.nonneg; intro x
    cases b <;> simp only [mask,hit] <;> split_ifs <;> norm_num
  have h : E.fresh.avg (fun y => e * y.score.h) ≤ E.fresh.avg (fun y =>
      e * exposed e y.score + a * y.score.s) := by
    apply E.fresh.mono
    intro y; unfold exposed; split
    · linarith only [mul_nonneg a0 y.score.s0]
    · have he : e ≤ y.score.s := (lt_of_not_ge ‹_›).le
      linarith only [mul_le_mul_of_nonneg_left y.subset e0.le,
        mul_le_mul_of_nonneg_left he a0]
  rw [E.fresh.add, E.fresh.scale, E.fresh.scale, E.fresh.scale, E.marginal] at h
  change _ ≤ E.fresh.avg (fun y => exposed e y.score) + a/2
  apply le_of_mul_le_mul_left _ e0
  linarith only [h, mul_le_mul_of_nonneg_left low a0]

/-- This applies both to a same-prefix competitor and to a parent who keeps
only a specified next bit. -/
theorem gap {d e γ : ℚ} (k1 : 1 ≤ (k : ℚ)) (e0 : 0 < e) (g0 : 0 < γ)
    (src : k * risk d (D.map Reply.score) ≤ γ/8)
    (tail : k * D.avg (accident d) ≤ γ/8)
    (dst : k * risk e E.profile ≤ γ/8)
    (large : γ ≤ D.avg (mask b)) : e/2 < t := by
  by_contra! h
  have hr := mul_le_mul_of_nonneg_right k1 (risk_nn e E.profile)
  linarith only [src,tail,dst,large,hr,E.loss d,E.clip e0 h,g0]
end Edge

theorem suppress {d s : ℚ} (hs : d ≤ s) (s1 : s ≤ 1)
    (k : ℕ) : (1-s)^k ≤ (1-d)^k :=
  pow_le_pow_left₀ (sub_nonneg.mpr s1) (by linarith) k

#print axioms Edge.gap
#print axioms survive
end Public
