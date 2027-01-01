module

public import PromiseSuffixEnvelope

@[expose] public section
noncomputable section
namespace PartialComposition.Suffix
open Finset
open scoped Classical

variable {lam U u : ℝ} {L : List ℝ}

def load (k : ℝ → ℕ) : List ℝ → ℝ
  | [] => 0
  | u::L => (k u:ℝ)*u + load k L

structure Nodes (k : ℝ → ℕ) (lam U : ℝ) (L : List ℝ) where
  index : Type
  [fin : Fintype index]
  point : index → ℂ
  level : index → ℝ
  distinct : Function.Injective point
  mem : ∀ i, level i ∈ L
  up : ∀ i, 0 < (point i).im
  cap : ∀ i, ‖point i‖ ≤ 2*U
  mass : ∑ i, (k (level i):ℝ)*(point i).im = lam*load k L
  vanish : ∀ i v, level i ≤ v → stack v (lam^2) L (point i) = 0

attribute [instance] Nodes.fin

def seedZero (lam u : ℝ) := ((lam*u:ℝ):ℂ)*Complex.I

lemma gain_zero (up : 0 < u) (lp : 0 < lam) {v : ℝ} (hit : u ≤ v) :
    gain u (lam^2) (u ≤ v) (seedZero lam u) = 0 := by
  have hz : 0 < (seedZero lam u).im := by simp [seedZero,mul_pos lp up]
  have ne := avoids_square hz u
  rw [gain,coeff,ite_eq_left hit,add_div' _ _ _ ne]
  apply div_eq_zero_iff.mpr
  left
  rw [seedZero,mul_pow,Complex.I_sq]
  push_cast
  ring

lemma node_distinct {α : Type} {point : α → ℂ} (inj : Function.Injective point)
    {x : α → Bool → ℂ} (roots : ∀ i, PairRoots u (point i) (x i))
    {z : ℂ} (near : ‖z‖ < u/2) :
    Function.Injective (fun a : Option (α × Bool) => a.elim z (fun ib => x ib.1 ib.2)) := by
  have apart (i b) : z ≠ x i b := fun e => (not_lt_of_ge (roots i |>.band b).1) (e ▸ near)
  rintro (_|⟨i,b⟩) (_|⟨j,c⟩) eq
  · rfl
  · exact (apart j c eq).elim
  · exact (apart i b eq.symm).elim
  have child : x i b = x j c := eq
  have same : i = j := inj (by rw [← (roots i).lift b,← (roots j).lift c,child])
  subst j
  have eqb : b = c := by
    cases b <;> cases c
    · rfl
    · exact ((roots i).distinct child.symm).elim
    · exact ((roots i).distinct child).elim
    rfl
  rw [eqb]

/-- At level u, preimages of iλu have total height λu exactly. The
empty list has no nodes; a singleton list contributes just its root. -/
theorem nodes (ladder : Ladder U L) (lp : 0 < lam) (small : lam < 1/2) (k : ℝ → ℕ) :
    Nonempty (Nodes k lam U L) := by
  induction ladder with
  | endAt U =>
    exact ⟨{
      index := Empty
      point := Empty.elim
      level := Empty.elim
      distinct := by intro i; exact Empty.elim i
      mem := fun i => nomatch i
      up := fun i => nomatch i
      cap := fun i => nomatch i
      mass := by simp [load]
      vanish := fun i => nomatch i }⟩
  | @step u U L up le rest ih =>
    obtain ⟨E⟩ := ih
    choose x roots pos total using fun i => split_level up (show ‖E.point i‖ ≤ u/2 by
      linarith only [E.cap i,up]) (E.up i)
    let p := fun a : Option (E.index × Bool) => a.elim (seedZero lam u) (fun ib => x ib.1 ib.2)
    let l := fun a : Option (E.index × Bool) => a.elim u (fun ib => E.level ib.1)
    have posz : 0 < (seedZero lam u).im := by simp [seedZero,mul_pos lp up]
    have near : ‖seedZero lam u‖ < u/2 := by
      rw [seedZero,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (mul_pos lp up)]
      nlinarith only [mul_lt_mul_of_pos_right small up]
    refine ⟨{
      index := Option (E.index × Bool)
      point := p
      level := l
      distinct := node_distinct E.distinct roots near
      mem := ?_
      up := ?_
      cap := ?_
      mass := ?_
      vanish := ?_ }⟩
    · rintro (_|⟨i,b⟩)
      · exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (E.mem i)
    · rintro (_|⟨i,b⟩)
      · exact posz
      exact pos i b
    · rintro (_|⟨i,b⟩)
      · exact near.le.trans (by linarith)
      exact ((roots i).band b).2.trans (by linarith)
    · rw [Fintype.sum_option,Fintype.sum_prod_type]
      have calcSum (i) : (∑ b, (k (l (some (i,b))):ℝ)*(p (some (i,b))).im) =
          (k (E.level i):ℝ)*(E.point i).im := by
        change (∑ b, (k (E.level i):ℝ)*(x i b).im) = _
        rw [← mul_sum,total]
      simp only [calcSum,E.mass,load]
      change (k u:ℝ)*(seedZero lam u).im + _ = _
      rw [seedZero,Complex.mul_I_im,Complex.ofReal_re]
      ring
    rintro (_|⟨i,b⟩) v hit
    · change stack v (lam^2) (u::L) (seedZero lam u) = 0
      rw [stack,gain_zero up lp (show u ≤ v from hit),zero_mul]
    change stack v (lam^2) (u::L) (x i b) = 0
    rw [stack,(roots i).lift,E.vanish i v hit,mul_zero]

end PartialComposition.Suffix
