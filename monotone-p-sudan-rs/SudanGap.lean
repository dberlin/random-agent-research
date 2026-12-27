module
public import SudanBalance
public import SudanGrid

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Sudan
variable {C Q ℓ k : ℕ} {B : ℝ} {K : Type} [Field K] [Fintype K] [DecidableEq K]
  {Y : Law (Finset (Grid K))}

/-- A convenient geometric majorant after plucking. -/
theorem Balance.budgets (b : Balance C Q ℓ k B) (rob : RobustSunflower C)
    (eq : Fintype.card K = Q) (hy : ProductLaw (bias ℓ) Y) :
    Budgets (Grid K) (yes K (2*ℓ)) Y k (fun j => ((Q:ℝ)/B)^j)
      (fun j => 1/(Q:ℝ)^j) (tol k Q B) := by
  have hq := b.qp
  have hb := b.bp
  refine ⟨b.one,fun _ => by positivity,⟨by simp,by simpa using (show 1 ≤ Q / B by linarith [b.kap])⟩,
    fun _ => by positivity,?_,b.range_tol.1.le,?_⟩
  · intro A hA
    rw [← eq]
    exact yes_bound A (by have := b.kl; omega)
  · intro D w
    obtain ⟨E,we,te,le,err⟩ := D.pluck rob hy b.range_bias.1 b.range_bias.2
      b.range_tol.1 b.range_tol.2 w
    refine ⟨E,we,?_,le,err⟩
    intro j
    by_cases hi : j ≤ 2*k
    · by_cases hj : 1 ≤ j
      · exact (te j).trans (b.layer_le j hj hi)
      · have e : j = 0 := by omega
        simpa [e,limit] using te 0
    · have he : E.layer j = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro A ha
        obtain ⟨hm,eqA⟩ := mem_filter.mp ha
        exact hi (eqA.ge.trans (we A hm))
      rw [he,card_empty,Nat.cast_zero]; positivity

/-- Manuscript Lemma 4.3, abstracting only the balanced parameters. -/
theorem separation (b : Balance C Q ℓ k B) (rob : RobustSunflower C)
    (eq : Fintype.card K = Q) (hy : ProductLaw (bias ℓ) Y)
    {n : ℕ} {f : Signal (Grid K)} (c : Circuit n f) (τ : ℝ) :
    (yes K (2*ℓ)).pr (fun x => τ ≤ f x) - Y.pr (fun y => τ ≤ f y) ≤
      1/(B-1) + n * (1/B^k) := by
  have a : 0 < B-1 := by linarith [b.lo]
  have g : 1/(B-1) ≤ 1 := (div_le_one a).mpr (by linarith [b.lo])
  have hb := b.bp
  rcases (b.budgets rob eq hy).dichotomy c τ with h | h
  · exact h.trans ((mul_le_mul_of_nonneg_left b.up_error (Nat.cast_nonneg n)).trans
      (le_add_of_nonneg_left (by positivity)))
  · refine h.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)))
    · simpa using b.geom_error 0 k (by omega)
    · exact (b.geom_error k (2*k) (by omega)).trans (mul_le_of_le_one_left (by positivity) g)

variable {V : Type}

/-- The observable outcome of an arbitrary circuit/threshold pair is a truth
table on a finite space. Arbitrary randomization factors through this space,
without a finite-coins restriction or measurability on real gate functions. -/
abbrev Table (V : Type) := Finset V → Prop

def Realizes (n : ℕ) (t : Table V) : Prop :=
  ∃ f : Signal V, Circuit n f ∧ ∃ τ : ℝ, t = fun x => τ ≤ f x

def Small (s : ℝ) (t : Table V) : Prop := ∃ n : ℕ, n ≤ s ∧ Realizes n t

structure Randomized (V : Type) (s : ℝ) where
  dist : Law {t : Table V // Small s t}

namespace Randomized
variable {s : ℝ} (R : Randomized V s)

def accept (x : Finset V) := R.dist.pr (fun t => t.val x)

def avg (D : Law (Finset V)) := R.dist.E (fun t => D.pr t.val)

def agreement (P : Table V) (X Y : Law (Finset V)) :=
  R.dist.E (fun t => ((X.pr (fun x => t.val x ↔ P x)) + (Y.pr (fun y => t.val y ↔ P y))) / 2)

theorem avg_eq [Fintype V] [DecidableEq V] (D : Law (Finset V)) : R.avg D = D.E R.accept :=
  (D.commute R.dist (fun x t => hit (t.val x))).symm

theorem error_gap [Fintype V] [DecidableEq V] (P : Table V) (X Y : Law (Finset V))
    (hx : X.pr P = 1) (correct : ∀ x, (P x → 2/3 ≤ R.accept x) ∧ (¬P x → R.accept x ≤ 1/3)) :
    1/3 - Y.pr P ≤ R.avg X - R.avg Y := by
  rw [R.avg_eq,R.avg_eq]
  have a : 2/3 * X.pr P ≤ X.E R.accept := by
    unfold Law.pr
    rw [← X.scale]
    refine X.mono fun x => ?_
    by_cases h : P x
    · rw [hit_true h,mul_one]; exact (correct x).1 h
    · rw [hit_false h,mul_zero]; exact R.dist.pr_nonneg _
  have b : Y.E R.accept ≤ 1/3 + Y.pr P := by
    unfold Law.pr
    rw [← Y.const (1/3),← Y.add]
    refine Y.mono fun x => ?_
    by_cases h : P x
    · rw [hit_true h]; exact (R.dist.pr_one _).trans (le_add_of_nonneg_left (by norm_num))
    · rw [hit_false h,add_zero]; exact (correct x).2 h
  linarith

theorem score (P : Table V) (X Y : Law (Finset V)) (hx : X.pr P = 1) :
    R.agreement P X Y ≤ (1 + (R.avg X - R.avg Y) + Y.pr P)/2 := by
  let a := fun t : {t : Table V // Small s t} => X.pr t.val
  let b := fun t : {t : Table V // Small s t} => Y.pr t.val
  let m := fun t : {t : Table V // Small s t} =>
    (X.pr (fun x => t.val x ↔ P x) + Y.pr (fun y => t.val y ↔ P y))/2
  have h : R.dist.E (fun t => 2*m t + b t) ≤ R.dist.E (fun t => a t + (1+Y.pr P)) := by
    apply R.dist.mono
    intro t
    have i : X.pr (fun x => t.val x ↔ P x) ≤ X.pr t.val + X.pr (fun x => ¬P x) :=
      X.pr_or fun x e => or_iff_not_imp_left.mpr (fun n hp => n (e.mpr hp))
    have j : Y.pr (fun x => t.val x ↔ P x) ≤ Y.pr (fun x => ¬t.val x) + Y.pr P :=
      Y.pr_or fun x e => or_iff_not_imp_right.mpr (fun n ht => n (e.mp ht))
    dsimp [a,b,m]
    linarith [X.pr_compl P,Y.pr_compl t.val]
  rw [R.dist.add,R.dist.scale,R.dist.add,R.dist.const] at h
  change R.dist.E m ≤ (1+(R.dist.E a - R.dist.E b)+Y.pr P)/2
  linarith

theorem gap (b : Balance C Q ℓ k B) (rob : RobustSunflower C)
    (eq : Fintype.card K = Q) (hy : ProductLaw (bias ℓ) Y) (A : Randomized (Grid K) s) :
    A.avg (yes K (2*ℓ)) - A.avg Y ≤ 1/(B-1) + s * (1/B^k) := by
  have hb := b.bp
  have h : A.dist.E (fun t => (yes K (2*ℓ)).pr t.val) ≤
      A.dist.E (fun t => Y.pr t.val + (1/(B-1) + s * (1/B^k))) := by
    apply A.dist.mono
    rintro ⟨t,n,le,f,c,τ,rfl⟩
    rw [add_comm]
    exact sub_le_iff_le_add.mp ((separation b rob eq hy c τ).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right le (by positivity))))
  rw [A.dist.add,A.dist.const,add_comm] at h
  exact sub_le_iff_le_add.mpr h

end Randomized
end Sudan
