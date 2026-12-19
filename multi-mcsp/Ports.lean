module

public import MachineLang

@[expose] public section
namespace Multi.Exec
open scoped Classical
universe u
variable {X Y : Type u} {Γ Δ : X → Env} {ρ : Y → Env}

/-- The original input is still available under `k` loop bindings. -/
def Under (ρ : Y → Env) (Γ : X → Env) (f : Y → X) (k : ℕ) : Prop :=
  ∀ y j, ρ y (k+j) = Γ (f y) j

private theorem drop_eval (e : Expr) (k : ℕ) :
    ∃ a : Expr, ∀ η : Env, a.eval η = e.eval (fun j => η (k+j)) := by
  induction k with
  | zero => exact ⟨e,fun η => by simp⟩
  | succ k ih =>
    obtain ⟨a,ha⟩ := ih
    refine ⟨.drop a,fun η => ?_⟩
    rw [Expr.eval,ha]; simp only [Nat.succ_add]

theorem Under.lift {f : Y → X} {k : ℕ} (h : Under ρ Γ f k) {a : X → ℕ} (ha : N Γ a) :
    N ρ (fun y => a (f y)) := by
  obtain ⟨e,he⟩ := ha
  obtain ⟨b,hb⟩ := drop_eval e k
  exact ⟨b,fun y => (hb _).trans ((congrArg e.eval (funext (h y))).trans (he _))⟩

/-- Each virtual port has a uniform implementation at every computed address,
    even inside nested loops. This is a proof obligation, not a new instruction. -/
def Ports (Γ Δ : X → Env) : Prop :=
  ∀ (j : ℕ) {Y : Type u} (f : Y → X) (ρ : Y → Env) (k : ℕ), Under ρ Γ f k →
    ∀ i : Y → ℕ, N ρ i → N ρ (fun y => Δ (f y) j (i y))

namespace Ports

private theorem bind (h : Ports Γ Δ) (f : Y → X) (v : Y → ℕ → ℕ) :
    Ports (fun y => push (v y) (Γ (f y))) (fun y => push (v y) (Δ (f y))) := by
  intro j Z g η k hk i hi
  cases j with
  | zero =>
    exact (N.read k hi).congr fun z => congrFun (hk z 0) (i z)
  | succ j =>
    refine h j (fun z => f (g z)) η (k+1) ?_ i hi
    intro z l
    rw [show k+1+l = k+(l+1) by omega]
    exact hk z (l+1)

/-- Eliminate all virtual reads, preserving the denotation of the program. -/
theorem eval (h : Ports Γ Δ) (e : Expr) : N Γ (fun x => e.eval (Δ x)) := by
  induction e generalizing X with
  | lit n => exact N.const n
  | read j i ih => exact h j id Γ 0 (by intro x l; simp) _ (ih h)
  | drop e ih =>
    exact ih (Δ := fun x j => Δ x (j+1)) (fun j => h (j+1))
  | swap e ih =>
    exact ih (Δ := fun x j => Δ x (Equiv.swap 0 1 j)) (fun j => h (Equiv.swap 0 1 j))
  | op f a b ia ib => exact (ia h).op (ib h) f
  | pow2 a b ia ib => exact (ia h).pow2 (ib h)
  | count n b hn hb =>
    let t x := n.eval (Δ x)
    let f (y : Σ x, Fin (t x)) := y.1
    have ha := hb (h.bind f (fun y _ => y.2.val))
    refine ((hn h).count (fun x i => b.eval (push (fun _ => i.val) (Δ x)) ≠ 0)
      (ha.eq (N.const 0)).not).congr fun x => ?_
    rw [Expr.eval]
    apply congrArg Finset.card
    ext; simp
  | tab n b body i hn hc hb hi =>
    let t x := n.eval (Δ x)
    let mem x := history body.eval (Δ x) (b.eval (Δ x))
    let f (y : Σ x, Fin (t x)) := y.1
    have hprev := h.bind f (fun y => mem y.1 y.2.val)
    have env := hprev.bind id (fun y _ => y.2.val)
    have val := hb env
    refine (hn h).tab (hc h) (hi h) mem (fun _ _ => rfl) (fun _ _ _ => rfl) ?_ ?_
    · intro x j; exact min_le_right ..
    · have base := ((hc h).pull f).push (fun y => mem y.1 y.2.val)
      have lim := base.push (fun y _ => y.2.val)
      refine ((val.le lim).ite val lim).congr fun y => ?_
      split
      · exact (min_eq_left (by assumption)).symm
      · exact (min_eq_right (le_of_not_ge (by assumption))).symm

end Ports
end Multi.Exec
