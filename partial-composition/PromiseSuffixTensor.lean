module

public import PromiseEndpointPrice

@[expose] public section
noncomputable section
namespace PartialComposition.Suffix
open Finset Endpoint
open scoped Classical
variable {ι : Type} [Fintype ι] {J : ι → Type} [∀ i, Fintype (J i)]
  {g : (i : ι) → Promise (Cube (J i))} {time : ι → ℝ} {d : ℕ}
  {row : (i : ι) → ℝ → Cube (J i) → ℝ}

/-- Finite separated sums. Each term, not each variable, has a single
joint degree cap. The representation is in the *unscaled* phase variables. -/
inductive Tensor (ι : Type) [Fintype ι] (d : ℕ) : ((ι → ℝ) → ℝ) → Prop where
  | pure (a : ℝ) (n : ι → ℕ) (f : ι → ℝ → ℝ) (cost : ∑ i, n i ≤ d)
      (each : ∀ i, Trig (n i) (f i)) : Tensor ι d (fun t => a * ∏ i, f i (t i))
  | add {p q} : Tensor ι d p → Tensor ι d q → Tensor ι d (fun t => p t + q t)

lemma Tensor.mono {p : (ι → ℝ) → ℝ} {e : ℕ} (h : Tensor ι d p) (le : d ≤ e) : Tensor ι e p := by
  induction h with
  | pure a n f cost each => exact .pure a n f (cost.trans le) each
  | add _ _ a b => exact a.add b

def average (row : (i : ι) → ℝ → Cube (J i) → ℝ) (p : Blocks J → ℝ) (t : ι → ℝ) :=
  ∑ x : Blocks J, p x * ∏ i, row i (t i) (x i)

variable (system : ∀ i, Bridge (ordinary (J i)) (g i) (time i) (row i))
include system in
theorem joint {p : Blocks J → ℝ} (t : Deg (blocks J).coord d p) :
    Tensor ι d (average row p) := by
  let H := fun D (q : Blocks J → ℝ) => ∀ (n : ι → ℕ) (f : (i : ι) → Cube (J i) → ℝ),
    (∀ i, Deg (ordinary (J i)).coord (n i) (f i)) →
    Tensor ι (D + ∑ i,n i) (average row (fun x => q x * ∏ i, f i (x i)))
  have test : H d p := by
    apply t.by_var H
    · intro a n f h
      convert Tensor.pure (d:=0 + ∑ i, n i) a n (fun i u => mean (row i u) (f i))
        (by omega) (fun i => (system i).band (h i)) using 1
      funext z
      unfold average mean
      rw [Fintype.prod_sum (κ:=fun i => Cube (J i)),mul_sum]
      apply sum_congr rfl
      intro x _
      rw [prod_mul_distrib]
      ring
    · intro j a b u v n f h
      convert (u n f h).add (v n f h) using 1
      funext z
      simp only [average,add_mul,sum_add_distrib]
    · intro j a u e n f h
      let i := e.1
      let m := fun t => n t + (if t = i then 1 else 0)
      let F := fun (t : ι) (y : Cube (J t)) => if w : t = i then f t y * bit (w.symm ▸ e.2) y else f t y
      have each : ∀ t, Deg (ordinary (J t)).coord (m t) (F t) := by
        intro t
        by_cases w : t = i
        · subst t; simp only [m,F,ite_true,dite_true]; exact (h _).mul (Deg.var _)
        simpa only [m,F,ite_eq_right w,dite_eq_right w,add_zero] using h t
      have charge : ∑ t, m t = (∑ t, n t)+1 := by simp [m,sum_add_distrib]
      have move (x : Blocks J) : ∏ t, F t (x t) = (∏ t, f t (x t))*(blocks J).coord e x := by
        rw [← mul_prod_erase _ (fun t => F t (x t)) (mem_univ i),
          ← mul_prod_erase _ (fun t => f t (x t)) (mem_univ i)]
        have other : ∏ t ∈ univ.erase i, F t (x t) = ∏ t ∈ univ.erase i, f t (x t) := by
          apply prod_congr rfl; intro t ht; simp [F,(mem_erase.mp ht).1]
        rw [other]; simp only [F,dite_true]; change f i (x i)*bit e.2 (x i)*_=_*bit e.2 (x i); ring
      have k := u m F each
      rw [charge] at k
      convert k using 1
      · omega
      funext z
      unfold average
      apply sum_congr rfl
      intro x _
      dsimp only
      rw [move]; ring
    · intro j k a u le n f h; exact (u n f h).mono (Nat.add_le_add_right le _)
  simpa using test (fun _ => 0) (fun _ _ => 1) (fun _ => Deg.const 1)

end PartialComposition.Suffix
