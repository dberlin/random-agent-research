import FloorsExampleFractional

namespace Floors.Matching
open Finset
noncomputable section
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def pivots (p : Gate I) (x : I → Bool) := univ.filter fun i => p (toggle x i) ≠ p x
@[simp] theorem mem_pivots {p : Gate I} {x i} : i ∈ pivots p x ↔ p (toggle x i) ≠ p x := by
  simp [pivots]

theorem pivots_plug (p : Gate I) (q : Gate J) (x) :
    #(pivots (plug p q) x) = ∑ i ∈ pivots p (outputs q x), #(pivots q (row x i)) := by
  rw [← count_pins]
  have filt : pivots p (outputs q x) = univ.filter (· ∈ pivots p (outputs q x)) := by ext; simp
  rw [filt,sum_filter]
  apply sum_congr rfl
  intro i _
  have eq (l : J) : (i,l) ∈ pivots (plug p q) x ↔
      i ∈ pivots p (outputs q x) ∧ l ∈ pivots q (row x i) := by
    have step (t) : row (toggle x (i,l)) t =
        if t = i then toggle (row x t) l else row x t := by
      funext u; by_cases e : t = i <;> simp [row,toggle,e]
    by_cases h : q (toggle (row x i) l) = q (row x i)
    · have out : outputs q (toggle x (i,l)) = outputs q x := by
        funext t; unfold outputs; rw [step]; by_cases e : t = i <;> simp [e,h]
      simp [plug,out,h]
    · have out : outputs q (toggle x (i,l)) = toggle (outputs q x) i := by
        funext t
        unfold outputs; rw [step]
        by_cases e : t = i
        · subst t; simp only [ite_true,toggle_self]
          cases h₁ : q (toggle (row x i) l) <;> cases h₂ : q (row x i) <;> simp_all
        · simp [toggle,e]
      simp [plug,out,h]
  split
  · next h => apply congrArg Finset.card; ext l; rw [mem_pins,eq]; simp [h]
  · next h => apply card_eq_zero.mpr; ext l; rw [mem_pins,eq]; simp [h]

variable {j k : ℕ} {P : Gate (Fin k)}

theorem row_true_sens (a : RowOK j P) (hj : 3 ≤ j) {x} (hx : P x = true) :
    #(pivots P x) = k := by
  have e : pivots P x = univ := eq_univ_of_forall fun i => mem_pivots.mpr
    (by rw [a.isolated hj hx,hx]; decide)
  simp [e]

theorem row_false_sens (a : RowOK j P) (hj : 3 ≤ j) {x} (hx : P x = false) :
    #(pivots P x) ≤ 1 := by
  apply card_le_one.mpr
  intro i hi l hl
  simp [hx] at hi hl
  have eq := a.unique_near (x := x) hi hl (by simp; omega) (by simp; omega)
  by_contra h
  have he := congrFun eq i
  simp [toggle,h] at he

theorem G_sens_upper (a : RowOK j P) (hj : 3 ≤ j) (x) : #(pivots (G P) x) ≤ k := by
  unfold G; rw [pivots_plug]
  cases hx : G P x with
  | false =>
    apply le_trans (sum_le_sum (fun i _ => row_false_sens a hj (G_false.mp hx i)))
    simpa using card_le_univ (pivots either (outputs P x))
  | true =>
    obtain ⟨r,hr⟩ := G_true.mp hx
    have sub : pivots either (outputs P x) ⊆ {r} := by
      intro i hi
      apply mem_singleton.mpr
      by_contra ne
      apply mem_pivots.mp hi
      exact ((either_true _).mpr ⟨r,by simp [toggle,Ne.symm ne,outputs,hr]⟩).trans hx.symm
    apply le_trans (sum_le_sum_of_subset sub)
    simp [row_true_sens a hj hr]

theorem G_sens_attain (a : RowOK j P) (hj : 3 ≤ j) (b : Bool) :
    ∃ x, G P x = b ∧ #(pivots (G P) x) = k := by
  obtain ⟨w,hw⟩ := a.word
  have hk : 0 < k := by have := a.size; omega
  let r : Fin k := ⟨0,hk⟩
  cases b with
  | false =>
    let x : Block k → Bool := fun z => toggle w r z.2
    have hx : G P x = false := G_false.mpr fun _ => a.isolated hj hw r
    refine ⟨x,hx,le_antisymm (G_sens_upper a hj x) ?_⟩
    have e : pivots either (outputs P x) = univ := by
      apply eq_univ_of_forall
      intro i
      apply mem_pivots.mpr
      have hi : either (toggle (outputs P x) i) = true :=
        (either_true _).mpr ⟨i,by simp [outputs,G_false.mp hx i]⟩
      exact fun e => Bool.false_ne_true (hx.symm.trans (e.symm.trans hi))
    unfold G; rw [pivots_plug,e]
    have lo (i : Fin k) : 1 ≤ #(pivots P (row x i)) := by
      apply card_pos.mpr
      refine ⟨r,mem_pivots.mpr ?_⟩
      change P (toggle (toggle w r) r) ≠ P (toggle w r)
      rw [toggle_twice,a.isolated hj hw,hw]; decide
    simpa using sum_le_sum (s := univ) (fun i _ => lo i)
  | true =>
    let x : Block k → Bool := fun z => if z.1 = r then w z.2 else false
    have er : row x r = w := by funext i; simp [row,x]
    have hr : P (row x r) = true := by rw [er,hw]
    have hx : G P x = true := G_true.mpr ⟨r,hr⟩
    refine ⟨x,hx,le_antisymm (G_sens_upper a hj x) ?_⟩
    have hr' : r ∈ pivots either (outputs P x) := by
      apply mem_pivots.mpr
      have hi : either (toggle (outputs P x) r) = false := by
        apply (either_false _).mpr
        intro i
        by_cases he : i = r
        · simp [he,outputs,hr]
        · have ei : row x i = fun _ => false := by funext l; simp [row,x,he]
          simp [toggle,outputs,he,ei,a.reject hj false]
      exact fun e => Bool.false_ne_true (hi.symm.trans (e.trans hx))
    unfold G; rw [pivots_plug]
    exact (row_true_sens a hj hr).ge.trans
      (single_le_sum (f := fun i => #(pivots P (row x i))) (fun _ _ => Nat.zero_le _) hr')

theorem f_sensitivity (a : RowOK j P) (hj : 3 ≤ j) (b : Bool) :
    (∀ x, #(pivots (f P) x) ≤ k^2) ∧ (∃ x, f P x = b ∧ #(pivots (f P) x) = k^2) := by
  have e (y) : pivots (inner P) y = pivots (G P) y := by ext; simp [inner]
  constructor
  · intro x
    unfold f; rw [pivots_plug]
    apply le_trans (sum_le_sum (fun i _ => (show #(pivots (inner P) (row x i)) ≤ k by
      rw [e]; exact G_sens_upper a hj _)))
    simpa [sq] using Nat.mul_le_mul_right k (G_sens_upper a hj (outputs (inner P) x))
  · obtain ⟨u,hu,cu⟩ := G_sens_attain a hj b
    choose v hv cv using fun i => G_sens_attain a hj (!(u i))
    let x : Scope k → Bool := fun z => v z.1 z.2
    have ex : outputs (inner P) x = u := by
      funext i; change (!(G P (v i))) = u i; simp [hv]
    refine ⟨x,by unfold f plug; rw [ex,hu],?_⟩
    have he (i) : #(pivots (inner P) (row x i)) = k := by rw [e]; exact cv i
    unfold f; rw [pivots_plug,ex]; simp [he,cu,sq]

end
end Floors.Matching
