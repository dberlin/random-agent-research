import FloorsExampleCoefficient

namespace Floors.Matching
open Finset
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

/-- A squarefree polynomial with real coefficients, evaluated on the cube. -/
def Represents (p : Gate I) (c : Finset I → ℝ) :=
  ∀ x, val (p x) = ∑ S, c S * ∏ i ∈ S, val (x i)

def DegreeLE (p : Gate I) (d : ℕ) :=
  ∃ c, Represents p c ∧ ∀ S, c S ≠ 0 → #S ≤ d

/-- Expand each point indicator into its literal product and distribute. -/
theorem represents_exists (p : Gate I) : ∃ c, Represents p c := by
  let a := fun (y : I → Bool) (S : Finset I) =>
    (∏ i ∈ S, sign (y i)) * ∏ i ∈ univ \ S, val (!(y i))
  have delta (x y : I → Bool) :
      (∑ S, a y S * ∏ i ∈ S, val (x i)) = if y = x then (1:ℝ) else 0 := by
    have lit (i) : sign (y i) * val (x i) + val (!(y i)) = if y i = x i then 1 else 0 := by
      cases y i <;> cases x i <;> norm_num [sign,val]
    calc
      _ = ∏ i, (sign (y i) * val (x i) + val (!(y i))) := by
        rw [prod_add,powerset_univ]
        apply sum_congr rfl; intro S _; unfold a; rw [prod_mul_distrib]; ring
      _ = _ := by simp_rw [lit]; rw [prod_boole]; simp [funext_iff]
  refine ⟨fun S => ∑ y, val (p y) * a y S,?_⟩
  intro x
  simp only [sum_mul,mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum,delta]
  simp

/-- An unfixed coordinate annihilates the signed cube sum. -/
theorem cancel_free (w : I → Bool → ℝ) (S : Finset I) (hs : #S < Fintype.card I)
    (hw : ∀ i ∉ S, ∀ b, w i b = 1) : (∑ x : I → Bool, chi x * ∏ i, w i (x i)) = 0 := by
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card (t := univ) (by simpa using hs)
  simp only [chi,← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : I => Bool) (fun i b => sign b * w i b)]
  exact prod_eq_zero (mem_univ i) (by simp [hw i hi,sign])

theorem degree_full {p : Gate I} (h : top p ≠ 0) (d : ℕ) :
    DegreeLE p d ↔ Fintype.card I ≤ d := by
  constructor
  · rintro ⟨c,hc,hd⟩
    by_contra! hl
    apply h
    unfold Represents at hc
    unfold top; simp_rw [hc,mul_sum]; rw [sum_comm]
    apply sum_eq_zero
    intro S _
    by_cases e : c S = 0
    · simp [e]
    have hz := cancel_free (fun i b => if i ∈ S then val b else 1) S ((hd S e).trans_lt hl)
      (fun i hi b => by simp [hi])
    simp only [prod_ite_mem,univ_inter] at hz
    simp_rw [mul_left_comm (chi _) (c S),← mul_sum,hz,mul_zero]
  · intro hle
    obtain ⟨c,hc⟩ := represents_exists p
    exact ⟨c,hc,fun S _ => (card_le_univ S).trans hle⟩

inductive Tree (I : Type) where
  | leaf (b : Bool)
  | ask (i : I) (no yes : Tree I)

def Tree.run : Tree I → Gate I
  | .leaf b => fun _ => b
  | .ask i no yes => fun x => if x i then yes.run x else no.run x

def Tree.depth : Tree I → ℕ
  | .leaf _ => 0
  | .ask _ no yes => max no.depth yes.depth + 1

omit [Fintype I] in
/-- Runs on a partial cube: the tree need only compute p where coordinates
outside S agree with x. Repeated queries are allowed in the lower bound. -/
theorem ask_remaining (p : Gate I) (S : Finset I) (x : I → Bool) :
    ∃ t : Tree I, t.depth ≤ #S ∧ ∀ y, (∀ i ∉ S, y i = x i) → t.run y = p y := by
  induction S using Finset.induction_on generalizing x with
  | empty =>
    refine ⟨.leaf (p x),le_rfl,fun y h => ?_⟩
    exact congrArg p (funext fun i => (h i (notMem_empty i)).symm)
  | @insert i S hi ih =>
    obtain ⟨no,hn,rn⟩ := ih (Function.update x i false)
    obtain ⟨yes,hy,ry⟩ := ih (Function.update x i true)
    refine ⟨.ask i no yes,?_,?_⟩
    · rw [Tree.depth,card_insert_of_notMem hi]; exact Nat.succ_le_succ (max_le hn hy)
    · intro y he
      have e (l) (hl : l ∉ S) : y l = Function.update x i (y i) l := by
        by_cases eq : l = i
        · simp [eq]
        · rw [Function.update_of_ne eq]; exact he l (by simp [eq,hl])
      cases h : y i <;> simp only [h] at e
      · simpa [Tree.run,h] using rn y e
      · simpa [Tree.run,h] using ry y e

theorem short_tree_cancel (t : Tree I) (w : I → Bool → ℝ) (S : Finset I)
    (hs : #S + t.depth < Fintype.card I) (hw : ∀ i ∉ S, ∀ b, w i b = 1) :
    (∑ x : I → Bool, chi x * (∏ i, w i (x i)) * val (t.run x)) = 0 := by
  induction t generalizing w S with
  | leaf b => simp only [Tree.run,← sum_mul,cancel_free w S (by simpa [Tree.depth] using hs) hw,zero_mul]
  | ask r no yes ihn ihy =>
    let v := fun (b : Bool) i u => if i = r then (if u = b then w i u else 0) else w i u
    have hv (b) (i) (hi : i ∉ insert r S) (u) : v b i u = 1 := by
      simp at hi; simp [v,hi.1,hw i hi.2]
    rw [Tree.depth] at hs
    have le := card_insert_le r S
    have hn := ihn (v false) (insert r S) (by omega) (hv false)
    have hy := ihy (v true) (insert r S) (by omega) (hv true)
    have e (x : I → Bool) (b) : (∏ i, v b i (x i)) =
        if x r = b then ∏ i, w i (x i) else 0 := by
      split
      · next h => apply prod_congr rfl; intro i _; by_cases hi : i = r <;> simp [v,hi,h]
      · next h => exact prod_eq_zero (mem_univ r) (by simp [v,h])
    apply Eq.trans _ ((congrArg₂ (· + ·) hn hy).trans (zero_add 0))
    rw [← sum_add_distrib]
    apply sum_congr rfl; intro x _; cases h : x r <;> simp [Tree.run,e,h]

def DepthLE (p : Gate I) (d : ℕ) := ∃ t : Tree I, t.run = p ∧ t.depth ≤ d

theorem depth_full {p : Gate I} (h : top p ≠ 0) (d : ℕ) :
    DepthLE p d ↔ Fintype.card I ≤ d := by
  constructor
  · rintro ⟨t,rfl,ht⟩
    by_contra! hl
    apply h
    have e := short_tree_cancel t (fun _ _ => 1) ∅ (by simp; omega) (by simp)
    simpa [top] using e
  · intro hle
    obtain ⟨t,ht,e⟩ := ask_remaining p univ (fun _ => false)
    exact ⟨t,funext fun y => e y (by simp),ht.trans hle⟩

theorem f_degree {k j : ℕ} {P : Gate (Fin k)} (a : RowOK j P) (hj : 3 ≤ j) (d : ℕ) :
    (DegreeLE (f P) d ↔ k^4 ≤ d) ∧ (DepthLE (f P) d ↔ k^4 ≤ d) := by
  rw [degree_full (f_top a hj),depth_full (f_top a hj),scope_card]; simp

end
end Floors.Matching
