module

public import PachCofactor
public import PachCapBasic

/-! Draw all other rows from subprobabilities. Replace the irrelevant
own row by its original normalized law, then resample it from its
subprobability. There is no loss from renormalizing a masked mixture. -/

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Finset Matrix
variable {d : ℕ} {Ω : Fin d → Type*} [∀ i, Fintype (Ω i)]
  {q p : ∀ i, Ω i → ℝ} {v : ∀ i, Ω i → Fin d → ℝ} {U : ℝ}

omit [∀ i, Fintype (Ω i)] in
def atRow (q : ∀ i, Ω i → ℝ) (i : Fin d) (P : Ω i → ℝ) (J : (∀ l, Ω l)) :=
  ∏ l, Function.update q i P l (J l)

omit [∀ i, Fintype (Ω i)] in
lemma atRow_nn (i : Fin d) {P : Ω i → ℝ} (hq : ∀ l j, 0 ≤ q l j) (hp : ∀ j, 0 ≤ P j)
    (J : (∀ l, Ω l)) : 0 ≤ atRow q i P J := by
  refine prod_nonneg fun l _ => ?_
  by_cases e : l = i
  · subst l; rw [Function.update_self]; exact hp _
  rw [Function.update_of_ne e]
  exact hq _ _

lemma atRow_mass (i : Fin d) {P : Ω i → ℝ} (hq : ∀ l j, 0 ≤ q l j)
    (sum : ∀ l, ∑ j, q l j ≤ 1) (hp : ∑ j, P j = 1) : ∑ J, atRow q i P J ≤ 1 := by
  unfold atRow
  rw [← Fintype.prod_sum (Function.update q i P)]
  refine prod_le_one₀ ?_ ?_
  · intro l _
    by_cases e : l = i
    · subst l; rw [Function.update_self,hp]; exact zero_le_one
    rw [Function.update_of_ne e]
    exact sum_nonneg fun _ _ => hq _ _
  · intro l _
    by_cases e : l = i
    · subst l; rw [Function.update_self,hp]
    rw [Function.update_of_ne e]
    exact sum l

lemma resample_sub (i : Fin d) {P : Ω i → ℝ} (hs : ∑ j, P j = 1) (q : ∀ i, Ω i → ℝ)
    (f : (∀ l, Ω l) → ℝ) :
    (∑ J, atRow q i P J * ∑ j, q i j * f (Function.update J i j)) =
      ∑ J : (∀ l, Ω l), (∏ l, q l (J l)) * f J := by
  classical
  let r := Function.update q i P
  have sum : ∑ j, r i j = 1 := by simp only [r,Function.update_self,hs]
  simp_rw [mul_sum]
  rw [sum_comm]
  conv_rhs => rw [← sum_fiberwise univ (fun J : (∀ l, Ω l) => J i)]
  refine sum_congr rfl fun j _ => ?_
  calc
    _ = q i j * ∑ J : (∀ l, Ω l), (∏ l, r l (J l)) * f (Function.update J i j) := by
      rw [mul_sum]
      exact sum_congr rfl fun J _ => mul_left_comm _ _ _
    _ = _ := by
      rw [sum_frameProduct_insert i sum,mul_sum]
      refine sum_congr rfl fun J hJ => ?_
      rw [← mul_prod_erase univ (fun l => q l (J l)) (mem_univ i), (mem_filter.mp hJ).2,mul_assoc]
      have same : (∏ l ∈ univ.erase i, r l (J l)) = ∏ l ∈ univ.erase i, q l (J l) := by
        exact prod_congr rfl fun l hl => by rw [show r l = q l from Function.update_of_ne (mem_erase.mp hl).1 _ _]
      rw [same]

omit [∀ i, Fintype (Ω i)] in
def discr (v : ∀ i, Ω i → Fin d → ℝ) (J : (∀ l, Ω l)) := |(Matrix.of fun i => v i (J i)).det|

lemma integrate_fiber (i : Fin d) {P : Ω i → ℝ}
    (nn : ∀ j, 0 ≤ P j) (total : ∑ j, P j = 1)
    (qh : ∀ l j, 0 ≤ q l j) (sub : ∀ l, ∑ j, q l j ≤ 1) (low : U^2 ≤ capZ q v 2)
    (F : (∀ l, Ω l) → ℝ) (fiber : ∀ J : (∀ l, Ω l),
      (4*d:ℝ)*(∑ j, q i j * (discr v (Function.update J i j)^2*F (Function.update J i j))) ≤
        U^2 + ∑ j, q i j * discr v (Function.update J i j)^2) :
    (2*d:ℝ)*(∑ J, capWeight q v 2 J * F J) ≤ capZ q v 2 := by
  have bound := sum_le_sum (s:=univ) fun J _ =>
    mul_le_mul_of_nonneg_left (fiber J) (atRow_nn i qh nn J)
  have aux : (∑ J, atRow q i P J * U^2) ≤ capZ q v 2 := by
    rw [← sum_mul]
    exact (mul_le_of_le_one_left (sq_nonneg _) (atRow_mass i qh sub total)).trans low
  simp only [mul_add,sum_add_distrib] at bound
  have perm (J : (∀ l, Ω l)) (u : ℝ) : atRow q i P J * (4*d*u) = 4*d*(atRow q i P J*u) := mul_left_comm _ _ _
  simp only [perm,← mul_sum] at bound
  rw [resample_sub i total q (fun J => discr v J^2*F J),resample_sub i total q (fun J => discr v J^2)] at bound
  simp only [capZ,capWeight,← mul_assoc,discr] at bound aux ⊢
  linarith only [bound,aux]

end PachSelection.Refine
