module

public import PromiseCodeSecrets

@[expose] public section
noncomputable section
namespace PartialComposition.Unbounded.PromiseCode
open Finset Polynomial
open scoped Classical

variable {K : Type} [_root_.Field K] [Fintype K] {d : ℕ}

omit [_root_.Field K] in
lemma fair (a b : K) :
    ∑ y : K → Bool, sgn (y a) * sgn (y b) = if a = b then (Fintype.card (K → Bool):ℝ) else 0 := by
  by_cases e : a = b
  · subst b
    simp [← sq,sgn_sq]
  rw [ite_eq_right e]
  let flip := fun y : K → Bool => Function.update y a (!(y a))
  have inv : Function.Involutive flip := by
    intro y
    funext x
    by_cases u : x = a
    · subst x; simp [flip]
    simp [flip,Function.update_of_ne u]
  let f := fun y : K → Bool => sgn (y a) * sgn (y b)
  have neg (y : K → Bool) : f (flip y) = -f y := by
    simp only [f,flip,Function.update_self,Function.update_of_ne (Ne.symm e)]
    have sign (v : Bool) : sgn (!v) = -sgn v := by cases v <;> norm_num [sgn]
    rw [sign,neg_mul]
  have sum : ∑ y, f (flip y) = ∑ y, f y := Equiv.sum_comp (inv.toPerm) f
  simp only [neg,sum_neg_distrib] at sum
  change ∑ y, f y = 0
  linarith only [sum]

lemma agreement {m n : Message K d} (ne : m ≠ n) :
    (univ.filter (fun x : K => (poly m).eval x = (poly n).eval x)).card < d := by
  let S := univ.filter (fun x : K => (poly m).eval x = (poly n).eval x)
  let p := poly m - poly n
  have live : p ≠ 0 := by
    intro eq
    apply ne
    apply (degreeLTEquiv K d).symm.injective
    exact Subtype.ext (sub_eq_zero.mp eq)
  have deg : p.natDegree < d := by
    rw [natDegree_lt_iff_degree_lt live,← mem_degreeLT]
    exact Submodule.sub_mem _ ((degreeLTEquiv K d).symm m).property
      ((degreeLTEquiv K d).symm n).property
  by_contra! big
  have size : p.natDegree < Fintype.card S := by
    rw [Fintype.card_coe]
    exact deg.trans_le big
  apply live
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero p (f:=fun x : S => x.val)
    Subtype.val_injective _ size
  intro x
  rw [show p = poly m - poly n from rfl,eval_sub]
  exact sub_eq_zero.mpr (mem_filter.mp x.property).2

lemma coherence (m n : Message K d) (diff : m ≠ n) :
    |corr (word encode m) (word encode n)| ≤ (d:ℝ) / Fintype.card K := by
  let f (m : Message K d) (x : K) := if x = 0 then 0 else (poly m).eval x
  let S := univ.filter (fun x : K => f m x = f n x)
  have size : S.card ≤ d := by
    let T := univ.filter (fun x : K => (poly m).eval x = (poly n).eval x)
    have e : S ⊆ insert 0 T := by
      intro x hx
      by_cases z : x = 0
      · exact mem_insert.mpr (Or.inl z)
      apply mem_insert_of_mem
      simpa [S,T,f,z] using hx
    exact (card_le_card e).trans ((card_insert_le _ _).trans (agreement diff))
  have num : ∑ i : Index K, word encode m i * word encode n i =
      (S.card:ℝ) * Fintype.card (K → Bool) := by
    rw [Fintype.sum_prod_type]
    change (∑ x : K, ∑ y : K → Bool, sgn (y (f m x)) * sgn (y (f n x))) = _
    simp_rw [fair]
    rw [← sum_filter,sum_const,nsmul_eq_mul]
  rw [corr,num,Fintype.card_prod,Nat.cast_mul,mul_div_mul_right _ _ (by positivity),
    abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr size) (Nat.cast_nonneg _)

end PartialComposition.Unbounded.PromiseCode
