module

public import ActiveMaskTail

/-! Unconditioned averaging over masks and inactive inputs. Swap the active
rows with fresh independent rows; this is a permutation even if none survive. -/
set_option autoImplicit false
@[expose] public section
namespace SelectiveLookup.ActiveMask
open Finset Real
open scoped Classical
noncomputable section

variable {b B d f : ℕ}

private lemma avg_prod {U V : Type} [Fintype U] [Fintype V] (F : U × V → ℝ) :
    (Finset.expect univ F) = Finset.expect univ fun u => Finset.expect univ fun v => F (u,v) := by
  simp only [expect_eq_sum_div_card,card_univ,Fintype.card_prod,Fintype.sum_prod_type,
    Nat.cast_mul,← Finset.sum_div]
  ring

private def exchange (A : Fin B → Bool) :
    Addr b B × LookupInput b (active A).card ≃ Addr b B × LookupInput b (active A).card :=
  let e := fun p : Addr b B × LookupInput b (active A).card =>
    (fill A p.1 p.2.2,p.2.1,fun i => p.1 (index A i).val)
  have hinv : Function.Involutive e := by
    rintro ⟨X,g,z⟩
    change (fill A (fill A X z) (fun i => X (index A i).val),g,
      fun i => fill A X z (index A i).val) = (X,g,z)
    refine Prod.ext ?_ (Prod.ext rfl (funext (fill_index A X z)))
    change fill A (fill A X z) (fun i => X (index A i).val) = X
    funext i; by_cases h : i ∈ active A <;> simp [fill,h]
  ⟨e,e,hinv,hinv⟩

theorem slice (A : Fin B → Bool) (F : LookupInput b B → ℝ) :
    (Finset.expect univ F) = Finset.expect univ fun X : Addr b B =>
      Finset.expect univ fun x : LookupInput b (active A).card => F (x.1,fill A X x.2) := by
  let G := fun p : Addr b B × LookupInput b (active A).card => F (p.2.1,p.1)
  have he : (Finset.expect univ G) = Finset.expect univ (G ∘ exchange A) := by
    rw [expect_eq_sum_div_card,expect_eq_sum_div_card]
    exact congrArg (fun x : ℝ => x / _) ((exchange A).sum_comp G).symm
  rw [avg_prod,avg_prod (G ∘ exchange A)] at he
  apply Eq.trans _ he
  rw [avg_prod F]
  change _ = Finset.expect univ fun X : Addr b B =>
    Finset.expect univ fun x : LookupInput b (active A).card => F (x.1,X)
  have inner (X : Addr b B) :
      (Finset.expect univ fun x : LookupInput b (active A).card => F (x.1,X)) =
        Finset.expect univ fun g => F (g,X) := by
    rw [avg_prod]; simp
  simp only [inner]
  rw [Finset.expect_comm]

theorem average (F : Input b B → ℝ) :
    (Finset.expect univ F) = Finset.expect univ fun A : Fin B → Bool =>
      Finset.expect univ fun X : Addr b B =>
        Finset.expect univ fun x : LookupInput b (active A).card => F (A,x.1,fill A X x.2) := by
  rw [avg_prod]
  exact congrArg (Finset.expect univ) (funext fun A => slice A (fun x => F (A,x)))

theorem target_abs (x : Input b B) : |target x| = 1 := by
  have h (u v : Bool) : |if u then tableSign v else 1| = 1 := by
    cases u <;> cases v <;> simp [tableSign]
  rw [target,abs_prod]; simp [h]

private theorem character_nonneg {I U : Type} [Fintype I] [Fintype U] (z : I → U) :
    ∀ D : Fintype (U → Bool), 0 ≤ ∑ g ∈ @Finset.univ _ D, ∏ i, tableSign (g (z i)) := by
  have h : 0 ≤ ∑ g : U → Bool, ∏ i, tableSign (g (z i)) := by
    rw [tableSign_sum z]
    split <;> positivity
  let expected : Fintype (U → Bool) := inferInstance
  intro D
  rw [Subsingleton.elim D expected]
  exact h

/-- On the empty mask the empty product contributes one. For every other
mask and each fixed address tuple the table character sum is nonnegative. -/
theorem positive_predictor (b B : ℕ) :
    (1 : ℝ) / 2 ^ B ≤ Finset.expect univ (target (b := b) (B := B)) := by
  rw [average]
  let zero : Fin B → Bool := fun _ => false
  have hzero : (Finset.expect univ fun A => if A = zero then (1 : ℝ) else 0) = 1 / 2 ^ B := by
    simp [expect_eq_sum_div_card]
  rw [← hzero]
  refine expect_le_expect fun A _ => le_expect univ_nonempty fun X _ => ?_
  by_cases ha : A = zero
  · subst A; simp [target,zero]
  rw [ite_eq_right ha]
  simp only [target_fill]
  rw [avg_prod,Finset.expect_comm]
  refine le_expect univ_nonempty fun z _ => ?_
  rw [expect_eq_sum_div_card]
  exact div_nonneg (character_nonneg z _) (Nat.cast_nonneg _)

namespace Masked
variable (C : Masked b B d f)

theorem corr_le_avg : C.corr ≤ Finset.expect univ fun A : Fin B → Bool =>
    Finset.expect univ fun X : Addr b B => (C.restrict A X).corr := by
  rw [Masked.corr,average]
  apply (abs_expect_le _ _).trans
  refine expect_le_expect fun A _ => (abs_expect_le _ _).trans ?_
  refine expect_le_expect fun X _ => ?_
  simp only [Arity.Mixed.corr,C.restrict_eval,target_fill,le_refl]

private theorem corr_le_one {k : ℕ} (D : Arity.Mixed b k d f) : D.corr ≤ 1 := by
  unfold Arity.Mixed.corr
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun x _ => ?_)
  have h (t : Bool) : |tableSign t| = 1 := by cases t <;> simp [tableSign]
  rw [abs_mul,abs_prod]; simp [h]

theorem corr_le {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ A : Fin B → Bool, (B : ℝ) / 4 ≤ (active A).card →
      ∀ X : Addr b B, (C.restrict A X).corr ≤ r) :
    C.corr ≤ Real.exp (-(B : ℝ) / 20) + r := by
  apply C.corr_le_avg.trans
  apply le_trans _ (add_le_add (tail B) (le_refl r))
  have he : (Finset.expect univ fun A : Fin B → Bool => bad A + r) =
      (Finset.expect univ fun A : Fin B → Bool => bad A) + r := by
    rw [Finset.expect_add_distrib]; simp
  rw [← he]
  refine expect_le_expect fun A _ => expect_le univ_nonempty fun X _ => ?_
  unfold bad
  split
  · exact (corr_le_one _).trans (le_add_of_nonneg_right hr)
  · rename_i hA; rw [zero_add]; exact h A (le_of_not_gt hA) X

end Masked

/-- The obstruction to the stronger exponential estimate is realized by a
valid deterministic circuit, not merely an arbitrary sign function. -/
def positive (b B d f : ℕ) : Masked b B d f where
  shape := ⟨fun _ => 1,fun _ => ⟨true,[]⟩,fun _ _ => ⟨[],.threshold (fun _ => 0) 1⟩⟩
  bottom _ := .ordinary false []

theorem positive_spec (b B d f q : ℕ) (hd : 2 ≤ d) :
    (positive b B d f).shape.WF ∧ (positive b B d f).shape.GroupOrderLe q ∧
    (positive b B d f).shape.wires = 0 ∧ (positive b B d f).shape.outputCost = 0 ∧
    (∀ x, (positive b B d f).eval x = false) ∧
    (1 : ℝ) / 2 ^ B ≤ (positive b B d f).corr := by
  have he (x : Input b B) : (positive b B d f).eval x = false := by
    cases d with
    | zero => omega
    | succ j =>
      have hj : j ≠ 0 := by omega
      rw [Masked.eval,Masked.vals]
      simp [hj,positive,UpperGate.val,Rule.val]
  refine ⟨⟨hd,rfl,?_⟩,?_,?_,rfl,he,?_⟩
  · simp [positive]
  · intro _ _ _ _ _; trivial
  · simp [positive,Circuit.wires,Circuit.outWires]
  · simp only [Masked.corr,he,show tableSign false = 1 by rfl,one_mul]
    exact (positive_predictor b B).trans (le_abs_self _)
end
end SelectiveLookup.ActiveMask
