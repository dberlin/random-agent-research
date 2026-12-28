module

public import PowerAlignMember
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.BigOperators.Field

/-! A finite average across unrelated product bases. At each step align
only two systems of flags. Every demand is preserved separately. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power
open Classical Module Finset TwoFlags Filter Topology

variable {I F R : Type*} [Fintype I] [Field F] {X : I → Type*} [∀ i, Fintype (X i)]
  {s t : ℝ} {ρ : I → ℝ} {a b : ∀ i, Basis (X i) F (X i → F)}
  {T : R → (∀ i, X i) → F} {w v : ∀ i, X i → ℝ}

private theorem merge (hs : 1 < s) (hr : ∀ i, 0 < ρ i) (hw : 0 ≤ w) (hv : 0 ≤ v)
    (d e : R → ℝ) (hwc : ∀ j, Covers a (T j) w (d j)) (hvc : ∀ j, Covers b (T j) v (e j))
    (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (sum : p+q = 1) :
    ∃ (c : ∀ i, Basis (X i) F (X i → F)) (z : ∀ i, X i → ℝ), 0 ≤ z ∧
      (∀ j, Covers c (T j) z (p*d j+q*e j)) ∧
      pathEnergy s ρ z ≤ p*pathEnergy s ρ w + q*pathEnergy s ρ v := by
  choose c u y hu hy using fun i => exists_common_transport (a i) (a i) (w i) (b i) (v i)
  let z := fun i j => p*u i j + q*y i j
  have nn : 0 ≤ z := fun i j => add_nonneg (mul_nonneg hp ((hu i).nonneg j)) (mul_nonneg hq ((hy i).nonneg j))
  refine ⟨c,z,nn,fun j => ⟨nn,fun k hk => ?_⟩,?_⟩
  · unfold z
    rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (((hwc j).changeBasis hu).2 k hk) hp)
      (mul_le_mul_of_nonneg_left (((hvc j).changeBasis hy).2 k hk) hq)
  · have sp : 0 < s := by linarith
    rw [← change_energy sp ρ hw hu,← change_energy sp ρ hv hy]
    unfold pathEnergy
    simp_rw [Finset.mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    have h : (z i j)^s ≤ p*(u i j)^s + q*(y i j)^s :=
      (convexOn_rpow hs.le).2 ((hu i).nonneg j) ((hy i).nonneg j) hp hq sum
    exact (mul_le_mul_of_nonneg_left h (hr i).le).trans_eq (by ring)

/-- The directions indexed by A may be in unrelated bases, and need not
be simultaneously splittable. The empty partial average has zero demand. -/
theorem average_covers {A : Type*} (hs : 1 < s) (hr : ∀ i, 0 < ρ i)
    (a : A → ∀ i, Basis (X i) F (X i → F)) (u : A → ∀ i, X i → ℝ)
    (d : A → R → ℝ) (nn : ∀ r, 0 ≤ u r) (hc : ∀ r j, Covers (a r) (T j) (u r) (d r j))
    (S : Finset A) :
    ∃ (c : ∀ i, Basis (X i) F (X i → F)) (z : ∀ i, X i → ℝ), 0 ≤ z ∧
      (∀ j, Covers c (T j) z ((∑ r ∈ S, d r j)/(S.card : ℝ))) ∧
      S.card*pathEnergy s ρ z ≤ ∑ r ∈ S, pathEnergy s ρ (u r) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun i => Pi.basisFun F (X i),0,le_rfl,fun j => ⟨le_rfl,fun e _ => ?_⟩,?_⟩ <;> simp
  | @insert r S ne ih =>
    obtain ⟨b,v,hv,cov,price⟩ := ih
    let n := (S.card : ℝ)
    have hn : 0 ≤ n := by unfold n; positivity
    have pos : 0 < n+1 := by positivity
    let p := 1/(n+1)
    let q := n/(n+1)
    obtain ⟨c,z,hz,good,cost⟩ := merge hs hr (nn r) hv (d r)
      (fun j => (∑ k ∈ S, d k j)/n) (hc r) cov p q (by unfold p; positivity)
      (by unfold q; positivity) (by unfold p q; field_simp; ring)
    refine ⟨c,z,hz,fun j => ?_,?_⟩
    · rw [sum_insert ne,card_insert_of_notMem ne,Nat.cast_add,Nat.cast_one]
      have eq : (d r j + ∑ k ∈ S, d k j)/(n+1) = p*d r j+q*((∑ k ∈ S, d k j)/n) := by
        rcases S.eq_empty_or_nonempty with rfl | nonempty
        · simp [p,q,n]
        · have nz : 0 < n := Nat.cast_pos.mpr (card_pos.mpr nonempty)
          unfold p q; field_simp
      rw [eq]
      exact good j
    · rw [sum_insert ne,card_insert_of_notMem ne,Nat.cast_add,Nat.cast_one]
      have le := mul_le_mul_of_nonneg_left cost pos.le
      have eval : (n+1)*(p*pathEnergy s ρ (u r)+q*pathEnergy s ρ v) =
          pathEnergy s ρ (u r)+n*pathEnergy s ρ v := by unfold p q; field_simp
      rw [eval] at le
      exact le.trans (add_le_add_right price _)

theorem Optimum.average_lower [Fintype R] [Nonempty R] (opt : Optimum s ρ T a w)
    (hs : 1 < s) (hr : ∀ i, 0 < ρ i) (ht : t < 1)
    (b : R → ∀ i, Basis (X i) F (X i → F)) (u : R → ∀ i, X i → ℝ)
    (hc : ∀ r j, Covers (b r) (T j) (u r) (target r j t)) :
    pathEnergy s ρ w*(1-t/(Fintype.card R : ℝ))^s ≤
      (∑ r, pathEnergy s ρ (u r))/(Fintype.card R : ℝ) := by
  let n := (Fintype.card R : ℝ)
  have hn : 1 ≤ n := by unfold n; exact_mod_cast (show 1 ≤ Fintype.card R from Fintype.card_pos)
  have np : 0 < n := by linarith
  have hp : 0 < 1-t/n := sub_pos.mpr ((div_lt_one np).mpr (ht.trans_le hn))
  obtain ⟨c,z,nn,cov,cost⟩ := average_covers hs hr b u (fun r j => target r j t)
    (fun r => (hc r r).1) hc univ
  rw [card_univ] at cost
  refine (opt.demand hp c z nn ?_).trans ((le_div_iff₀ np).mpr ((mul_comm _ _).le.trans cost))
  intro j e he
  have eq : (∑ r, target r j t)/((univ : Finset R).card : ℝ) = 1-t/n := by
    simp only [target,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,Fintype.sum_ite_eq']
    change (n-t)/n = _
    rw [sub_div,div_self np.ne']
  exact eq.symm.le.trans ((cov j).2 e he)

#check average_covers
#print axioms average_covers
#check Optimum.average_lower
#print axioms Optimum.average_lower
end SliceCore.TensorTransport.Power
