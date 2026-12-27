module

public import WRank

@[expose] public section

/-! Degree-preserving simulation of static certificates, and the elementary
closure rules shared by static and dynamic derivations. -/
namespace WeakRank
open MvPolynomial Finset
noncomputable section
variable {K : Type*} [Field K] {m r D : ℕ} {A : Matrix (Fin m) (Fin m) K}
  {p q : Poly K m r}

theorem PC.mono (hp : PC A r D p) {D' : ℕ} (h : D ≤ D') : PC A r D' p := by
  induction hp with
  | ax i j ha => exact .ax i j (ha.trans h)
  | zero => exact .zero
  | add _ _ ih iq => exact .add ih iq
  | smul c _ ih => exact .smul c ih
  | mulX v _ hd ih => exact .mulX v ih (hd.trans_le h)

theorem PC.sum_mem {ι : Type*} (S : Finset ι) (f : ι → Poly K m r)
    (hf : ∀ i ∈ S, PC A r D (f i)) : PC A r D (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [sum_empty]; exact .zero
  | @insert i S hi ih =>
    rw [sum_insert hi]
    exact .add (hf i (mem_insert_self _ _)) (ih fun j hj => hf j (mem_insert_of_mem hj))

private theorem pc_monomial (i j : Fin m) (e : Var m r →₀ ℕ) (c : K)
    (h : ((monomial e c : Poly K m r) * eqn A r i j).totalDegree ≤ D) :
    PC A r D (monomial e c * eqn A r i j) := by
  let f := eqn A r i j
  revert h
  apply induction_on_monomial (motive := fun p : Poly K m r =>
    (p * f).totalDegree ≤ D → PC A r D (p * f))
  · intro a ha
    by_cases hz : C a * f = 0
    · rw [hz]; exact .zero
    obtain ⟨hc,hf⟩ := mul_ne_zero_iff.mp hz
    rw [totalDegree_mul_of_isDomain hc hf,totalDegree_C,zero_add] at ha
    rw [← MvPolynomial.smul_eq_C_mul]
    exact .smul a (.ax i j ha)
  · intro u v ih hv
    rw [mul_comm u, mul_assoc] at hv ⊢
    by_cases hz : u * f = 0
    · rw [hz,mul_zero]; exact .zero
    rw [totalDegree_mul_of_isDomain (X_ne_zero v) hz,totalDegree_X] at hv
    exact .mulX v (ih (by omega)) (by omega)

theorem NS.toPC (h : NS A r D p) : PC A r D p := by
  obtain ⟨u,hu,rfl⟩ := h
  apply PC.sum_mem
  intro a _
  have hd := hu a
  by_cases hf : eqn A r a.1 a.2 = 0
  · rw [hf,mul_zero]; exact .zero
  rw [as_sum (u a),sum_mul]
  apply PC.sum_mem
  intro e he
  have hn : u a ≠ 0 := by intro hz; simp [hz] at he
  rw [totalDegree_mul_of_isDomain hn hf] at hd
  apply pc_monomial
  exact (totalDegree_mul _ _).trans ((Nat.add_le_add_right
    ((totalDegree_monomial_le _ _).trans (le_totalDegree he)) _).trans hd)

theorem NS.ax (i j : Fin m) (hd : (eqn A r i j).totalDegree ≤ D) :
    NS A r D (eqn A r i j) := by
  refine ⟨fun a => if a = (i,j) then 1 else 0,?_,?_⟩
  · intro a
    by_cases h : a = (i,j)
    · subst a; simpa using hd
    · simp [h]
  · simp [ite_mul]

theorem NS.zero (A : Matrix (Fin m) (Fin m) K) (r D : ℕ) : NS A r D 0 :=
  ⟨fun _ => 0,by simp,by simp⟩

theorem NS.add (hp : NS A r D p) (hq : NS A r D q) : NS A r D (p + q) := by
  obtain ⟨u,hu,rfl⟩ := hp
  obtain ⟨v,hv,rfl⟩ := hq
  refine ⟨fun a => u a + v a,?_,by simp only [add_mul,sum_add_distrib]⟩
  intro a
  rw [add_mul]
  exact (totalDegree_add _ _).trans (max_le (hu a) (hv a))

theorem NS.smul (c : K) (hp : NS A r D p) : NS A r D (c • p) := by
  obtain ⟨u,hu,rfl⟩ := hp
  refine ⟨fun a => c • u a,?_,by simp only [smul_mul_assoc,smul_sum]⟩
  intro a
  rw [smul_mul_assoc]
  exact (totalDegree_smul_le _ _).trans (hu a)

theorem NS.mulX (v : Var m r) (hp : NS A r D p) : NS A r (D+1) (X v * p) := by
  obtain ⟨u,hu,rfl⟩ := hp
  refine ⟨fun a => X v * u a,?_,by simp only [mul_assoc,mul_sum]⟩
  intro a
  rw [mul_assoc]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_X,add_comm]
  exact Nat.add_le_add_right (hu a) _

end
end WeakRank
