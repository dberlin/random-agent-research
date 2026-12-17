import LinearRepair
import RepairQuadratic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval

/-! The headline statements with ordinary total degree, cardinalities and
assignments on a set of shattered coordinates. No multilinearity assumption
on the input polynomials is needed. -/
noncomputable section
namespace Repair
open Finset MvPolynomial
open scoped Classical
variable {n m d : ℕ}

private theorem increase {f : (Fin n → 𝔽) → 𝔽} (h : Deg d f) : Deg (d+1) f := by
  intro a
  change Deg d (fun x => f (x+a) - f x)
  simpa only [add_comm a] using (h.shift a).sub h

private theorem powers (i : Fin n) (k : ℕ) : Deg k (fun x : Fin n → 𝔽 => x i ^ k) := by
  induction k with
  | zero => simpa using (deg_const (V := Fin n → 𝔽) 0 (1 : 𝔽))
  | succ k ih =>
    have hx := deg_linear (LinearMap.proj i : (Fin n → 𝔽) →ₗ[𝔽] 𝔽)
    simp only [pow_succ]
    exact ih.mul hx

private theorem monomial_degree (e : Fin n →₀ ℕ) (a : 𝔽) :
    Deg (e.sum fun _ k => k) (fun x => eval x (monomial e a)) := by
  have prod (S : Finset (Fin n)) : Deg (∑ i ∈ S, e i)
      (fun x : Fin n → 𝔽 => ∏ i ∈ S, x i ^ e i) := by
    induction S using Finset.induction_on with
    | empty => simpa using (deg_const (V := Fin n → 𝔽) 0 (1 : 𝔽))
    | @insert i S hi ih =>
      simp only [sum_insert hi,prod_insert hi]
      exact (powers i (e i)).mul ih
  simpa only [eval_monomial,Finsupp.sum,Finsupp.prod,zero_add] using
    (deg_const (V := Fin n → 𝔽) 0 a).mul (prod e.support)

theorem eval_degree (f : MvPolynomial (Fin n) 𝔽) (h : f.totalDegree ≤ d) :
    Deg d (fun x => eval x f) := by
  have g (S : Finset (Fin n →₀ ℕ)) (hs : S ⊆ f.support) :
      Deg d (fun x => ∑ e ∈ S, eval x (monomial e (f.coeff e))) := by
    induction S using Finset.induction_on with
    | empty => simpa using (deg_const (V := Fin n → 𝔽) d (0 : 𝔽))
    | @insert e S he ih =>
      have le := (le_totalDegree (hs (mem_insert_self e S))).trans h
      have mon : Deg d (fun x => eval x (monomial e (f.coeff e))) := by
        clear h ih
        induction d, le using Nat.le_induction with
        | base => exact monomial_degree e _
        | succ _ _ hyp => exact increase hyp
      simp only [sum_insert he]
      exact mon.add (ih (insert_subset_iff.mp hs).2)
  conv => arg 2; ext x; rw [f.as_sum, map_sum]
  exact g _ Subset.rfl

/-- Interpolate after setting the coordinates outside `S` to zero. The
coefficient of the new variable is the corresponding first difference. -/
private theorem on_support (S : Finset (Fin n)) (f : (Fin n → 𝔽) → 𝔽)
    (h : Deg d f) : ∃ P : MvPolynomial (Fin n) 𝔽, P.totalDegree ≤ d ∧
      ∀ x, eval x P = f (fun i => if i ∈ S then x i else 0) := by
  induction S using Finset.induction_on generalizing d f with
  | empty => exact ⟨C (f 0), by simp, fun x => by simp [Pi.zero_def]⟩
  | @insert i S hi ih =>
    cases d with
    | zero =>
      refine ⟨C (f 0),by simp,fun x => ?_⟩
      rw [eval_C]
      exact h _ _
    | succ k =>
      let v : Fin n → 𝔽 := fun j => if j = i then 1 else 0
      obtain ⟨P,hP,eP⟩ := ih f h
      obtain ⟨Q,hQ,eQ⟩ := ih (diff f v) (h v)
      refine ⟨P + X i * Q,(totalDegree_add _ _).trans (max_le hP ?_),?_⟩
      · apply (totalDegree_mul _ _).trans
        rw [totalDegree_X]
        omega
      intro x
      rw [map_add,map_mul,eval_X,eP,eQ]
      let y : Fin n → 𝔽 := fun j => if j ∈ S then x j else 0
      have split : (fun j => if j ∈ insert i S then x j else 0) = y + x i • v := by
        funext j
        by_cases hj : j = i
        · subst j; simp [y,v,hi]
        · simp [y,v,hj]
      rw [split]
      change f y + x i * (f (y + v) - f y) = f (y + x i • v)
      rcases (show ∀ z : 𝔽, z = 0 ∨ z = 1 by decide) (x i) with hx | hx <;> simp [hx]

theorem degree_iff_polynomial (f : (Fin n → 𝔽) → 𝔽) :
    Deg d f ↔ ∃ P : MvPolynomial (Fin n) 𝔽, P.totalDegree ≤ d ∧ ∀ x, eval x P = f x := by
  constructor
  · intro h
    obtain ⟨P,hP,eP⟩ := on_support univ f h
    exact ⟨P,hP,by simpa using eP⟩
  · rintro ⟨P,hP,eP⟩
    rw [← funext eP]
    exact eval_degree P hP

theorem vector_degree {F : (Fin n → 𝔽) → Fin m → 𝔽}
    (h : ∀ i, Deg d (fun x => F x i)) : Deg d F := by
  induction d generalizing F with
  | zero => exact fun x y => funext fun i => h i x y
  | succ d ih =>
    intro a
    exact ih (fun i => h i a)

abbrev System (n m : ℕ) := Fin m → MvPolynomial (Fin n) 𝔽

def zeros (P : System n m) := univ.filter fun x : Fin n → 𝔽 => ∀ i, eval x (P i) = 0

def Shatters (Z : Finset (Fin n → 𝔽)) (J : Finset (Fin n)) : Prop :=
  ∀ x : ↥J → 𝔽, ∃ y ∈ Z, ∀ i : ↥J, y i = x i

theorem dense_card {Z : Finset (Fin n → 𝔽)} {a : ℝ}
    (h : (2:ℝ)^((n:ℝ)-a) ≤ Z.card) : Dense (fun x => x ∈ Z) a := by
  rw [Real.rpow_sub (by norm_num : (0:ℝ) < 2), Real.rpow_natCast,
    div_le_iff₀ (by positivity),mul_comm] at h
  have hm : mass (fun x => x ∈ Z) = (Z.card:ℝ) := by
    unfold mass
    rw [← sum_subset (subset_univ Z) (fun x _ hx => by simp [wt,hx])]
    exact (sum_congr rfl (fun x hx => show wt (x ∈ Z) = 1 by simp [wt,hx])).trans (by simp)
  rw [Dense,hm]
  simpa [vol,𝔽,ZMod.card] using h

private theorem of_repairs {Z : Finset (Fin n → 𝔽)} {b : ℝ}
    (h : Repairs (fun x => x ∈ Z) b) :
    ∃ J : Finset (Fin n), (n:ℝ) - b ≤ J.card ∧ Shatters Z J := by
  obtain ⟨I,hi,fix⟩ := h
  refine ⟨Iᶜ,?_,?_⟩
  · have e : (Iᶜ.card:ℝ) + I.card = n := by exact_mod_cast (by simp : Iᶜ.card + I.card = n)
    linarith
  · intro x
    obtain ⟨y,hy,he⟩ := fix (fun i => if hi : i ∈ Iᶜ then x ⟨i,hi⟩ else 0)
    exact ⟨y,hy,fun i => by rw [he i (mem_compl.mp i.property),dite_eq_left i.property]⟩

def loss (d : ℕ) : ℝ := (coeff d : ℝ) * (1 + 2 * (2:ℝ)^d)

theorem zero_eq (P : System n m) :
    (fun x => x ∈ zeros P) = (fun x => (fun i => eval x (P i)) = (0 : Fin m → 𝔽)) := by
  funext x
  simp [zeros, funext_iff]

/-- Theorem 1, including the marked-set condition on the certificate. -/
theorem marked_system (P : System n m) (h : ∀ i, (P i).totalDegree ≤ d)
    (a : ℝ) (ha : 0 ≤ a) (A : Finset (Fin n → 𝔽)) (sub : A ⊆ zeros P)
    (hd : (2:ℝ)^((n:ℝ)-a) ≤ A.card) :
    ∃ (k : ℕ) (p : (Fin n → 𝔽) → 𝔽), (k:ℝ) ≤ loss d * a ∧ Deg k p ∧
      (∃ x ∈ A, p x ≠ 0) ∧ ∀ x, p x ≠ 0 → x ∈ zeros P := by
  have eq := congrFun (zero_eq P)
  have hF := vector_degree (F := fun x i => eval x (P i)) (fun i => eval_degree _ (h i))
  obtain ⟨k,p,hk,hp,hit,support⟩ := real_cert hF (fun x => x ∈ A) a ha
    (fun x hx => (eq x).mp (sub hx)) (dense_card hd)
  exact ⟨k,p,hk,hp,hit,fun x hx => (eq x).mpr (support x hx)⟩

theorem marked_interpolation {A Z : Finset (Fin n → 𝔽)} {b : ℝ}
    (cert : MarkedCert (fun x => x ∈ A) (fun x => x ∈ Z) b) :
    ∃ Q : MvPolynomial (Fin n) 𝔽, (Q.totalDegree:ℝ) ≤ b ∧
      (∃ x ∈ A, eval x Q ≠ 0) ∧ ∀ x, x ∉ Z → eval x Q = 0 := by
  obtain ⟨k,p,hk,hp,⟨x,hx,hn⟩,support⟩ := cert
  obtain ⟨Q,hQ,eQ⟩ := (degree_iff_polynomial p).mp hp
  refine ⟨Q,(Nat.cast_le.mpr hQ).trans hk,⟨x,hx,by rwa [eQ]⟩,?_⟩
  intro y hy
  rw [eQ]
  exact not_ne_iff.mp (mt (support y) hy)

theorem marked_polynomial (P : System n m) (h : ∀ i, (P i).totalDegree ≤ d)
    (a : ℝ) (ha : 0 ≤ a) (A : Finset (Fin n → 𝔽)) (sub : A ⊆ zeros P)
    (hd : (2:ℝ)^((n:ℝ)-a) ≤ A.card) :
    ∃ Q : MvPolynomial (Fin n) 𝔽, (Q.totalDegree:ℝ) ≤ loss d * a ∧
      (∃ x ∈ A, eval x Q ≠ 0) ∧ ∀ x, x ∉ zeros P → eval x Q = 0 :=
  marked_interpolation (marked_system P h a ha A sub hd)

/-- The loss constant depends only on total degree, not on n or m. -/
theorem polynomial_shattering (P : System n m) (h : ∀ i, (P i).totalDegree ≤ d)
    (a : ℝ) (ha : 0 ≤ a) (hd : (2:ℝ)^((n:ℝ)-a) ≤ (zeros P).card) :
    ∃ J : Finset (Fin n), (n:ℝ) - loss d * a ≤ J.card ∧ Shatters (zeros P) J := by
  have dense := dense_card hd
  apply of_repairs
  rw [zero_eq] at dense ⊢
  exact fixed_repair (vector_degree (fun i => eval_degree _ (h i))) a ha dense

/-- For systems of quadratics the loss is at most nine times the deficiency. -/
theorem quadratic_shattering (P : System n m) (h : ∀ i, (P i).totalDegree ≤ 2)
    (a : ℝ) (hd : (2:ℝ)^((n:ℝ)-a) ≤ (zeros P).card) :
    ∃ J : Finset (Fin n), (n:ℝ) - 9*a ≤ J.card ∧ Shatters (zeros P) J := by
  have dense := dense_card hd
  apply of_repairs
  rw [zero_eq] at dense ⊢
  exact quadratic_repairs _ (vector_degree (fun i => eval_degree _ (h i))) a dense

#print axioms degree_iff_polynomial
#print axioms marked_polynomial
#print axioms polynomial_shattering
#print axioms quadratic_shattering
end Repair
