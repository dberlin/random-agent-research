module

public import DenseHCWalk
public import DenseHCEligibilityGates

@[expose] public section

namespace DenseHC.Factor.Walk
open Circuit Sample Finset
open scoped Classical

variable {V : Type} [Fintype V] [Nonempty V]

/-- A trial reads a fixed list of matrix locations. The sample type is
independent of A, and the same proof supplies the actual binary gates. -/
structure Trials (V : Type) [Fintype V] (k : ℕ) where
  Ω : Type
  finite : Fintype Ω
  inhabited : Nonempty Ω
  test : DGraph V → V × V → Ω → Prop
  prob : letI := finite; ∀ A i j, mass (test A (i,j)) = odd A k i j
  gate : ∀ {X : Type} {S : Env X} {A : X → DGraph V}, Matrix S A → ∀ i j t,
    ∃ T, Spent S T (2*k) ∧ Wire T (fun x => test (A x) (i,j) t)

theorem trials (k : ℕ) : Nonempty (Trials V k) := by
  induction k with
  | zero =>
    refine ⟨⟨Unit,inferInstance,inferInstance,fun A z _ => A z.1 z.2,?_,?_⟩⟩
    · intro A i j
      exact mean_const (A := Unit) _
    · intro X S A g i j _
      exact ⟨S,Spent.same S,g i j⟩
  | succ k ih =>
    obtain ⟨t⟩ := ih
    let _ := t.finite
    let _ := t.inhabited
    let test := fun (A : DGraph V) (z : V × V) (a : V × V × t.Ω) =>
      t.test A (z.1,a.2.1) a.2.2 ∧ A a.1 a.2.1 ∧ A a.1 z.2
    refine ⟨⟨V × V × t.Ω,inferInstance,inferInstance,test,?_,?_⟩⟩
    · intro A i j
      have ind_and (P Q : Prop) : ind (P ∧ Q) = ind Q * ind P := by
        by_cases h : Q <;> simp [h,ind]
      change mean (fun a : V × V × t.Ω =>
        ind (t.test A (i,a.2.1) a.2.2 ∧ A a.1 a.2.1 ∧ A a.1 j)) = _
      rw [mean_prod,odd,extend]
      apply congrArg mean
      funext w
      rw [mean_prod,extend,mul_comm,← mean_mul]
      apply congrArg mean
      funext v
      have h := t.prob A i v
      change mean (fun a => ind (t.test A (i,v) a)) = _ at h
      simp_rw [ind_and,mean_mul,h,flip]
      ring
    · intro X S A g i j a
      obtain ⟨T,u,b⟩ := t.gate g i a.2.1 a.2.2
      obtain ⟨U,h,c⟩ := conj ((g a.1 a.2.1).save u) ((g a.1 j).save u)
      obtain ⟨W,w,out⟩ := conj (b.save h) c
      exact ⟨W,(u.thenPay h).join w (by omega),out⟩

variable {k r : ℕ}

noncomputable def estimate (t : Trials V k) (tapes : V × V → Fin r → t.Ω) (A : DGraph V) : Flow V :=
  fun i j => mass fun a => t.test A (i,j) (tapes (i,j) a)

theorem simultaneous {ε δ : ℝ} (ep : 0 < ε) (dp : 0 < δ) :
    ∃ r : ℕ, 0 < r ∧ ∀ (V : Type) [Fintype V] {k : ℕ} (t : Trials V k),
      ∃ tapes : V × V → Fin r → t.Ω, ∀ A : DGraph V,
        Approx.entries (fun i j => ε ≤ |estimate t tapes A i j - odd A k i j|) ≤
          δ * (Nat.card V : ℝ) ^ 2 := by
  obtain ⟨m,h,all⟩ := fixed ep dp 1
  refine ⟨m,h,?_⟩
  intro U _ q t
  let _ := t.finite
  let _ := t.inhabited
  have width : Nat.card (U × U → Bool) ≤ 2 ^ (1 * Nat.card (U × U)) := by
    simp [Nat.card_eq_fintype_card]
  obtain ⟨tapes,ok⟩ := all _ _ _ width (fun x => t.test (graphOf x))
  refine ⟨tapes,fun A => ?_⟩
  let x := fun z : U × U => decide (A z.1 z.2)
  have eq : graphOf x = A := by funext i j; simp [graphOf,x]
  have bound := ok x
  rw [eq,Nat.card_prod,Nat.cast_mul,← pow_two] at bound
  rw [Approx.entries_pair]
  have same (z : U × U) : mass (t.test A z) = odd A q z.1 z.2 := t.prob A z.1 z.2
  simp_rw [same] at bound
  exact bound

omit [Nonempty V] in
theorem estimate_wire {X : Type} {S : Env X} {A : X → DGraph V} (t : Trials V k)
    (tapes : V × V → Fin r → t.Ω) (ready : Ready S) (g : Matrix S A) (ht : 0 < r) (b : ℝ) :
    ∃ T, Spent S T ((r * (2*k) + (24*r + 14)) * Fintype.card V ^ 2) ∧
      Matrix T (fun x i j => b ≤ estimate t tapes (A x) i j) := by
  rw [mul_comm _ (_ ^ 2)]
  apply matrix
  intro U n e i j
  let P := fun x a => t.test (A x) (i,j) (tapes (i,j) a)
  obtain ⟨W,w,bits⟩ := wires (S := U) (fun a x => P x a) (2*k) (fun f a =>
    t.gate (g.save (e.thenPay f)) i j (tapes (i,j) a))
  obtain ⟨D,d,h⟩ := threshold_size (ready.save (e.thenPay w)) P bits (b * Nat.card (Fin r))
  rw [Fintype.card_fin] at w d
  let _ : NeZero r := ⟨ht.ne'⟩
  refine ⟨D,w.thenPay d,h.eq ?_⟩
  intro x
  simp only [P,estimate,mass_eq,le_div_iff₀ (denominator (Fin r))]

end DenseHC.Factor.Walk
