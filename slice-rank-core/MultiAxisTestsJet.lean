module

public import TangentTest
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace SliceCore.Block.MultiAxis
open Classical Polynomial Finset

variable {F I N : Type} [Field F]

/-- First-order data of a univariate polynomial curve, including a polynomial
remainder. No factorial denominators or assumptions on characteristic. -/
def Jet (f : F → F) (a v : F) : Prop :=
  ∃ q : Polynomial F, q.eval 0 = v ∧ ∀ t, f t = a + t * q.eval t

namespace Jet
variable {a b u v : F} {f g : F → F}

theorem affine (a v : F) : Jet (fun t => a + t * v) a v :=
  ⟨C v, by simp, by simp⟩

theorem const (a : F) : Jet (fun _ => a) a 0 := ⟨0, by simp, by simp⟩

theorem add (p : Jet f a u) (q : Jet g b v) : Jet (fun t => f t + g t) (a+b) (u+v) := by
  obtain ⟨r,hr,er⟩ := p
  obtain ⟨s,hs,es⟩ := q
  refine ⟨r+s, by simp [hr,hs], fun t => ?_⟩
  simp only [er,es,eval_add]; ring

theorem mul (p : Jet f a u) (q : Jet g b v) : Jet (fun t => f t * g t) (a*b) (u*b+a*v) := by
  obtain ⟨r,hr,er⟩ := p
  obtain ⟨s,hs,es⟩ := q
  refine ⟨r*C b+C a*s+X*r*s, by simp [hr,hs], fun t => ?_⟩
  simp only [er,es,eval_add,eval_mul,eval_C,eval_X]; ring

theorem sum {f : I → F → F} {a v : I → F} (s : Finset I) (h : ∀ i, Jet (f i) (a i) (v i)) :
    Jet (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, a i) (∑ i ∈ s, v i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (const (0 : F))
  | @insert i s hi ih => simp only [sum_insert hi]; exact (h i).add ih

theorem prod {f : I → F → F} {a v : I → F} (s : Finset I) (h : ∀ i, Jet (f i) (a i) (v i)) :
    Jet (fun t => ∏ i ∈ s, f i t) (∏ i ∈ s, a i)
      (∑ i ∈ s, v i * ∏ j ∈ s.erase i, a j) := by
  induction s using Finset.induction_on with
  | empty => simpa using (const (1 : F))
  | @insert i s hi ih =>
    simp only [prod_insert hi, sum_insert hi, erase_insert hi]
    have e : (∑ k ∈ s, v k * ∏ j ∈ (insert i s).erase k, a j) =
        a i * ∑ k ∈ s, v k * ∏ j ∈ s.erase k, a j := by
      rw [mul_sum]
      refine sum_congr rfl fun k hk => ?_
      have ne : i ≠ k := fun e => hi (e.symm ▸ hk)
      rw [erase_insert_of_ne ne, prod_insert (notMem_mono (erase_subset _ _) hi), mul_left_comm]
    rw [e]
    exact (h i).mul ih

end Jet

private theorem specialize (p : MvPolynomial N F) (a : N → F) (v : N → Polynomial F) :
    ∃ q : Polynomial (Polynomial F), ∀ s t : F, (q.map (evalRingHom s)).eval t =
      MvPolynomial.eval (fun i => a i + t * (v i).eval s) p := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨C (C c), fun _ _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨r,hr⟩ := hp
    obtain ⟨s,hs⟩ := hq
    exact ⟨r+s, fun _ _ => by simp [hr,hs]⟩
  | mul_X p i hp =>
    obtain ⟨r,hr⟩ := hp
    refine ⟨r * (C (C (a i)) + X * C (v i)), fun _ _ => ?_⟩
    simp [hr]
    exact Or.inl (mul_comm _ _)

private theorem diagonal (q : Polynomial (Polynomial F)) (t : F) :
    (q.eval X).eval t = (q.map (evalRingHom t)).eval t := by
  simpa using (eval_map_apply (p := q) (evalRingHom t) X).symm

/-- The lowest homogeneous term argument for arbitrary-degree curves. -/
theorem jet_density [Infinite F] (p : MvPolynomial N F) (a : N → F)
    (curves : ∀ v : N → F, ∃ f : F → N → F, (∀ i, Jet (fun t => f t i) (a i) (v i)) ∧
      ∀ t, MvPolynomial.eval (f t) p = 0) : p = 0 := by
  have van (k : ℕ) : ∀ (v : N → F) (r : Polynomial F),
      (∀ t, r.eval t = MvPolynomial.eval (fun i => a i + t * v i) p) → r.coeff k = 0 := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro v r hr
      obtain ⟨f,hf,zero⟩ := curves v
      choose u hu eq using hf
      obtain ⟨q,hq⟩ := specialize p a u
      have line : r = q.map (evalRingHom 0) := by
        apply Polynomial.funext
        intro t
        rw [hr,hq]; simp_rw [hu]
      have div : X ^ k ∣ q := by
        apply X_pow_dvd_iff.mpr
        intro d hd
        apply Polynomial.funext
        intro s
        have e := ih d hd _ _ (hq s)
        rw [coeff_map] at e
        simpa using e
      have diag : q.eval X = 0 := by
        apply Polynomial.funext
        intro t
        rw [diagonal, hq, ← show f t = _ from funext fun i => eq i t, zero, eval_zero]
      obtain ⟨b,hb⟩ := div
      rw [hb, eval_mul, eval_pow, eval_X] at diag
      have z := (mul_eq_zero.mp diag).resolve_left (pow_ne_zero _ X_ne_zero)
      have c := diagonal b 0
      rw [z, eval_zero, ← coeff_zero_eq_eval_zero] at c
      rw [line, hb, Polynomial.map_mul, Polynomial.map_pow, map_X, coeff_X_pow_mul']
      simpa using c.symm
  apply MvPolynomial.funext
  intro x
  obtain ⟨q,hq⟩ := specialize p a (fun i => C (x i - a i))
  let r := q.map (evalRingHom 0)
  have line (t : F) : r.eval t = MvPolynomial.eval (fun i => a i + t * (x i - a i)) p := by
    unfold r; rw [hq]; simp
  have z : r = 0 := by
    ext k
    rw [van k _ _ line, coeff_zero]
  simpa [z] using (line 1).symm

#check Jet.prod
#print axioms Jet.prod
#check jet_density
#print axioms jet_density
end SliceCore.Block.MultiAxis
