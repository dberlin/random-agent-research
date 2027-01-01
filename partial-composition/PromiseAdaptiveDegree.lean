module

public import PromiseAdaptiveGraded

@[expose] public section
noncomputable section
namespace PartialComposition.Adaptive
open Finset
open scoped Classical

open Polynomial
variable {J Ω : Type} {x : J → Ω → ℝ} {p q : Ω → ℂ[X]} {k m a b : ℕ}

lemma increment_order {u : Ω → ℝ} (d : Deg x a u) (low : a+a ≤ m) (n : ℕ) :
    Graded x k m 0 (fun z => increment (u z) n) := by
  induction n with
  | zero => simp only [increment]; exact Graded.zero
  | succ n ih =>
    have h : Deg x m (fun z => 1-u z^2) := by
      simp only [sq]
      exact (Deg.constant 1).sub ((d.mul d).mono low)
    have b := Graded.one.add ih
    have r := ((Graded.shift h).mul (b.mul b)).sub (ih.mul ih)
    simpa only [increment,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using
      r.scale (Deg.const (1/2))

lemma wire_order {u : Ω → ℝ} (v : Ω → Bool) (d : Deg x a u) (low : a+a ≤ m) :
    Graded x k m a (fun z => wire (u z) (v z) k) := by
  have b := (Graded.one.add (increment_order (k:=k) d low (k+1))).scale d
  intro i hi
  obtain ⟨f,t,e⟩ := b i hi
  refine ⟨f,t,fun z => ?_⟩
  have ne : i ≠ k+1 := by omega
  change (wire (u z) (v z) k).coeff i = (f z:ℂ)
  rw [wire,coeff_add,coeff_C_mul_X_pow,ite_eq_right ne,add_zero]
  exact e z

variable {I : Type}

def localProduct (u : I → Ω → ℝ) (v : I → Ω → Bool) (k : ℕ) (s : Finset I) (z : Ω) :=
  ∏ i ∈ s, wire (u i z) (v i z) k

def term (u : I → Ω → ℝ) (v : I → Ω → Bool) (k : ℕ) (s : Finset I) (z : Ω) :=
  (Disk.partialSum (k+1) (localProduct u v k s z)).re

lemma product_order (u : I → Ω → ℝ) (v : I → Ω → Bool) (s : Finset I) (b : I → ℕ)
    (d : ∀ i ∈ s, Deg x (b i) (u i)) (low : ∀ i ∈ s, b i+b i ≤ m) :
    Graded x k m (∑ i ∈ s,b i) (localProduct u v k s) := by
  induction s using Finset.induction_on with
  | empty =>
    have e : localProduct u v k ∅ = fun _ => 1 := by funext z; rw [localProduct,prod_empty]
    rw [sum_empty,e]
    exact Graded.one
  | @insert i s hi ih =>
    have a := wire_order (k:=k) (v i) (d i (mem_insert_self ..)) (low i (mem_insert_self ..))
    have c := ih (fun j hj => d j (mem_insert_of_mem hj)) (fun j hj => low j (mem_insert_of_mem hj))
    have e : localProduct u v k (insert i s) = fun z => wire (u i z) (v i z) k * localProduct u v k s z := by
      funext z
      simp only [localProduct,prod_insert hi]
    rw [sum_insert hi,e]
    exact a.mul c

theorem term_degree (u : I → Ω → ℝ) (v : I → Ω → Bool) (s : Finset I) (b : I → ℕ)
    (d : ∀ i ∈ s, Deg x (b i) (u i)) (low : ∀ i ∈ s, b i+b i ≤ m) :
    Deg x ((∑ i ∈ s,b i)+k*m) (term u v k s) :=
  (product_order u v s b d low).cut

end PartialComposition.Adaptive
