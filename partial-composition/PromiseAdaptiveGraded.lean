module

public import PromiseAdaptiveIteration

@[expose] public section
noncomputable section
namespace PartialComposition.Adaptive
open Finset
open scoped Classical

open Polynomial
variable {J Ω : Type} {x : J → Ω → ℝ} {p q : Ω → ℂ[X]} {k m a b : ℕ}

/-- The zeroth-order cost is a sum over the particular monomial. Only
the common Taylor order is billed at the largest degree in this band. -/
def Graded (x : J → Ω → ℝ) (k m a : ℕ) (p : Ω → ℂ[X]) :=
  ∀ n ≤ k, ∃ f, Deg x (a+n*m) f ∧ ∀ z, (p z).coeff n = (f z:ℂ)

lemma Graded.zero : Graded x k m 0 (fun _ => 0) := by
  intro n _
  exact ⟨_,Deg.constant 0,fun _ => by simp⟩

lemma Graded.one : Graded x k m 0 (fun _ => 1) := by
  intro n _
  by_cases e : n=0
  · exact ⟨_,Deg.constant 1,fun _ => by simp [e]⟩
  exact ⟨_,Deg.constant 0,fun _ => by rw [Polynomial.coeff_one,ite_eq_right e,Complex.ofReal_zero]⟩

lemma Graded.add (hp : Graded x k m a p) (hq : Graded x k m a q) :
    Graded x k m a (fun z => p z + q z) := by
  intro n hn
  obtain ⟨f,d,e⟩ := hp n hn
  obtain ⟨g,u,v⟩ := hq n hn
  exact ⟨_,d.add u,fun z => by rw [coeff_add,e,v,Complex.ofReal_add]⟩

lemma Graded.sub (hp : Graded x k m a p) (hq : Graded x k m a q) :
    Graded x k m a (fun z => p z - q z) := by
  intro n hn
  obtain ⟨f,d,e⟩ := hp n hn
  obtain ⟨g,u,v⟩ := hq n hn
  exact ⟨_,d.sub u,fun z => by rw [coeff_sub,e,v,Complex.ofReal_sub]⟩

lemma Graded.scale {v : Ω → ℝ} (d : Deg x b v) (hp : Graded x k m a p) :
    Graded x k m (b+a) (fun z => C (v z:ℂ) * p z) := by
  intro n hn
  obtain ⟨f,u,e⟩ := hp n hn
  rw [Nat.add_assoc]
  exact ⟨_,d.mul u,fun z => by rw [coeff_C_mul,e,Complex.ofReal_mul]⟩

lemma Graded.shift {v : Ω → ℝ} (d : Deg x m v) :
    Graded x k m 0 (fun z => C (v z:ℂ) * X) := by
  intro n hn
  by_cases e : n=1
  · subst n
    rw [zero_add,one_mul]
    exact ⟨_,d,fun z => by simp⟩
  exact ⟨_,Deg.constant 0,fun z => by rw [coeff_C_mul_X,ite_eq_right e,Complex.ofReal_zero]⟩

lemma Graded.mul (hp : Graded x k m a p) (hq : Graded x k m b q) :
    Graded x k m (a+b) (fun z => p z*q z) := by
  intro n hn
  let t (i : ℕ × ℕ) (z : Ω) := ((p z).coeff i.1*(q z).coeff i.2).re
  have h (i : ℕ × ℕ) (hi : i ∈ antidiagonal n) :
      Deg x (a+b+n*m) (t i) ∧ ∀ z, (p z).coeff i.1*(q z).coeff i.2 = (t i z:ℂ) := by
    have sum := mem_antidiagonal.mp hi
    obtain ⟨f,u,e⟩ := hp i.1 (by omega)
    obtain ⟨g,v,l⟩ := hq i.2 (by omega)
    have eq (z) : t i z = f z*g z := by
      unfold t
      rw [e,l,← Complex.ofReal_mul,Complex.ofReal_re]
    constructor
    · rw [funext eq,← sum,show a+b+(i.1+i.2)*m = (a+i.1*m)+(b+i.2*m) by ring]
      exact u.mul v
    · intro z
      rw [eq,e,l,Complex.ofReal_mul]
  refine ⟨_,Deg.sum (antidiagonal n) t (fun i hi => (h i hi).1),fun z => ?_⟩
  rw [coeff_mul,Complex.ofReal_sum]
  exact sum_congr rfl fun i hi => (h i hi).2 z

lemma Graded.cut (hp : Graded x k m a p) :
    Deg x (a+k*m) (fun z => (Disk.partialSum (k+1) (p z)).re) := by
  simp only [Disk.partialSum,Complex.re_sum]
  apply Deg.sum _ (fun i z => ((p z).coeff i).re)
  intro i hi
  have le := Nat.le_of_lt_succ (mem_range.mp hi)
  obtain ⟨f,d,e⟩ := hp i le
  simp only [e,Complex.ofReal_re]
  exact d.mono (Nat.add_le_add_left (Nat.mul_le_mul_right m le) _)

end PartialComposition.Adaptive
