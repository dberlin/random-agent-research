module

public import TotalOrDegree
public import WeightedLower

@[expose] public section
noncomputable section
namespace PartialComposition.Unbounded.TotalOr
open Finset Spectral Real
open scoped Classical
variable {n : ℕ}

def euclidean (w : Fin n → ℝ) := √(∑ i, w i ^ 2)

def atom (i : Fin n) : Cube (Fin n) := fun j => decide (i = j)

lemma atom_injective : Function.Injective (@atom n) := by
  intro i j e
  simpa [atom] using congrFun e j

lemma at_atom (w : Fin n → ℝ) (i : Fin n) :
    adjacency w (fun _ => false) (atom i) = w i := by
  rw [adjacency,sum_eq_single_of_mem i (mem_univ i)]
  · exact ite_eq_left (fun j h => by simp [atom,h.symm])
  intro j _ h
  exact ite_eq_right (fun live => by have e := live i h.symm; simp [atom] at e)

def spread (a : Fin n → ℝ) (x : Cube (Fin n)) := ∑ i, if atom i = x then a i else 0

-- The spectral theorem forms its cube over an abstract index type.
-- Use its enumeration here as well, including inside the edge sum.
local instance (m : ℕ) : DecidableEq (Fin m) := fun i j => Classical.propDecidable (i = j)

lemma push (a : Fin n → ℝ) (f : Cube (Fin n) → ℝ) :
    ∑ x, spread a x * f x = ∑ i, a i * f (atom i) := by
  simp only [spread,sum_mul]
  rw [sum_comm]
  simp [ite_mul]

lemma at_single (a : Fin n → ℝ) (i : Fin n) : spread a (atom i) = a i := by
  simp [spread,atom_injective.eq_iff]

lemma support (a : Fin n → ℝ) : Supported (problem n) true (spread a) := by
  intro x h
  apply sum_eq_zero
  intro i _
  apply ite_eq_right
  rintro rfl
  exact h (by simp only [problem,output,decide_eq_true (show ∃ j, atom i j = true from
    ⟨i,by simp [atom]⟩)])

lemma star_lower {J : Fin n → Type} [∀ i, Fintype (J i)] (g : ∀ i, Promise (Cube (J i)))
    (pos : ∀ i, 0 < bdeg (g i)) :
    euclidean (fun i => (bdeg (g i):ℝ)) ≤
      192 * 3^12 * (degree (blocks J) (composition (problem n) g) : ℝ) := by
  let w := fun i => (bdeg (g i):ℝ)
  let L := euclidean w
  have square : L^2 = ∑ i, w i^2 := sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  rcases eq_or_lt_of_le (show 0 ≤ L from sqrt_nonneg _) with h|h
  · change L ≤ _
    exact h.ge.trans (by positivity)
  let a := fun i => w i/L
  let u := fun x : Cube (Fin n) => if x = (fun _ => false) then (1:ℝ) else 0
  have neg : Supported (problem n) false u := by
    intro x bad
    exact ite_eq_right (fun e => bad (by rw [e]; simp [problem,output]))
  have hu : ∑ x, u x^2 = 1 := by simp [u,ite_pow]
  have hv : ∑ x, spread a x ^ 2 = 1 := by
    simp only [pow_two]
    rw [push a (spread a)]
    simp only [at_single,← pow_two]
    simp only [a,div_pow,← sum_div]
    rw [← square,div_self (pow_ne_zero _ h.ne')]
  have edge : edgeSum w u (spread a) = L := by
    unfold edgeSum
    rw [sum_eq_single_of_mem (fun _ => false) (mem_univ _)]
    · simp only [u,ite_true,one_mul]
      rw [push a (adjacency w (fun _ => false))]
      simp only [at_atom,a,div_mul_eq_mul_div,← pow_two]
      rw [← sum_div,← square,pow_two,mul_div_cancel_right₀ _ h.ne']
    intro x _ ne
    simp [u,ne]
  have bound := weighted_adjacency (problem n) g pos u (spread a) neg (support _) hu hv
  change |edgeSum w u (spread a)| ≤ _ at bound
  rw [edge,abs_of_pos h] at bound
  exact bound

end PartialComposition.Unbounded.TotalOr
