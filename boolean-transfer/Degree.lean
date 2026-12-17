module
public import Polar

@[expose] public section
noncomputable section
namespace BooleanTransfer
open Finset

abbrev Input (m D p : ℕ) := Cube m × Seed D × Cube p

variable {m D p : ℕ} {E : Type} [Field E] [CharP E 2] [Algebra Bit E]

def family (e : Encoding m D E) (x : Input m D p) : Bit :=
  evalData e x.2.1 x.1 + ∑ i, x.2.2 i

/-- A coordinate normal form with at most m³D² products of five input bits
    and a linear padding term. Coincident coordinates are permitted. -/
def Quintic (f : Input m D p → Bit) : Prop :=
  ∃ c : Fin m → Fin m → Fin m → Fin D → Fin D → Bit,
  ∀ x : Input m D p, f x = (∑ i, ∑ j, ∑ k, ∑ q, ∑ l,
    x.1 i * (x.1 j * (x.1 k * (x.2.1.1 q * (x.2.1.2 l * c i j k q l))))) + ∑ r, x.2.2 r

private theorem expand_coordinate {n : ℕ} (f : Cube n → Bit)
    (add : ∀ a b, f (a + b) = f a + f b) (x : Cube n) :
    f x = ∑ i, x i * f (Pi.single i 1) := by
  have zero : f 0 = 0 := by
    have e := add 0 0
    rw [add_zero] at e
    exact add_left_cancel (show f 0 + f 0 = f 0 + 0 by rw [← e, add_zero])
  let F : Cube n →+ Bit := { toFun := f, map_zero' := zero, map_add' := add }
  have decomp : ∑ i, (Pi.single i (x i) : Cube n) = x := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    f x = F (∑ i, Pi.single i (x i)) := by rw [decomp]; rfl
    _ = ∑ i, F (Pi.single i (x i)) := map_sum F _ _
    _ = _ := by
      apply sum_congr rfl
      intro i _
      change f (Pi.single i (x i)) = _
      rcases bitCases (x i) with h | h <;> simp [h, zero]

/-- Separate the three occurrences of the data variable before expanding.
    The first slot is additive because squaring is Frobenius. -/
def tensor (e : Encoding m D E) (a b c : Cube m) (s t : Cube D) : Bit :=
  pair e s (e.embed a ^ 2 * e.embed b * lin c (e.coords.symm t))

theorem family_expand (e : Encoding m D E) (x : Input m D p) :
    family e x = (∑ i, ∑ j, ∑ k, ∑ q, ∑ l,
      x.1 i * (x.1 j * (x.1 k * (x.2.1.1 q * (x.2.1.2 l *
        tensor e (Pi.single i 1) (Pi.single j 1) (Pi.single k 1)
          (Pi.single q 1) (Pi.single l 1)))))) + ∑ r, x.2.2 r := by
  obtain ⟨x,⟨s,t⟩,z⟩ := x
  simp only [family]
  congr 1
  have diag : evalData e (s,t) x = tensor e x x x s t := by
    simp only [evalData, tensor, pow_succ (e.embed x) 2]
  change evalData e (s,t) x = _
  rw [diag]
  calc
    _ = ∑ i, x i * tensor e (Pi.single i 1) x x s t :=
      expand_coordinate (fun a => tensor e a x x s t) (by
        intro a b
        simp only [tensor, map_add, add_pow_expChar, add_mul]) x
    _ = _ := by
      apply sum_congr rfl
      intro i _
      have hj := expand_coordinate (fun a => tensor e (Pi.single i 1) a x s t) (by
        intro a b
        simp only [tensor, map_add, mul_add, add_mul]) x
      rw [hj]
      simp only [mul_sum]
      apply sum_congr rfl
      intro j _
      have hk := expand_coordinate (fun a => tensor e (Pi.single i 1) (Pi.single j 1) a s t) (by
        intro a b
        simp only [tensor, lin_add, map_add, mul_add]) x
      rw [hk]
      simp only [mul_sum]
      apply sum_congr rfl
      intro k _
      let A : Cube m := Pi.single i 1
      let B : Cube m := Pi.single j 1
      let C : Cube m := Pi.single k 1
      have hs := expand_coordinate (fun a => tensor e A B C a t) (by
        intro a b
        simp [tensor, pair, add_mul, sum_add_distrib]) s
      rw [hs]
      simp only [mul_sum]
      apply sum_congr rfl
      intro q _
      have ht := expand_coordinate (fun a => tensor e A B C (Pi.single q 1) a) (by
        intro a b
        simp only [tensor, lin, map_add, add_pow_expChar_pow, mul_add, sum_add_distrib]) t
      rw [ht]
      simp only [mul_sum, A, B, C]

theorem family_degree (e : Encoding m D E) : Quintic (family (p := p) e) :=
  ⟨fun i j k q l => tensor e (Pi.single i 1) (Pi.single j 1) (Pi.single k 1)
    (Pi.single q 1) (Pi.single l 1), family_expand e⟩

#print axioms family_expand
#print axioms family_degree
end BooleanTransfer
