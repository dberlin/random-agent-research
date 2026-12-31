module

public import SmallAccuracy
public import SmallCorners

@[expose] public section
noncomputable section
namespace PartialComposition.SmallError
open Finset Round
open scoped Classical

/-- Proposition on small error for *ordinary* composition. Both the
    global unit bound and the 1−2ε legal margin are met by one polynomial;
    the logarithmic cost is added, not multiplied by the outer degree.
    Empty promises, zero arity and zero-degree inner maps are allowed. -/
theorem small_composition : ∃ K : ℕ, 0 < K ∧ ∀ (I : Type) [Fintype I] (J : I → Type)
    [∀ i, Fintype (J i)] (f : Promise (Cube I)) (g : ∀ i, Promise (Cube (J i)))
    (ε : ℝ), 0 < ε → ε ≤ 1/3 →
    cost (blocks J) (composition f g) ε ≤ K * (cost (ordinary I) f ε + digits ε) *
      univ.sup (fun i => bdeg (g i)) := by
  obtain ⟨C,hC,rounder⟩ := corners
  refine ⟨27*C,by positivity,?_⟩
  intro I inst J finite f g ε hε he
  let M := univ.sup (fun i => bdeg (g i))
  let d := cost (ordinary I) f ε
  obtain ⟨p,hp,b,margin⟩ := SmallError.optimal (ordinary I) f hε.le
  choose P good using fun i => PartialComposition.optimal (ordinary (J i)) (g i)
  let r := fun i (x : Blocks J) => P i (x i)
  have dr (i) : Deg (blocks J).coord M (r i) := by
    have a := (good i).1.subst (y:=(blocks J).coord) (fun x => x i) (a:=1)
      (fun j => Deg.var (x:=(blocks J).coord) (Sigma.mk i j))
    rw [mul_one] at a
    exact a.mono (le_sup (f:=fun i => bdeg (g i)) (mem_univ i))
  obtain ⟨q,dq,unit,accurate⟩ := rounder (blocks J).coord hp b r dr
    (fun i x => (good i).2.1 (x i)) (digits ε)
  have price : 3^1 * ((9*d+digits ε)*(C*M)) ≤ 27*C*(d+digits ε)*M := by
    calc
      _ = 3*C*(9*d+digits ε)*M := by ring
      _ ≤ 3*C*(9*(d+digits ε))*M := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by ring
  refine Nat.sInf_le (s:={n : ℕ | ∃ y, Approx (blocks J) (composition f g) n y (1-2*ε)})
    ⟨fun x => cubic (q x),(iter_deg dq 1).mono price,fun x => cubic_unit (unit x),?_⟩
  intro x w h
  unfold composition at h
  split at h
  · rename_i legal
    refine restore hε he (digits_spec ε) (unit x) (b legal.choose) (margin _ w h)
      (accurate x legal.choose ?_)
    exact fun i => (good i).2.2 (x i) (legal.choose i) (legal.choose_spec i)
  · contradiction

end PartialComposition.SmallError
