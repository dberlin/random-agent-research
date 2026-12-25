module
public import SlotSign
public import SignedDegree

@[expose] public section
namespace PartialComposition.Secret.Linear.Slot
open Finset Unbounded
open scoped Classical
noncomputable section
variable {I B : Type} [Fintype I] [Fintype B] {b : ℕ}

private theorem positive_halves (g : Promise (Cube B)) (hb : 0 < b)
    (cost : b ≤ sdeg (ordinary _) g) :
    ∃ φ : Bool → Cube B → ℝ, (∀ β, ∑ y, φ β y = 1) ∧
      (∀ m, Deg (ordinary B).coord (b-1) m → ∑ y, φ true y*m y = ∑ y, φ false y*m y) ∧
      (∀ β y, φ β y ≠ 0 → g y = some β) ∧ ∀ β y, 0 ≤ φ β y := by
  obtain ⟨χ,hχ,nn,o,c⟩ := sign_dual_of_lt (d:=b-1) (ordinary _) g (by omega)
  obtain ⟨φ,total,same,supp,pos,_⟩ := Unbounded.halves g χ _ hχ o c
  exact ⟨φ,total,same,supp,pos nn⟩

/-- The inner promises may differ. Only correct signs on the full legal
    fibers are needed; compression is by the least inner sign price. -/
theorem compress (f : Promise (Cube I)) (g : I → Promise (Cube B)) (hb : 0 < b)
    (cost : ∀ i, b ≤ sdeg (ordinary _) (g i)) {d : ℕ} {p : Cube (I × B) → ℝ}
    (deg : Deg (ordinary _).coord d p)
    (sign : ∀ (z : Cube I) (y : Cube (I × B)) c, (∀ i, g i (fun j => y (i,j)) = some (z i)) →
      f z = some c → 0 < sgn c * p y) : sdeg (ordinary _) f * b ≤ d := by
  choose φ total same supp nn using fun i => positive_halves (g i) hb (cost i)
  let J := fun _ : I => B
  let P (x : Blocks J) := p (joint x)
  have hP : Deg (blocks J).coord d P := by
    have h := deg.subst (y:=(blocks J).coord) (a:=1) joint
      (fun ij => Deg.var (x:=(blocks J).coord) ⟨ij.1,ij.2⟩)
    rwa [mul_one] at h
  let q (z : Cube I) := mean (fun i => φ i (z i)) P
  have dq : Deg (ordinary I).coord (d/b) q := by
    have h := signed_degree hb φ φ ∅ (fun i _ => same i) ∅ hP
    have eq (u : I → Cube B → ℝ) : chooseRows u u ∅ = u := by
      funext i; simp [chooseRows]
    simpa only [q,eq,card_empty,add_zero] using h
  apply (Nat.le_div_iff_mul_le hb).mp
  apply sdeg_le dq
  intro z c hz
  let w (x : Blocks J) := ∏ i, φ i (z i) (x i)
  have mass : ∑ x, w x = 1 := by
    unfold w; rw [← Fintype.prod_sum (κ:=fun _ : I => Cube B) (fun i x => φ i (z i) x)]
    exact prod_eq_one fun i _ => total i _
  have pos (x : Blocks J) : 0 ≤ w x := prod_nonneg fun i _ => nn i _ _
  have good (x : Blocks J) (hx : w x ≠ 0) : 0 < sgn c * (P x * w x) := by
    rw [← mul_assoc]
    exact mul_pos (sign z (joint x) c (fun i => supp i _ _ (prod_ne_zero_iff.mp hx i (mem_univ _))) hz)
      (lt_of_le_of_ne (pos x) (Ne.symm hx))
  change 0 < sgn c * ∑ x, P x * w x
  rw [mul_sum]
  apply sum_pos'
  · intro x _; by_cases e : w x = 0
    · simp [e]
    exact (good x e).le
  · obtain ⟨x,hx,h⟩ := exists_ne_zero_of_sum_ne_zero (mass.trans_ne one_ne_zero)
    exact ⟨x,hx,good x h⟩

/-- Multiplication for strict signs, without choosing a margin. -/
theorem lift_sign (f : Promise (Cube I)) (g : Promise (Cube B)) (hb : 0 < b)
    (cost : b ≤ sdeg (ordinary _) g) :
    sdeg (ordinary _) f * b ≤ sdeg (ordinary _) (fun x : Cube (I × B) =>
      composition f (fun _ : I => g) (fun i j => x (i,j))) := by
  obtain ⟨p,d,h⟩ := sign_spec (fun x : Cube (I × B) =>
    composition f (fun _ : I => g) (fun i j => x (i,j)))
  apply compress f (fun _ => g) hb (fun _ => cost) d
  intro z y c hy hz
  apply h y c
  exact (Spectral.complete_value f (g:=fun _ => g) (x:=fun i j => y (i,j)) (z:=z) hy).trans hz

#check compress
#print axioms compress
#check lift_sign
#print axioms lift_sign
end
end PartialComposition.Secret.Linear.Slot
