module
public import SlotSign

@[expose] public section
namespace PartialComposition.Secret.Linear.Slot
open Finset Unbounded
open scoped Classical
noncomputable section

/-- On one slot, shifting and scaling an approximant puts every broken row
    in the unit interval in absolute value, but every singleton above `M`. -/
theorem one_gate {G A : Type} [Fintype G] [Nonempty G] [Fintype A] [Nonempty A]
    {M ε : ℝ} (growth : Growth G A (Fintype.card G) M) (lo : 0 < ε)
    (hi : ε * (M+1) < 2) : Fintype.card G ≤ udeg (ordinary _) (gate Unit G A) ε := by
  by_contra! low
  obtain ⟨p,d,h⟩ := udeg_spec (ordinary _) (gate Unit G A) lo.le
  let put (y : Row G A) : Cube (Unit × G × A) := fun i => y i.2
  have deg := d.subst (y:=(ordinary (G × A)).coord) (a:=1) put
    (fun i => Deg.var (x:=(ordinary (G × A)).coord) i.2)
  rw [mul_one] at deg
  have small (y : Row G A) (hy : dead y) : |(p (put y) + 1) / ε| ≤ 1 := by
    rw [abs_div,abs_of_pos lo,div_le_one lo]
    simpa [sgn] using h (put y) false (gate_false.mpr (fun _ => hy))
  obtain ⟨a,ha⟩ := growth _ (((deg.mono (Nat.le_sub_one_of_lt low)).add (Deg.constant 1)).div ε) small
  have hit : unique (put (single a)) :=
    ⟨(),a,rfl,fun j ne => (ne (Subsingleton.elim j ())).elim⟩
  have lower := (abs_le.mp (h _ true (gate_true.mpr hit))).1
  rw [show sgn true = 1 from rfl] at lower
  linarith only [hi,lower,(div_le_iff₀ lo).mp ha]

/-- At price `L` per outer variable, a single slot suffices for the full
    group multiplier whenever `L` strictly exceeds the growth bound. -/
theorem precision {G A I : Type} [Fintype G] [Nonempty G] [Fintype A] [Nonempty A]
    [Fintype I] {M L ε : ℝ} (growth : Growth G A (Fintype.card G) M)
    (pos : 0 < M) (gap : M < L) (lo : 0 ≤ ε) (f : Promise (Cube I)) :
    udeg (ordinary _) f (ε*L^Fintype.card I) * Fintype.card G ≤ udeg (ordinary _)
      (fun x : Cube (I × Unit × G × A) =>
        composition f (fun _ : I => gate Unit G A) (fun i j => x (i,j))) ε := by
  have lp := pos.trans gap
  let δ := 2 / (L+1)
  have inner : 0 < δ := by unfold δ; positivity
  have pay : δ * (L+1) = 2 := div_mul_cancel₀ _ (by positivity)
  have hi : δ * (M+1) < 2 := (mul_lt_mul_of_pos_left (add_lt_add_left gap 1) inner).trans_eq pay
  apply (Nat.mul_le_mul_left _ (one_gate growth inner hi)).trans
  apply (precision_lower f (gate Unit G A) (by positivity) inner pay.ge lo le_rfl).trans
  obtain ⟨p,d,h⟩ := udeg_spec (ordinary (I × Unit × G × A))
    (fun x => composition f (fun _ : I => gate Unit G A) (fun i j => x (i,j))) lo
  let J := fun _ : I => Unit × G × A
  have deg := d.subst (y:=(blocks J).coord) (a:=1) (fun x ij => x ij.1 ij.2)
    (fun ij => Deg.var (x:=(blocks J).coord) ⟨ij.1,ij.2⟩)
  rw [mul_one] at deg
  exact udeg_le ⟨deg,fun x b hx => h _ b hx⟩

#check one_gate
#print axioms one_gate
#check precision
#print axioms precision
end
end PartialComposition.Secret.Linear.Slot
