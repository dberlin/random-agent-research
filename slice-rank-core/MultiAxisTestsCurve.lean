module

public import MultiAxisTestsCore
public import MultiAxisTestsJet
public import MultiAxisTestsSharp

@[expose] public section
noncomputable section
namespace SliceCore.Block.MultiAxis
open Classical Finset

variable {F A Z N : Type} [Field F] [Fintype A] [Fintype Z] {X : A → Type}
  [∀ a, Fintype (X a)] {m : ℕ}

/-- Vary each low row by an arbitrary combination of the extra rows. -/
def deform (x : Param X (Letter m Z) → F) (r : Move A Z m → F) (t : F) :
    Param X (Fin m) → F := fun s => x ⟨s.1,.inl s.2.1,s.2.2⟩ +
      t * ∑ z, r (.inr (s.1,s.2.1,z)) * x ⟨s.1,.inr z,s.2.2⟩

def coreCurve (c : Cube A m → F) (r : Move A Z m → F) (t : F) (p : Cube A m) : F :=
  c p + t * r (.inl p)

def replace (p : Cube A m) (a : A) (z : Z) (b : A) : Letter m Z :=
  if b = a then .inr z else .inl (p b)

omit [Fintype Z] [Fintype A] in
theorem replace_insert (a : A) (i : Fin m) (z : Z) (y : Face a m) :
    replace (insertAt a i y) a z = face a z none y := by
  funext b
  by_cases h : b = a
  · simp [h,replace,face,label]
  · simp [h,replace,face,insert_other]

omit [∀ a, Fintype (X a)] in
private theorem entry_jet (x : Param X (Letter m Z) → F) (r : Move A Z m → F)
    (p : Cube A m) (w : Point X) :
    Jet (fun t => entry (deform x r t) p w) (entry x (low p) w)
      (∑ a, ∑ z, r (.inr (a,p a,z)) * entry x (replace p a z) w) := by
  let base (a : A) := x ⟨a,.inl (p a),w a⟩
  let dir (a : A) := ∑ z, r (.inr (a,p a,z)) * x ⟨a,.inr z,w a⟩
  have eq (a : A) (z : Z) : entry x (replace p a z) w =
      x ⟨a,.inr z,w a⟩ * ∏ b ∈ univ.erase a, base b := by
    unfold entry
    rw [← mul_prod_erase _ _ (mem_univ a)]
    congr 1
    · simp [replace]
    · exact prod_congr rfl fun b hb => by simp [base, replace, (mem_erase.mp hb).1]
  have h := Jet.prod univ (fun a => Jet.affine (base a) (dir a))
  have d : (∑ a, ∑ z, r (.inr (a,p a,z)) * entry x (replace p a z) w) =
      ∑ a, dir a * ∏ b ∈ univ.erase a, base b := by
    simp only [eq,dir,sum_mul,mul_assoc]
  rw [d]
  exact h

private theorem pair_jet (x : Param X (Letter m Z) → F) (r : Move A Z m → F)
    (p : Cube A m) (B : Point X → F) :
    Jet (fun t => pair (entry (deform x r t) p) B) (pair (entry x (low p)) B)
      (∑ a, ∑ z, r (.inr (a,p a,z)) * pair (entry x (replace p a z)) B) := by
  have h := Jet.sum univ (fun w => (entry_jet x r p w).mul (Jet.const (B w)))
  simp only [mul_zero, add_zero, sum_mul] at h
  convert h using 1 <;> try rfl
  simp only [pair,mul_sum, mul_assoc]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]

omit [Fintype Z] in
private theorem pair_tucker (C : Cube A m → F) (U : Param X (Fin m) → F) (B : Point X → F) :
    pair (tucker C U) B = ∑ p, C p * pair (entry U p) B := by
  simp only [pair, tucker, mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]

variable [Fintype N]

omit [Fintype Z] in
private theorem row_single (B : N → Point X → F) (x : Param X (Letter m Z) → F)
    (p : A → Letter m Z) (n : N) : rows B x p (Pi.single n 1) = pair (entry x p) (B n) := by
  simp [rows_apply, Pi.single_apply]

/-- The computed tangent is exactly the linear term along a simultaneous
perturbation, not a sum of tests of potentially larger rank. -/
theorem tucker_jet (B : N → Point X → F) (x : Param X (Letter m Z) → F)
    (c : Cube A m → F) (r : Move A Z m → F) (n : N) :
    Jet (fun t => pair (tucker (coreCurve c r t) (deform x r t)) (B n))
      (∑ p, c p * pair (entry x (low p)) (B n))
      (∑ i, r i * tangent B x c i (Pi.single n 1)) := by
  have h := Jet.sum univ (fun p => (Jet.affine (c p) (r (.inl p))).mul (pair_jet x r p (B n)))
  simp_rw [pair_tucker]
  convert h using 1 <;> try rfl
  rw [Fintype.sum_sum_type, sum_add_distrib]
  simp only [tangent, row_single, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Fintype.sum_prod_type, mul_sum]
  congr 1
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [cube_sum a]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => by
    rw [replace_insert, insert_self, mul_left_comm]

#check tucker_jet
#print axioms tucker_jet
end SliceCore.Block.MultiAxis
