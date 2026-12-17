module
public import Hardness
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Complex.Basic
@[expose] public section
namespace MissingWord.Quantum
open Finset Matrix
open scoped Classical ComplexConjugate
noncomputable section
variable {U V A B C Z : Type} [Fintype U] [Fintype V] [Fintype A] [Fintype B] [Fintype C]

abbrev Amp (U V : Type) := Matrix U V ℂ

def dot (p q : Amp U V) := (pᴴ*q).trace.re

def energy (p : Amp U V) := dot p p

theorem expand (p q : Amp U V) : dot p q =
    ∑ i,∑ j,((p i j).re*(q i j).re+(p i j).im*(q i j).im) := by
  simp only [dot,Matrix.trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,Complex.star_def,
    Complex.re_sum,Complex.mul_re,Complex.conj_re,Complex.conj_im,neg_mul,sub_neg_eq_add]
  exact sum_comm

theorem squares (p : Amp U V) : energy p = ∑ i,∑ j,Complex.normSq (p i j) := by
  simp only [energy,expand,Complex.normSq_apply]

theorem pos (p : Amp U V) : 0≤energy p := by
  rw [squares]; exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem symm (p q : Amp U V) : dot p q = dot q p := by
  rw [expand,expand]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem estimate (p q : Amp U V) : 2*dot p q ≤ energy p+energy q := by
  have h := pos (p-q)
  unfold energy at *; unfold dot at *
  simp only [conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,trace_sub,Complex.sub_re] at h
  have e := symm p q; unfold dot at e; linarith

theorem turn (p : Amp U V) : energy pᴴ = energy p := by
  rw [energy,energy,dot,dot,conjTranspose_conjTranspose,trace_mul_comm]

def Contract (L : Amp A U) : Prop := ∀ {W : Type} [Fintype W] (p : Amp U W),energy (L*p) ≤ energy p

namespace Contract

theorem adj {L : Amp A U} (h : Contract L) : Contract Lᴴ := by
  intro W _ p
  have q := estimate p (L*(Lᴴ*p))
  rw [show dot p (L*(Lᴴ*p)) = energy (Lᴴ*p) by
    rw [energy,dot,dot,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]] at q
  linarith [h (Lᴴ*p)]

theorem right {L : Amp A U} (h : Contract L) (p : Amp V A) : energy (p*L) ≤ energy p := by
  rw [← turn,conjTranspose_mul,← turn p]; exact h.adj _

theorem compose {L : Amp A U} {M : Amp B A} (a : Contract M) (b : Contract L) : Contract (M*L) := by
  intro W _ p; rw [Matrix.mul_assoc]; exact (a _).trans (b _)

theorem unit (U : Type) [Fintype U] : Contract (1 : Amp U U) := by
  intro W _ p; rw [Matrix.one_mul]
end Contract

/-- The full local workspace may grow by adjoining a clean ancilla. -/
def Isometry (L : Amp A U) : Prop := Lᴴ*L=1

theorem Isometry.preserve {L : Amp A U} (h : Isometry L) (p : Amp U V) : energy (L*p)=energy p := by
  rw [energy,energy,dot,dot,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Lᴴ L p,h,Matrix.one_mul]

theorem Isometry.bound {L : Amp A U} (h : Isometry L) : Contract L := fun p => (h.preserve p).le

theorem both {L : Amp A U} {R : Amp B V} (a : Isometry L) (b : Isometry R) (p : Amp U V) :
    energy (L*p*Rᴴ) = energy p := by
  rw [← turn,conjTranspose_mul,conjTranspose_conjTranspose,b.preserve,turn,a.preserve]

/-- Projection of a qubit onto one of the two computational basis vectors. -/
def slice (U : Type) (b : Bool) : Amp U (Bool × U) := Matrix.of fun i t => if (b,i)=t then 1 else 0

omit [Fintype V] in
theorem slice_apply (b : Bool) (p : Amp (Bool × U) V) (i j) : (slice U b*p) i j = p (b,i) j := by
  simp [Matrix.mul_apply,slice,ite_mul]

omit [Fintype V] in
theorem slice_r (b : Bool) (p : Amp V U) (i j) : (p*slice U b) i j = if b=j.1 then p i j.2 else 0 := by
  rcases j with ⟨c,j⟩; by_cases h : b=c <;> simp [Matrix.mul_apply,slice,mul_ite,h]

theorem slice_bound (b : Bool) : Contract (slice U b) := by
  intro W _ p; rw [squares,squares,Fintype.sum_prod_type]
  simp only [slice_apply]
  exact single_le_sum (f := fun c => ∑ i,∑ j,Complex.normSq (p (c,i) j))
    (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _) (mem_univ b)

def send (p : Amp (Bool × U) V) : Amp U (Bool × V) := Matrix.of fun i t => p (t.1,i) t.2
def back (p : Amp U (Bool × V)) : Amp (Bool × U) V := Matrix.of fun t j => p t.2 (t.1,j)

theorem send_sum (p : Amp (Bool × U) V) : send p = ∑ b,slice U b*p*slice V b := by
  ext i j
  simp only [Matrix.sum_apply,slice_r,slice_apply,send,Matrix.of_apply,sum_ite_eq',mem_univ,ite_true]

theorem back_sum (p : Amp U (Bool × V)) : back p = ∑ b,(slice U b)ᴴ*p*(slice V b)ᴴ := by
  have h : back p = (send pᴴ)ᴴ := by ext ⟨b,i⟩ j; simp [back,send]
  rw [h,send_sum,conjTranspose_sum]; apply sum_congr rfl
  intro b _; rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem sent (p : Amp (Bool × U) V) : energy (send p) = energy p := by
  simp only [squares,Fintype.sum_prod_type,send,Matrix.of_apply]; exact sum_comm

theorem returned (p : Amp U (Bool × V)) : energy (back p) = energy p := (sent (back p)).symm

def mask (g : U → Option Z) (z : Z) : Amp U U := diagonal (fun i => if g i=some z then 1 else 0)

theorem mask_bound (g : U → Option Z) (z : Z) : Contract (mask g z) := by
  intro W _ p; rw [squares,squares]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [mask,diagonal_mul]; split
  · rw [one_mul]
  · rw [zero_mul,map_zero]; exact Complex.normSq_nonneg _

def readout (g : U → Option Z) (p : Amp U V) (z : Z) :=
  ∑ i,∑ j,if g i=some z then Complex.normSq (p i j) else 0

theorem as_dot (g : U → Option Z) (p : Amp U V) (z : Z) : readout g p z = dot (mask g z * p) p := by
  rw [readout,expand]; refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mask,diagonal_mul]; split <;> simp [Complex.normSq_apply]

theorem readout_ok [Fintype Z] (g : U → Option Z) (p : Amp U V) :
    (∀ z,0≤readout g p z) ∧ ∑ z,readout g p z ≤ energy p := by
  constructor
  · exact fun _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split; exact Complex.normSq_nonneg _; exact le_rfl
  · rw [squares]; unfold readout; rw [sum_comm]; apply sum_le_sum; intro i _
    rw [sum_comm]; apply sum_le_sum; intro j _; cases g i
    · simp [Complex.normSq_nonneg]
    · simp

/-- Moving one term of a post-communication test back across two
possibly different amplitude branches. -/
theorem pull (L M : Amp A U) (R S : Amp V B) (X : Amp A A) (Y : Amp B B) (p : Amp U V) :
    dot (X*(L*p*R)) (M*p*S*Y) = dot (Mᴴ*X*L*p) (p*(S*Y*Rᴴ)) := by
  simp only [dot,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [trace_mul_comm Rᴴ]; simp only [Matrix.mul_assoc]

theorem pull_sum (L : Bool → Amp A U) (R : Bool → Amp V B) (X : Amp A A) (Y : Amp B B) (p : Amp U V) :
    dot (X*(∑ b,L b*p*R b)) ((∑ b,L b*p*R b)*Y) =
      ∑ b,∑ d,dot ((L d)ᴴ*X*L b*p) (p*(R d*Y*(R b)ᴴ)) := by
  simp only [← pull]
  simp only [dot,Matrix.mul_sum,Matrix.sum_mul,conjTranspose_sum,Matrix.trace_sum,Complex.re_sum]
  exact sum_comm

theorem dual (p q : Amp U V) : dot pᴴ qᴴ = dot q p := by
  rw [dot,dot,conjTranspose_conjTranspose,trace_mul_comm]

#print axioms pull_sum
#print axioms Contract.adj
#print axioms send_sum
#print axioms back_sum
#print axioms readout_ok
#print axioms pull
end
end MissingWord.Quantum
