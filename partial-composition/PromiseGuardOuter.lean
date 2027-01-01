module

public import PromiseGuardFlat
public import PromiseGuardBudget

@[expose] public section
noncomputable section
namespace PartialComposition.PromiseGuard
open Unbounded.PromiseCode
open Finset
open scoped Classical

open Weighted

variable {G A : Type} {J : G → Type} [Fintype G] [Fintype A] [∀ i, Fintype (J i)]

variable {I : Type} [Fintype I] [Nonempty I] [∀ i, Nonempty (J i)] {d : ℕ}

variable {w : G → ℕ} {D : ℕ}

def mainBits (x : Cube (Wire J I)) (i : G) (j : J i) := bit (.inl ⟨i,j⟩) x

def auxBits (x : Cube (Wire J I)) (j : I) := bit (.inr j) x

def Frame.domain (F : Frame J I A d) (R : (G → ℝ) → Prop) (x : Cube (Wire J I)) (a : A) :=
  auxBits x = word F.aux a ∧ R (scores F.main (mainBits x) a)

def Frame.outer (F : Frame J I A d) (R : (G → ℝ) → Prop) : Promise (Cube (Wire J I)) := fun x =>
  if h : ∃ a, F.domain R x a then some (F.label h.choose) else none

omit [∀ i, Nonempty (J i)] in
lemma Frame.legal (F : Frame J I A d) (R : (G → ℝ) → Prop) (x : Cube (Wire J I)) (b : Bool) :
    F.outer R x = some b ↔ ∃ a, F.domain R x a ∧ F.label a = b := by
  unfold Frame.outer
  constructor
  · split
    · rename_i h
      exact fun e => ⟨_,h.choose_spec,Option.some.inj e⟩
    intro h
    contradiction
  rintro ⟨a,h,rfl⟩
  have e : ∃ j, F.domain R x j := ⟨a,h⟩
  have same : e.choose = a := by
    by_contra ne
    have u := F.aux_coh _ _ ne
    rw [← h.1,e.choose_spec.1,diagonal,abs_one] at u
    norm_num at u
  rw [dite_eq_left e,same]

/-- The guard provides a single witness for the genuine globally bounded
weighted approximation problem on the original sign wires. -/
theorem Frame.outer_witness (F : Frame J I A d) (R : (G → ℝ) → Prop) (price : F.supportPrice w D)
    (high : ∀ t, (∀ i, |t i| ≤ 1) → R t → 19/20 ≤ F.P.value t) :
    ∃ p : Cube (Wire J I) → ℝ, Budget (cost w) bit (32*d+2*D) p ∧
      (∀ x, |p x| ≤ 1) ∧ ∀ x b, F.outer R x = some b → 1/3 ≤ sgn b * p x := by
  have mu (x : Cube (Wire J I)) (i j) : |mainBits x i j| ≤ 1 := (abs_sgn _).le
  have au (x : Cube (Wire J I)) (j) : |auxBits x j| ≤ 1 := (abs_sgn _).le
  have good (x) := F.uniform (mainBits x) (auxBits x) (mu x) (au x)
  refine ⟨fun x => F.output (mainBits x) (auxBits x),F.budget price bit,fun x => (good x).1,?_⟩
  intro x b hb
  obtain ⟨a,h,rfl⟩ := (F.legal _ _ _).mp hb
  exact (good x).2 a h.1 (high _ (fun i => Unbounded.PromiseCode.range
    (c:=F.main i) a (mu x i)) h.2)

def box (d : ℕ) (a : G → ℝ) (t : G → ℝ) := ∀ i, |t i-a i| ≤ 1/(d:ℝ)^4

/-- Weighted annulus with an arbitrary common price multiplier, including
one and the actual cost of a total amplifier bit. -/
theorem Frame.annulus (F : Frame J I A d) (big : 200 ≤ d) (vp : ∀ i, 1 ≤ F.v i)
    (price : F.supportPrice F.v (10*d)) (a : G → ℝ) (center : ∀ i, |a i| ≤ 1/2)
    (peak : 49/50 ≤ F.P.value a) (k : ℕ) :
    ∃ p : Cube (Wire J I) → ℝ, Budget (cost (fun i => k*F.v i)) bit (32*d+20*k*d) p ∧
      (∀ x, |p x| ≤ 1) ∧ ∀ x b, F.outer (box d a) x = some b → 1/3 ≤ sgn b * p x := by
  have unweighted (α) (h : α ∈ F.P.support) : (∑ i, α i) ≤ 10*d :=
    (sum_le_sum (fun i _ => Nat.le_mul_of_pos_left (α i) (vp i))).trans (price α h)
  have scale : F.supportPrice (fun i => k*F.v i) (k*(10*d)) := by
    intro α h
    simp only [Nat.mul_assoc,← mul_sum]
    exact Nat.mul_le_mul_left _ (price α h)
  rw [show 32*d+20*k*d = 32*d+2*(k*(10*d)) by ring]
  exact F.outer_witness _ scale (fun t _ h => F.P.plateau big unweighted F.cubeBound a center peak t h)

end PartialComposition.PromiseGuard
