module

public import RankAffine
public import RankRecover
public import RankContract

@[expose] public section
noncomputable section
namespace PartitionRank.Center
open Classical Finset MvPolynomial Probe Contract

variable {X F J Y : Type*} [Field F] {k : ℕ}

abbrev Poly (k : ℕ) (J X F : Type*) [Field F] := MvPolynomial (Vars k J X) F

def role (i : Fin k) : Slot (Fin k) := some (some i)

def roles (k : ℕ) : List (Slot (Fin k)) := (univ : Finset (Fin k)).toList.map role

theorem distinct (k : ℕ) : (roles k).Nodup := by
  apply List.Nodup.map _ (Finset.nodup_toList _)
  intro i j e
  exact Option.some.inj (Option.some.inj e)

theorem length (k : ℕ) : (roles k).length = k := by simp [roles]

def ends (k : ℕ) : Set (Slot (Fin k)) := {none,some none}

theorem fresh (i : Slot (Fin k)) (hi : i ∈ roles k) : i ∉ ends k := by
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
  simp [ends,role]

def deriv (k : ℕ) (J X F : Type*) [Field F] :
    Directions (Slot (Fin k)) X (Poly k J X F) where
  D i x p := match i with
    | some (some j) => pderiv (j,none,x) p
    | _ => 0
  add := by rintro (_|_|i) x p q <;> simp
  mul := by rintro (_|_|i) x p q <;> simp; ring

/-- Normalize the common denominator at the same point for every entry. -/
theorem normalize [Infinite F] [Finite Y] {σ : Type*} (f : Y → RatFamily σ F) :
    ∃ (a : σ → F) (d : MvPolynomial σ F) (P : Y → MvPolynomial σ F),
      eval a d = 1 ∧ ∀ y, liftPoly (P y) = liftPoly d * f y := by
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (MvPolynomial σ F)) f
  have h (y : Y) : ∃ p, liftPoly p = liftPoly d.val * f y := by
    obtain ⟨p,hp⟩ := hd y
    exact ⟨p,by unfold liftPoly; rw [hp,Algebra.smul_def]⟩
  choose P hp using h
  obtain ⟨a,ha⟩ := regularPoint (mem_nonZeroDivisors_iff_ne_zero.mp d.property)
  let c := C (σ := σ) (eval a d.val)⁻¹
  refine ⟨a,c*d.val,fun y => c*P y,?_,?_⟩
  · simp [c,ha]
  · intro y
    unfold liftPoly at *
    rw [map_mul,hp,map_mul,mul_assoc]

variable [Fintype J]

def affine (d : Poly k J X F) (v : Fin k → J → Poly k J X F) (i : Fin k) (x : X) :=
  d * MvPolynomial.X (i,none,x) + ∑ j, v i j * MvPolynomial.X (i,some j,x)

def base (a : Vars k J X → F) (v : Fin k → J → Poly k J X F) :=
  affine (1 : Poly k J X F) (fun i j => C (eval a (v i j)))

def generators (a : Vars k J X → F) (d : Poly k J X F) (v : Fin k → J → Poly k J X F) :
    Option (Fin k × J) → Poly k J X F
  | none => d - 1
  | some (i,j) => v i j - C (eval a (v i j))

theorem near (a : Vars k J X → F) (d : Poly k J X F) (v : Fin k → J → Poly k J X F)
    (i : Fin k) (x : X) :
    Congruent (generators a d v) (affine d v i x) (base a v i x) := by
  unfold base affine
  have hd : Congruent (generators a d v) d 1 := Congruent.generator (j := none) rfl
  have hv (j : J) : Congruent (generators a d v) (v i j) (C (eval a (v i j))) :=
    Congruent.generator (j := some (i,j)) rfl
  exact (hd.mul (Congruent.refl _ _)).add
    (Congruent.sum univ (fun j _ => (hv j).mul (Congruent.refl _ _)))

theorem slope (a : Vars k J X → F) (v : Fin k → J → Poly k J X F)
    (i : Fin k) (x : X) (j : Fin k) (y : X) :
    (deriv k J X F).D (role i) x (base a v j y) = if i = j ∧ x = y then 1 else 0 := by
  change pderiv (i,none,x) (base a v j y) = _
  simp [base,affine,map_sum,pderiv_X,Pi.single_apply,eq_comm]

variable [Fintype X]

def table (T : (Slot (Fin k) → X) → F) (z : Fin k → X → Poly k J X F)
    (x : Slot (Fin k) → X) : Poly k J X F :=
  ∑ y : Fin k → X, C (T (put (x none) (x (some none)) y)) * ∏ i, z i (y i)

omit [Fintype J] in
theorem static (T : (Slot (Fin k) → X) → F) (z : Fin k → X → Poly k J X F) :
    On (ends k) (table T z) := by
  intro x y e
  simp only [table,e none (by simp [ends]),e (some none) (by simp [ends])]

theorem recover (a : Vars k J X → F) (v : Fin k → J → Poly k J X F)
    (T : (Slot (Fin k) → X) → F) (x : Slot (Fin k) → X) :
    (deriv k J X F).mixed (roles k) x (table T (base a v) x) = C (T x) := by
  let w (y : Fin k → X) : Poly k J X F := C (T (put (x none) (x (some none)) y))
  have hc (y : Fin k → X) (i : Fin k) (u : X) : (deriv k J X F).D (role i) u (w y) = 0 :=
    MvPolynomial.pderiv_C
  have he := (deriv k J X F).extract_sum role (base a v) (slope a v)
    univ.toList (Finset.nodup_toList _) (fun i => by simp) x w hc
  have e : put (x none) (x (some none)) (x ∘ role) = x := by
    funext j; rcases j with (_|_|i) <;> rfl
  exact he.trans (by unfold w; rw [e])

/-- All corrections, including the denominator multiplier, cost at most one
nonconstant coefficient split per generator and nonempty subset of slots. -/
theorem error (a : Vars k J X → F) (d : Poly k J X F) (hd : eval a d = 1)
    (v : Fin k → J → Poly k J X F) (T : (Slot (Fin k) → X) → F) :
    Cost (fun x => eval a ((deriv k J X F).mixed (roles k) x (d^2 * table T (affine d v) x)) - T x)
      ((k*Fintype.card J + 1) * (2^k-1)) := by
  let p := generators a d v
  have hp : ∀ j, eval a (p j) = 0 := by
    rintro (_|⟨i,j⟩) <;> simp [p,generators,hd]
  have hd' : Congruent p (d^2) 1 := by
    have h : Congruent p d 1 := Congruent.generator (j := none) rfl
    simpa using h.pow 2
  have eq (x : Slot (Fin k) → X) :
      Congruent p (d^2 * table T (affine d v) x) (table T (base a v) x) := by
    rw [← one_mul (table T (base a v) x)]
    apply hd'.mul
    exact Congruent.sum univ fun y _ => (Congruent.refl _ _).mul
      (Congruent.prod univ fun i _ => near a d v i (y i))
  have h := Congruent.mixed_cost (deriv k J X F) (eval a) (roles k) (distinct k)
    (show (ends k).Nonempty from ⟨none,by simp [ends]⟩) fresh
    (A := fun x => d^2 * table T (affine d v) x)
    (fun x y e => congrArg (fun z => d^2 * z) (static T _ x y e))
    (static T (base a v)) hp eq
  simpa only [recover,eval_C,length,Fintype.card_option,Fintype.card_prod,Fintype.card_fin] using h

end PartitionRank.Center
end
