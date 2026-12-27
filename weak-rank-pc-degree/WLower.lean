module

public import WUpper
public import WRigid
public import WInverse

@[expose] public section

/-! Dynamic degree and inverse consequences, over every field. -/
namespace WeakRank
open MvPolynomial
noncomputable section
variable {K : Type*} [Field K] {m n r D : ℕ}

theorem rigid_through (K : Type*) [Field K] (m r : ℕ) : RigidThrough K m r :=
  fun {_} hd q hq hz => rigidity hd q hq hz

/-- Degree descent up to and including the last nonrefuting degree. -/
theorem static_drop {A : Matrix (Fin m) (Fin m) K} {p : Poly K m r}
    (hlo : 2 ≤ D) (hhi : D ≤ r+1) (hp : NS A r D p) (hd : p.totalDegree < D) :
    NS A r (D-1) p := degree_drop (rigid_through K m r) hlo hhi hp hd

theorem pc_iff_static (A : Matrix (Fin m) (Fin m) K) (hr : 1 ≤ r) (p : Poly K m r) :
    PC A r (r+1) p ↔ NS A r (r+1) p := pc_static (rigid_through K m r) hr

theorem pc_lower (A : Matrix (Fin m) (Fin m) K) (hr : 1 ≤ r) (hp : PC A r D 1) :
    r+2 ≤ D := le_of_not_gt fun h => nonrefutation (rigid_through K m r) A hr h hp

/-- Theorem 1: full threshold characterization (not just existence at the upper bound). -/
theorem pc_exact (A : Matrix (Fin m) (Fin m) K) (hr : 1 ≤ r) (ha : r < A.rank) :
    PC A r D 1 ↔ r+2 ≤ D := ⟨pc_lower A hr,(pc_upper A hr ha).mono⟩

theorem inverse_lower (K : Type*) [Field K] (hn : 2 ≤ n) (a b : Fin n)
    (hp : PC (1 : Matrix (Fin n) (Fin n) K) n D (reverseEq K a b)) : n+2 ≤ D :=
  inverse_lower_of_rigidity (rigid_through K n n) hn a b hp

#print axioms static_drop
#print axioms pc_iff_static
#print axioms pc_exact
#print axioms inverse_lower
end
end WeakRank
