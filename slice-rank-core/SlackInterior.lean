module

public import SlackInteriorBoundary
public import SlackInteriorContract
public import JointRestricted

@[expose] public section
noncomputable section
namespace SliceCore.Block.SlackInterior
open Classical Finset Module Submodule Joint JointKernel

variable {m t q l r s : ℕ} {I V X Y Z K Λ J : Type} [Field K] {A : Finset I}

/-- The same spanning family can be used for each high tuple. -/
theorem mem_of_spanning {W : Submodule K (X → Y → K)} {C : Λ → Dual K (X → Y → K)}
    (spanning : span K (Set.range C) = W.dualAnnihilator) {M : X → Y → K}
    (zero : ∀ i, C i M = 0) : M ∈ W := by
  have incl : W.dualAnnihilator ≤ LinearMap.ker (Dual.eval K _ M) := by
    rw [← spanning]
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact zero i
  exact (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W M).mp fun _ h => incl h

/-- The high systems are selected before choosing the multipliers, the
retained raw positions, or the high change of coordinates. -/
structure Bank (B : Layout I V X Y Z m) (G : System A V K t)
    (C : Λ → Dual K (X → Y → K)) (l q : ℕ) where
  spanning : span K (Set.range C) = (B.localPair G).dualAnnihilator
  count : Λ → ℕ
  size : ∀ i, count i ≤ l * q
  H : ∀ i, System (univ : Finset (Fin m)) Z K (count i)
  fixed : ∀ i k, ∃ a, a ∉ (H i).D k
  contract : ∀ i, ∀ T ∈ G.space, (fun z => C i (B.fibre T z)) ∈ (H i).space

variable {B : Layout I V X Y Z m} {G : System A V K t} {C : Λ → Dual K (X → Y → K)}

section
variable [Fintype X] [Fintype Y]

theorem bank_of_spanning (size : t ≤ q)
    (spanning : span K (Set.range C) = (B.localPair G).dualAnnihilator)
    (test : ∀ i, RankTest (C i) l) : Nonempty (Bank B G C l q) := by
  have kill (i : Λ) : C i ∈ (B.localPair G).dualAnnihilator := by
    rw [← spanning]
    exact subset_span ⟨i,rfl⟩
  choose n hn H fixed mem using fun i => B.contract_system G size (kill i) (test i)
  exact ⟨⟨spanning,n,hn,H,fixed,mem⟩⟩

/-- Taking the correcting tests from the detected local rectangle costs
one more than the sum of the two detecting budgets. -/
theorem bank_of_detection (size : t ≤ q)
    {a : Fin r → Dual K (X → K)} {b : Fin s → Dual K (Y → K)}
    (detect : Detects (B.localPair G) a b) :
    ∃ C : X × Y → Dual K (X → Y → K), Nonempty (Bank B G C (1+r+s) q) := by
  obtain ⟨C,spanning,test⟩ := detected_corrections _ a b detect
  exact ⟨C,bank_of_spanning size spanning test⟩
end

variable [Fintype J] [LinearOrder J] {e : (Fin m → Z) ≃ J} {idx : Fin m → Z → ℕ}

/-- Boundary detection on the high quotient. It suffices for the *tests*
to vanish there; the low matrices themselves need not vanish. -/
theorem Bank.interior (P : Bank B G C l q)
    (gap : ∀ a v i, 0 < i → i ≤ idx a v → ∃ w, idx a w = i)
    (down : ∀ i, Down idx (pivots (P.H i) e))
    {T : Table I V K} (mem : T ∈ G.space)
    (zero : ∀ z, (∃ a, idx a (z a) ≤ l * q) → ∀ i, C i (B.fibre T z) = 0) :
    ∀ z, B.fibre T z ∈ B.localPair G := by
  intro z
  apply mem_of_spanning P.spanning
  intro i
  exact congrFun (boundary_zero gap (P.size i) (P.fixed i) (down i) (P.contract i T mem)
    (fun w hw => zero w hw i)) z

/-- The two-allowed-axis interior step, in original generator equations.
Offset the threshold by at most `q` deleted singleton pivots on each axis. -/
theorem Bank.raw_interior (P : Bank B G C l q)
    (gap : ∀ a v i, 0 < i → i ≤ idx a v → ∃ w, idx a w = i)
    (down : ∀ i, Down idx (pivots (P.H i) e))
    (raw : Fin m → Z → ℕ) (offset : ∀ a v, raw a v ≤ idx a v + q)
    (u : Fin t → Table I V K) (hu : ∀ j, On (G.D j) (u j))
    (zero : ∀ z, (∃ a, raw a (z a) ≤ (l+1)*q) →
      ∀ x y, (∑ j, G.g j (B.point x y z) * u j (B.point x y z)) = 0) :
    ∀ z, (fun x y => ∑ j, G.g j (B.point x y z) * u j (B.point x y z)) ∈ B.localPair G := by
  let T := ∑ j, G.g j * u j
  have mem : T ∈ G.space := (G.mem _).mpr ⟨u,hu,rfl⟩
  have eq (z) : B.fibre T z = fun x y => ∑ j, G.g j (B.point x y z) * u j (B.point x y z) := by
    funext x y
    simp only [Layout.fibre,T,Finset.sum_apply,Pi.mul_apply]
  intro z
  rw [← eq z]
  refine P.interior gap down mem ?_ z
  rintro w ⟨a,ha⟩ i
  have bound : raw a (w a) ≤ (l+1)*q := by
    rw [Nat.add_mul, Nat.one_mul]
    exact (offset a _).trans (Nat.add_le_add_right ha q)
  have vanish : B.fibre T w = 0 := (eq w).trans (funext fun x => funext (zero w ⟨a,bound⟩ x))
  rw [vanish,map_zero]

#check mem_of_spanning
#print axioms mem_of_spanning
#check bank_of_spanning
#print axioms bank_of_spanning
#check bank_of_detection
#print axioms bank_of_detection
#check Bank.interior
#print axioms Bank.interior
#check Bank.raw_interior
#print axioms Bank.raw_interior
end SliceCore.Block.SlackInterior
