module

public import SlackInterior
public import JointAllPivots
public import JointAllSketch
public import JointTransport

@[expose] public section
noncomputable section
namespace SliceCore.Block.SlackInterior
open Classical Finset Module Joint JointKernel

variable {m n t q l r s : ℕ} {I V X Y K Λ : Type} [Field K] {A : Finset I}
  {B : Layout I V X Y (Fin n) m} {G : System A V K t} {C : Λ → Dual K (X → Y → K)}

/-- Change only the high coordinates, keeping a whole low fibre at each output. -/
def Layout.readHigh (B : Layout I V X Y (Fin n) m) (p : Parameters m n → K)
    (T : Table I V K) (z : Positions m n) : X → Y → K :=
  ∑ w : Positions m n, (∏ a, p (a,z a,w a)) • B.fibre T w

theorem Layout.contract_readHigh (B : Layout I V X Y (Fin n) m) (p : Parameters m n → K)
    (T : Table I V K) (c : Dual K (X → Y → K)) (z : Positions m n) :
    c (B.readHigh p T z) = axisChange p (fun w => c (B.fibre T w)) z := by
  simp only [Layout.readHigh, map_sum, map_smul, smul_eq_mul]
  rfl

/-- One invertible product change works simultaneously for all tests and
all multiplier choices. The boundary may be checked after the change. -/
theorem Bank.generic [Finite Λ] (P : Bank B G C l q) (F : Subfield K) [Infinite F] :
    ∃ p : Parameters m n → K, (∀ a, p a ∈ F) ∧ Function.Injective (axisChange p) ∧
      ∀ T ∈ G.space, (∀ z, (∃ a, positionIndex a (z a) ≤ l*q) →
        ∀ i, C i (B.readHigh p T z) = 0) →
      ∀ z, B.fibre T z ∈ B.localPair G ∧ B.readHigh p T z ∈ B.localPair G := by
  obtain ⟨p,base,inj,down⟩ := common_down F (fun i => (P.H i).space)
  obtain ⟨L,act⟩ := basis_sketch p
  refine ⟨p,base,inj,?_⟩
  intro T mem zero
  have gap (a : Fin m) (v : Fin n) (i : ℕ) (hi : 0 < i) (le : i ≤ positionIndex a v) :
      ∃ w : Fin n, positionIndex a w = i := by
    unfold positionIndex at *
    exact ⟨⟨i-1,by omega⟩,Nat.sub_add_cancel hi⟩
  have vanish (i : Λ) : axisChange p (fun z => C i (B.fibre T z)) = 0 := by
    have lower := down i
    have hit := L.map_mem _ (P.contract i T mem)
    rw [← act] at inj lower
    rw [space_image inj] at lower
    rw [act] at hit
    refine boundary_zero (G := L.image (P.H i)) (e := toLex) gap (P.size i) (P.fixed i)
      lower hit ?_
    intro z hz
    rw [← Layout.contract_readHigh]
    exact zero z hz i
  intro z
  constructor
  · apply mem_of_spanning P.spanning
    intro i
    exact congrFun (inj ((vanish i).trans (map_zero _).symm)) z
  · apply mem_of_spanning P.spanning
    intro i
    rw [Layout.contract_readHigh]
    exact congrFun (vanish i) z

/-- Two allowed low axes, from detecting lists on the quotient pair space.
The high basis precedes the raw offset and every free multiplier. There is
no hypothesis about a contraction space, its dimensions, or its pivots. -/
theorem two_allowed [Fintype X] [Fintype Y] (F : Subfield K) [Infinite F] (size : t ≤ q)
    {a : Fin r → Dual K (X → K)} {b : Fin s → Dual K (Y → K)}
    (detect : Detects (B.localPair G) a b) :
    ∃ p : Parameters m n → K, (∀ k, p k ∈ F) ∧ Function.Injective (axisChange p) ∧
      ∀ raw : Fin m → Fin n → ℕ, (∀ i v, raw i v ≤ positionIndex i v + q) →
      ∀ u : Fin t → Table I V K, (∀ j, On (G.D j) (u j)) →
      let T := ∑ j, G.g j * u j
      (∀ z, (∃ i, raw i (z i) ≤ (1+r+s+1)*q) → B.readHigh p T z = 0) →
      ∀ z, B.fibre T z ∈ B.localPair G ∧ B.readHigh p T z ∈ B.localPair G := by
  obtain ⟨C,⟨P⟩⟩ := bank_of_detection size detect
  obtain ⟨p,base,inj,all⟩ := P.generic F
  refine ⟨p,base,inj,?_⟩
  intro raw offset u hu T zero
  refine all T ((G.mem T).mpr ⟨u,hu,rfl⟩) ?_
  rintro z ⟨i,hi⟩ k
  have bound : raw i (z i) ≤ (1+r+s+1)*q := by
    rw [Nat.add_mul, Nat.one_mul]
    exact (offset i _).trans (Nat.add_le_add_right hi q)
  rw [zero z ⟨i,bound⟩, map_zero]

#check Layout.contract_readHigh
#print axioms Layout.contract_readHigh
#check Bank.generic
#print axioms Bank.generic
#check two_allowed
#print axioms two_allowed
end SliceCore.Block.SlackInterior
