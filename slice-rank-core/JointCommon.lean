module

public import JointAmbient
public import JointTransport
public import JointAllPivots
public import JointAllSketch
public import JointAllVolume

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint
open Classical Finset

variable {m n t q M : ℕ} {K J : Type} [Field K] [Finite J]

private theorem proper_image {G : System (univ : Finset (Fin m)) (Fin n) K t}
    {P : Sketch (univ : Finset (Fin m)) (Fin n) K} (inj : Function.Injective (P.act univ))
    {W : Submodule K (Table (Fin m) (Fin n) K)} (h : IncludesProper G W) :
    IncludesProper (P.image G) (W.map (P.act univ)) := by
  intro j hj v hv
  obtain ⟨u,hu,eq⟩ := local_onto inj (G.D j) v hv
  refine ⟨_,h j hj u hu,?_⟩
  rw [P.split (G.sub j) (G.depends j) hu,eq]
  rfl

private theorem index_gap (a : Fin m) (v : Fin n) (i : ℕ) (hi : 0 < i)
    (le : i ≤ positionIndex a v) : ∃ w : Fin n, positionIndex a w = i := by
  unfold positionIndex at *
  exact ⟨⟨i-1,by omega⟩,Nat.sub_add_cancel hi⟩

/-- One product basis over the given subfield, chosen before the quotients
and the targets. The number of generators may vary across the family. -/
theorem common_quotient {r : J → ℕ} (B : Subfield K) [Infinite B]
    (hm : 2 ≤ m) (hq : 0 < q) (hM : 0 < M) (count : m^m ≤ M)
    (G : ∀ j, System (univ : Finset (Fin m)) (Fin n) K (r j))
    (size : ∀ j, r j ≤ q) (fixed : ∀ j i, ((G j).D i).card + 2 ≤ m) :
    ∃ x : Parameters m n → K, (∀ a, x a ∈ B) ∧ Function.Injective (axisChange x) ∧
      ∀ j, ∀ W ≤ (G j).space, IncludesProper (G j) W →
        ∀ u ∈ (G j).space, u ∉ W → ∃ f : Table (Fin m) (Fin n) K,
          (∀ v ∈ W, (∑ z, f z * axisChange x v z) = 0) ∧
          (∑ z, f z * axisChange x u z) = 1 ∧
          (∀ z, f z ≠ 0 → FitsWidths positionIndex q M z) ∧
          ∀ (S : Fin m → Prop) [DecidablePred S], (cutMatrix S f).rank ≤ M * limit q M (m-1) := by
  obtain ⟨x,base,inj,down⟩ := common_down B (fun j => (G j).space)
  obtain ⟨P,act⟩ := basis_sketch x
  refine ⟨x,base,inj,?_⟩
  rw [← act] at inj down ⊢
  intro j W sub proper u mem hu
  have lower := down j
  rw [space_image inj] at lower
  have sub' : W.map (P.act univ) ≤ (P.image (G j)).space := by
    rw [← space_image inj]
    exact Submodule.map_mono sub
  have fail : P.act univ u ∉ W.map (P.act univ) := by
    rintro ⟨v,hv,eq⟩
    exact hu (inj eq ▸ hv)
  obtain ⟨f,zero,one,fit,rank⟩ := quotient_probe (G:=P.image (G j)) (e:=toLex) hm hq hM count
    (fun _ _ => Nat.succ_pos _) (fun _ _ _ h => Fin.ext (Nat.succ.inj h)) index_gap
    (size j) (fixed j) sub' (proper_image inj proper) _ (P.map_mem _ mem) fail lower
  exact ⟨f,fun v hv => zero _ (Submodule.mem_map_of_mem hv),one,fit,rank⟩

/-- A common linear map preserves every quotient at once. Its coordinates
are in the specified subfield on inputs over that subfield. -/
theorem quotient_map {r : J → ℕ} (B : Subfield K) [Infinite B]
    (hm : 2 ≤ m) (hq : 0 < q) (hM : 0 < M) (count : m^m ≤ M)
    (G : ∀ j, System (univ : Finset (Fin m)) (Fin n) K (r j))
    (size : ∀ j, r j ≤ q) (fixed : ∀ j i, ((G j).D i).card + 2 ≤ m) :
    ∃ (D : Type) (_ : Fintype D) (P : Table (Fin m) (Fin n) K →ₗ[K] (D → K)),
      Fintype.card D ≤ m.factorial * (2*M * boxVolume q M m) ∧
      (∀ j, ∀ W ≤ (G j).space, IncludesProper (G j) W →
        ∀ u ∈ (G j).space, P u ∈ W.map P ↔ u ∈ W) ∧
      ∀ u : Table (Fin m) (Fin n) K, (∀ z, u z ∈ B) → ∀ i, P u i ∈ B := by
  obtain ⟨x,base,_,detect⟩ := common_quotient B hm hq hM count G size fixed
  let D := univ.filter (fun z : Positions m n => FitsWidths positionIndex q M z)
  let P := (LinearMap.funLeft K K (Subtype.val : ↥D → Positions m n)).comp (axisChange x)
  refine ⟨↥D,inferInstance,P,?_,?_,?_⟩
  · rw [Fintype.card_coe]
    exact region_volume hm hq hM
  · intro j W sub proper u mem
    refine ⟨?_,fun h => Submodule.mem_map_of_mem h⟩
    rintro ⟨v,hv,eq⟩
    by_contra hu
    obtain ⟨f,zero,one,fit,_⟩ := detect j W sub proper u mem hu
    apply one_ne_zero (α:=K)
    rw [← one,← zero v hv]
    refine sum_congr rfl fun z _ => ?_
    by_cases h : f z = 0
    · simp [h]
    · exact congrArg (f z * ·) (congrFun eq.symm ⟨z,mem_filter.mpr ⟨mem_univ _,fit z h⟩⟩)
  · intro u hu i
    change (∑ j : Positions m n, (∏ a, x (a,i.val a,j a)) * u j) ∈ B
    exact B.sum_mem fun j _ => B.mul_mem (B.prod_mem fun _ _ => base _) (hu j)

/-- Test the original membership questions, with no choice of basis, pivots,
or separating functionals left as hypotheses. The square avoids half-powers. -/
theorem family_probe {r : J → ℕ} (B : Subfield K) [Infinite B]
    (hm : 2 ≤ m) (hq : 0 < q) (hM : 0 < M) (count : m^m ≤ M)
    (G : ∀ j, System (univ : Finset (Fin m)) (Fin n) K (r j))
    (size : ∀ j, r j < q) (fixed : ∀ j i, ((G j).D i).card + 2 ≤ m)
    (u : J → Table (Fin m) (Fin n) K) :
    ∃ (D : Type) (_ : Fintype D) (P : Table (Fin m) (Fin n) K →ₗ[K] (D → K)),
      Fintype.card D ^ 2 ≤ (m.factorial * (2*M)) ^ 2 * (8 * M^2 * q) ^ twicePower m ∧
      (∀ j, P (u j) ∈ (G j).space.map P ↔ u j ∈ (G j).space) ∧
      ∀ v : Table (Fin m) (Fin n) K, (∀ z, v z ∈ B) → ∀ i, P v i ∈ B := by
  obtain ⟨D,inst,P,bound,detect,base⟩ := quotient_map (r := fun j => r j + 1)
    B hm hq hM count (fun j => (G j).pencil (u j) (on_univ _))
    (fun j => size j) (fun j => pencil_fixed hm (fixed j) (u j))
  refine ⟨D,inst,P,?_,?_,base⟩
  · refine (Nat.pow_le_pow_left bound 2).trans ?_
    rw [← mul_assoc, mul_pow]
    exact Nat.mul_le_mul_left _ (box_square hq hM m)
  · intro j
    refine detect j (G j).space ?_ (pencil_proper (G j) (u j)) (u j) ?_
    · rw [pencil_space]
      exact le_sup_left
    · rw [pencil_space]
      exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))

#check family_probe
#print axioms family_probe
#check common_quotient
#print axioms common_quotient
#check quotient_map
#print axioms quotient_map
end SliceCore.Block.Joint
