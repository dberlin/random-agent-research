module

public import TensorSlot
public import PairTests

@[expose] public section
noncomputable section
namespace SliceCore.Block.TensorBasis
open Classical

variable {I V F : Type} [Field F] {m t : ℕ}

/-- Restrictions of all multipliers supported on a prescribed set of axes. -/
private def readings (r : Grid m m m → I → V) (D : Finset I) : Set (Grid m m m → F) :=
  {v | ∃ u : Table I V F, On D u ∧ u ∘ r = v}

variable [de : DecidableEq I] (e : Fin m ≃ V) (a b c : I) (base : I → V)

def pointThree (i : Grid m m m) : I → V :=
  Function.update (Function.update (Function.update base a (e i.1)) b (e i.2.1)) c (e i.2.2)

/-- Evaluate on the three chosen axes, keeping the remaining coordinates fixed. -/
def readThree : Table I V F →ₗ[F] (Grid m m m → F) where
  toFun T := T ∘ pointThree e a b c base
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
include hab hac hbc in
theorem readThree_inj {T U : Table I V F} (hT : On {a,b,c} T) (hU : On {a,b,c} U)
    (h : readThree e a b c base T = readThree e a b c base U) : T = U := by
  funext z
  let i : Grid m m m := (e.symm (z a), e.symm (z b), e.symm (z c))
  have hz : ∀ j ∈ ({a,b,c} : Finset I), pointThree e a b c base i j = z j := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl <;>
      simp [pointThree, i, Function.update_of_ne, hab, hac, hbc]
  exact (hT _ _ hz).symm.trans ((congrFun h i).trans (hU _ _ hz))

omit [Field F] in
include base in
private theorem readings_one (r : Grid m m m → I → V) (x : Grid m m m → Fin m)
    (hx : ∀ i, r i a = e (x i)) :
    readings (F := F) r {a} = Set.range (fun u : Fin m → F => fun i => u (x i)) := by
  ext v
  constructor
  · rintro ⟨u,hu,rfl⟩
    refine ⟨fun j => u (Function.update base a (e j)), ?_⟩
    funext i
    apply hu
    intro k hk
    rw [Finset.mem_singleton.mp hk, Function.update_self, hx]
  · rintro ⟨u,rfl⟩
    refine ⟨fun z => u (e.symm (z a)), ?_, ?_⟩
    · intro z w h; dsimp only; rw [h a (by simp)]
    · funext i; simp [hx]

omit [Field F] in
include base hab in
private theorem readings_two (r : Grid m m m → I → V) (x y : Grid m m m → Fin m)
    (hx : ∀ i, r i a = e (x i)) (hy : ∀ i, r i b = e (y i)) :
    readings (F := F) r {a,b} =
      Set.range (fun u : Fin m → Fin m → F => fun i => u (x i) (y i)) := by
  ext v
  constructor
  · rintro ⟨u,hu,rfl⟩
    refine ⟨fun j k => u (Function.update (Function.update base a (e j)) b (e k)), ?_⟩
    funext i
    apply hu
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · rw [Function.update_of_ne hab, Function.update_self, hx]
    · rw [Finset.mem_singleton.mp hk, Function.update_self, hy]
  · rintro ⟨u,rfl⟩
    refine ⟨fun z => u (e.symm (z a)) (e.symm (z b)), ?_, ?_⟩
    · intro z w h; dsimp only; rw [h a (by simp), h b (by simp)]
    · funext i; simp [hx, hy]

omit [Field F] in
private theorem free_cases {D : Finset I} (sub : D ⊆ {a,b,c}) :
    ((D = ∅ ∨ D = {c}) ∨ D = {b} ∨ D = {b,c}) ∨
      (D = {a} ∨ D = {a,c}) ∨ D = {a,b} ∨ D = {a,b,c} := by
  have hc : ({c} : Finset I).powerset = {∅,{c}} := by
    ext s
    simp only [Finset.mem_powerset, Finset.subset_singleton_iff, Finset.mem_insert,
      Finset.mem_singleton]
  simpa only [Finset.powerset_insert, hc, Finset.image_union, Finset.image_insert,
    Finset.image_singleton, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    show ∀ i : I, insert i (∅ : Finset I) = {i} by simp] using Finset.mem_powerset.mpr sub

include hab hac hbc in
private theorem read_slot (G : System {a,b,c} V F t)
    (proper : ∃ T, On {a,b,c} T ∧ T ∉ G.space) (j : Fin t) :
    ∃ s : Slot m m m F, s.terms =
      (readThree e a b c base (G.g j) * ·) '' readings (pointThree e a b c base) (G.D j) := by
  let r := pointThree e a b c base
  have hx (i) : r i a = e i.1 := by simp [r, pointThree, hab, hac]
  have hy (i) : r i b = e i.2.1 := by simp [r, pointThree, hbc]
  have hz (i) : r i c = e i.2.2 := Function.update_self _ _ _
  have one := readings_one (I := I) (F := F) e
  have two := readings_two (I := I) (F := F) e
  have dep := G.depends j
  rw [Subsingleton.elim (fun x y : I => propDecidable (x = y)) de] at dep
  let g := readThree e a b c base (G.g j)
  have hg : g ∈ readings r ({a,b,c} \ G.D j) := ⟨G.g j, dep, rfl⟩
  change ∃ s : Slot m m m F, s.terms = (g * ·) '' readings r (G.D j)
  rcases free_cases a b c (G.sub j) with ((hd | hd) | hd | hd) | (hd | hd) | hd | hd <;>
    rw [hd] at hg ⊢
  · refine ⟨.full g, ?_⟩
    ext v
    constructor
    · rintro ⟨d,rfl⟩
      refine ⟨fun _ => d, ⟨fun _ => d, fun _ _ _ => rfl, rfl⟩, ?_⟩
      funext i; exact mul_comm _ _
    · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
      refine ⟨u base, ?_⟩
      funext i
      exact (mul_comm _ _).trans (congrArg (g i * ·) (hu base (r i) (by simp)))
  · rw [show ({a,b,c} : Finset I) \ {c} = {a,b} by
          ext i; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]; grind,
        two a b base hab r _ _ hx hy] at hg
    obtain ⟨v,hv⟩ := hg
    refine ⟨.xy v, ?_⟩
    rw [← hv, one c base r _ hz, ← Set.range_comp]; rfl
  · rw [show ({a,b,c} : Finset I) \ {b} = {a,c} by
          ext i; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]; grind,
        two a c base hac r _ _ hx hz] at hg
    obtain ⟨v,hv⟩ := hg
    refine ⟨.xz v, ?_⟩
    rw [← hv, one b base r _ hy, ← Set.range_comp]; rfl
  · rw [show ({a,b,c} : Finset I) \ {b,c} = {a} by
          ext i; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]; grind,
        one a base r _ hx] at hg
    obtain ⟨v,hv⟩ := hg
    refine ⟨.x v, ?_⟩
    rw [← hv, two b c base hbc r _ _ hy hz, ← Set.range_comp]; rfl
  · rw [show ({a,b,c} : Finset I) \ {a} = {b,c} by
          ext i; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]; grind,
        two b c base hbc r _ _ hy hz] at hg
    obtain ⟨v,hv⟩ := hg
    refine ⟨.yz v, ?_⟩
    rw [← hv, one a base r _ hx, ← Set.range_comp]; rfl
  · rw [show ({a,b,c} : Finset I) \ {a,c} = {b} by
          ext i; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]; grind,
        one b base r _ hy] at hg
    obtain ⟨v,hv⟩ := hg
    refine ⟨.y v, ?_⟩
    rw [← hv, two a c base hac r _ _ hx hz, ← Set.range_comp]; rfl
  · rw [show ({a,b,c} : Finset I) \ {a,b} = {c} by
          ext i; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]; grind,
        one c base r _ hz] at hg
    obtain ⟨v,hv⟩ := hg
    refine ⟨.z v, ?_⟩
    rw [← hv, two a b base hab r _ _ hx hy, ← Set.range_comp]; rfl
  · -- With all axes free, a nonzero constant generator would span every supported table.
    rw [hd, Finset.sdiff_self] at dep
    have eq (z : I → V) : G.g j z = G.g j base := dep z base (by simp)
    have zero : G.g j base = 0 := by
      by_contra ne
      obtain ⟨T,hT,bad⟩ := proper
      apply bad
      have hm := G.term j (fun z => T z / G.g j base) (by
        rw [hd]; exact fun x y h => congrArg (· / G.g j base) (hT x y h))
      convert hm using 1
      funext z
      rw [Pi.mul_apply, eq z, mul_div_cancel₀ _ ne]
    have gz : g = 0 := funext fun i => (eq (r i)).trans zero
    refine ⟨.full 0, ?_⟩
    rw [gz]
    ext v
    constructor
    · rintro ⟨d,rfl⟩
      exact ⟨0, ⟨0, fun _ _ _ => rfl, rfl⟩, by simp⟩
    · rintro ⟨u,_,rfl⟩
      exact ⟨0, by simp⟩

include hab hac hbc in
/-- Reading preserves exactly the space generated by the corresponding fixed factors. -/
theorem read_slots (G : System {a,b,c} V F t) (proper : ∃ T, On {a,b,c} T ∧ T ∉ G.space) :
    ∃ s : Fin t → Slot m m m F, G.space.map (readThree e a b c base) = generated s := by
  choose s hs using read_slot e a b c base hab hac hbc G proper
  refine ⟨s, le_antisymm ?_ ((generated_le s _).mpr ?_)⟩
  · rintro _ ⟨T,hT,rfl⟩
    obtain ⟨u,hu,rfl⟩ := (G.mem T).mp hT
    rw [map_sum]
    refine Submodule.sum_mem _ fun i _ => term_mem s i ?_
    rw [hs i]
    exact ⟨_, ⟨u i, hu i, rfl⟩, rfl⟩
  · intro i T hT
    rw [hs i] at hT
    obtain ⟨_, ⟨u,hu,rfl⟩, rfl⟩ := hT
    exact ⟨_, G.term i u hu, rfl⟩

#check readThree
#print axioms readThree
#check readThree_inj
#print axioms readThree_inj
#check read_slots
#print axioms read_slots
end SliceCore.Block.TensorBasis
