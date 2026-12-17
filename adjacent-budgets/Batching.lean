module
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace Adjacent
open Finset
open scoped Classical
noncomputable section

variable {X J Ω Y : Type} [Fintype X] [Fintype J] [Fintype Ω] [Fintype Y]

/-- Count batches avoiding the exceptional set, including independent auxiliary coins. -/
theorem avoiding (B : Finset X) :
    (univ.filter fun u : (J → X) × Ω => ∀ j, u.1 j ∉ B).card ≤
      (Fintype.card X - B.card)^Fintype.card J * Fintype.card Ω := by
  let A := univ.filter fun u : (J → X) × Ω => ∀ j, u.1 j ∉ B
  let pack : A → (J → ↥(Bᶜ : Finset X)) × Ω := fun u =>
    (fun j => ⟨u.val.1 j,mem_compl.mpr ((mem_filter.mp u.property).2 j)⟩,u.val.2)
  have inj : Function.Injective pack := by
    intro u v h
    apply Subtype.ext
    apply Prod.ext
    · funext j
      exact congrArg Subtype.val (congrFun (congrArg Prod.fst h) j)
    · have e := congrArg Prod.snd h
      exact e
  have card := Fintype.card_le_of_injective pack inj
  rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,card_compl] at card
  exact card

/-- A successful batch must either avoid B, or yield a verified hit at some
position carrying an element of B. No independence of solver outputs is needed. -/
theorem batching (B : Finset X) (wins : Finset ((J → X) × Ω))
    (solved : ((J → X) × Ω) → J → Prop) (h : ℕ)
    (ok : ∀ u ∈ wins, ∀ j, u.1 j ∈ B → solved u j)
    (rare : ∀ x ∈ B, ∑ j : J, (univ.filter fun u : (J → X) × Ω => u.1 j = x ∧ solved u j).card ≤ h) :
    wins.card ≤ (Fintype.card X - B.card)^Fintype.card J * Fintype.card Ω + B.card * h := by
  let A := univ.filter fun u : (J → X) × Ω => ∀ j, u.1 j ∉ B
  let T := fun x j => univ.filter fun u : (J → X) × Ω => u.1 j = x ∧ solved u j
  have sub : wins ⊆ A ∪ B.biUnion (fun x => univ.biUnion (T x)) := by
    intro u hu
    by_cases ha : ∀ j, u.1 j ∉ B
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,ha⟩)
    obtain ⟨j,hj⟩ := not_forall.mp ha
    have hb := not_not.mp hj
    exact mem_union_right _ (mem_biUnion.mpr ⟨_,hb,mem_biUnion.mpr ⟨j,mem_univ _,
      mem_filter.mpr ⟨mem_univ _,rfl,ok u hu j hb⟩⟩⟩)
  refine (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add (avoiding B) (card_biUnion_le.trans ?_)))
  calc
    _ ≤ ∑ _ ∈ B, h := sum_le_sum fun x hx => card_biUnion_le.trans (rare x hx)
    _ = _ := sum_const_nat (fun _ _ => rfl)

/-- Restrict the target fiber to as many seeds as first-hash buckets. Z counts
retained seeds. Pairwise independence supplies the two displayed moments. -/
theorem isolate (Z : Ω → ℕ) (bad : Finset Ω)
    (first : ∑ t, Z t = Fintype.card Ω)
    (second : ∑ t, Z t * Z t ≤ 2 * Fintype.card Ω)
    (other : 8 * bad.card ≤ Fintype.card Ω) :
    3 * Fintype.card Ω ≤ 8 * ((univ.filter fun t => 0 < Z t) \ bad).card := by
  have pt : ∀ k : ℕ, 3*k ≤ 2*(if 0 < k then 1 else 0) + k*k := by
    intro k
    by_cases hk : 3 ≤ k
    · exact (Nat.mul_le_mul_right k hk).trans (Nat.le_add_left ..)
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  have total := sum_le_sum (s := univ) (fun t _ => pt (Z t))
  rw [← mul_sum,first,sum_add_distrib,← mul_sum,sum_boole,Nat.cast_id] at total
  have part := card_sdiff_add_card_inter (univ.filter fun t => 0 < Z t) bad
  have bound : ((univ.filter fun t => 0 < Z t) ∩ bad).card ≤ bad.card :=
    card_le_card inter_subset_right
  omega

omit [Fintype X] [Fintype Y] in
/-- An isolated target is the unique possible output at each public query.
Each contributing fiber has size at most L; only the bad queries incur loss. -/
theorem density (source : Finset X) (bad : Finset Y) (query : X → Y) (L : ℕ)
    (maps : ∀ x ∈ source, query x ∈ bad)
    (bound : ∀ y ∈ bad, (source.filter fun x => query x = y).card ≤ L) :
    source.card ≤ bad.card * L := by
  let fiber := fun y => source.filter fun x => query x = y
  have sub : source ⊆ bad.biUnion fiber := fun x hx =>
    mem_biUnion.mpr ⟨query x,maps x hx,mem_filter.mpr ⟨hx,rfl⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _ ∈ bad, L := sum_le_sum bound
    _ = _ := sum_const_nat (fun _ _ => rfl)

#print axioms batching
#print axioms isolate
#print axioms density
end
end Adjacent
