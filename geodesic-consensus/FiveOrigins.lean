module

public import OriginSharp

@[expose] public section

namespace GeodesicConsensus.Origins
open Finset Lanes
open scoped Classical

variable {I : Type} [DecidableEq I]

def GoodPair (f : Finset I → Bool) (X : Finset I) : Prop :=
  ∃ Y Z : Finset I, Y.card = 2 ∧ Z.card = 2 ∧ (X \ Y).card = 1 ∧ (Y \ Z).card = 1 ∧
    Disjoint X Z ∧ f X = f Y ∧ f X = f Z

noncomputable def pairStarts [Fintype I] (f : Finset I → Bool) :=
  (powersetCard 2 univ).filter (GoodPair f)

namespace Five
open Check

private def edge : ℕ → Finset (Fin 5)
  | 0 => {0,1} | 1 => {0,2} | 2 => {0,3} | 3 => {0,4}
  | 4 => {1,2} | 5 => {1,3} | 6 => {1,4}
  | 7 => {2,3} | 8 => {2,4} | _ => {3,4}

private theorem edges : (List.range 10).all (fun x => (edge x).card == 2 &&
    (List.range 10).all fun y => decide (edge x = edge y) == decide (x = y)) = true := by
  decide +kernel

private lemma edge_ok {x : ℕ} (hx : x < 10) :
    (edge x).card = 2 ∧ ∀ y < 10, edge x = edge y ↔ x = y := by
  simpa [List.all_eq_true] using List.all_eq_true.mp edges x (List.mem_range.mpr hx)

private def hits (x : ℕ) := merge (List.range 10) fun y => merge (List.range 10) fun z =>
  if (edge x \ edge y).card = 1 ∧ (edge y \ edge z).card = 1 ∧ Disjoint (edge x) (edge z) then
    full 1024 ^^^ ((variableMask 10 x ^^^ variableMask 10 y) ||| (variableMask 10 x ^^^ variableMask 10 z))
  else 0

private def masks := (List.range 10).map hits

/-- The accepting counter values are 6, 7, 8, 9, 10. -/
private def six : List ℕ → ℕ
  | _ :: b :: c :: rest => (b &&& c) ||| rest.headD 0
  | _ => 0

set_option maxHeartbeats 1200000 in
private theorem checked : six (Lanes.count masks) = full 1024 := by decide +kernel

private lemma lower (k : ℕ) (hk : k < 1024) :
    6 ≤ (masks.map fun x => (x.testBit k).toNat).sum := by
  have ok : (six (Lanes.count masks)).testBit k = true := by rw [checked]; exact full_bit hk
  rw [← count_value]
  generalize Lanes.count masks = l at *
  match l with
  | _ :: b :: c :: rest =>
    have head : ((rest.headD 0).testBit k).toNat ≤ value k rest := by cases rest <;> simp [List.headD,value]
    simp only [six,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true] at ok
    simp only [value]
    rcases ok with ⟨hb,hc⟩|h
    · rw [hb,hc]; simp; omega
    · rw [h] at head; simp at head; omega
  | [] | [_] | [_,_] => simp [six] at ok

private def vertex (e : Fin 5 → I) (x : ℕ) := (edge x).image e

private lemma hit {e : Fin 5 → I} (inj : Function.Injective e) (f : Finset I → Bool)
    {k : ℕ} (hk : k < 1024) (col : ∀ i < 10, (variableMask 10 i).testBit k = f (vertex e i))
    {x : ℕ} (hx : x < 10) (ok : (hits x).testBit k = true) : GoodPair f (vertex e x) := by
  unfold hits at ok
  rw [mem_merge] at ok
  obtain ⟨y,hy,ok⟩ := ok
  rw [mem_merge] at ok
  obtain ⟨z,hz,ok⟩ := ok
  have a := List.mem_range.mp hy
  have b := List.mem_range.mp hz
  split at ok
  · rename_i path
    simp only [Nat.testBit_xor,Nat.testBit_or,full_bit hk,col x hx,col y a,col z b] at ok
    refine ⟨vertex e y,vertex e z,?_,?_,?_,?_,?_,?_⟩
    · exact (card_image_of_injective _ inj).trans (edge_ok a).1
    · exact (card_image_of_injective _ inj).trans (edge_ok b).1
    · unfold vertex; rw [← image_sdiff _ _ inj,card_image_of_injective _ inj]; exact path.1
    · unfold vertex; rw [← image_sdiff _ _ inj,card_image_of_injective _ inj]; exact path.2.1
    · apply disjoint_left.mpr
      intro i hi hj
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
      obtain ⟨v,hv,eq⟩ := mem_image.mp hj
      exact disjoint_left.mp path.2.2 hu (inj eq ▸ hv)
    · revert ok
      cases f (vertex e x) <;> cases f (vertex e y) <;> cases f (vertex e z) <;> decide
  · simp at ok

private lemma sum_hits (k : ℕ) (n : ℕ) :
    ((List.range n).map fun i => ((hits i).testBit k).toNat).sum =
      ∑ i ∈ range n, ((hits i).testBit k).toNat := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,sum_range_succ,ih]

/-- Six of the ten pairs start a monochromatic two-swap geodesic, at least. -/
theorem pair_origins [Fintype I] (five : Fintype.card I = 5) (f : Finset I → Bool) :
    6 ≤ (pairStarts f).card := by
  let e := (Fintype.equivFinOfCardEq five).symm
  obtain ⟨k,hk,col⟩ := covers 10 (fun i => f (vertex e i))
  have many := lower k hk
  simp only [masks,List.map_map,Function.comp_def,sum_hits] at many
  let S := (range 10).filter (fun i => GoodPair f (vertex e i))
  have bound : 6 ≤ S.card := by
    have eq : S.card = ∑ i ∈ range 10, if GoodPair f (vertex e i) then 1 else 0 := by
      simp [S]
    rw [eq]
    refine many.trans (sum_le_sum ?_)
    intro i hi
    cases ok : (hits i).testBit k with
    | false => exact Nat.zero_le _
    | true => simp [hit e.injective f hk col (mem_range.mp hi) ok]
  have sub : S.image (vertex e) ⊆ pairStarts f := by
    intro X hX
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hX
    obtain ⟨lt,good⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
      (card_image_of_injective _ e.injective).trans (edge_ok (mem_range.mp lt)).1⟩,good⟩
  have distinct : Set.InjOn (vertex e) S := by
    intro i hi j hj eq
    exact ((edge_ok (mem_range.mp (mem_filter.mp hi).1)).2 j (mem_range.mp (mem_filter.mp hj).1)).mp
      (image_injective e.injective eq)
  exact bound.trans ((card_image_iff.mpr distinct).symm.le.trans (card_le_card sub))

end Five
end GeodesicConsensus.Origins
