module

public import HiddenMedoid
public import ErosionRates
public import PairScore

@[expose] public section
noncomputable section
namespace LeakyCovers.HiddenMedoid
open FacetErosion
open scoped Classical

variable {I Z G Ω : Type*} [Fintype I] [DecidableEq I] [Fintype Z] [Fintype Ω]
variable {q h K H : ℕ}

/-- All minimizers are valid; neither the objective nor its minimizers use a cover. -/
def Guarantee (D : Ω → Finset I) (f : Z → (I → Bool) → G) (q cap : ℕ) (e : Z → ℝ) : Prop :=
  let P := fun ω => liftTable f (D ω)
  Fintype.card Ω ≤ cap ∧ (∀ ω, (D ω).card = q) ∧
    (∃ i, ∀ j, score P i ≤ score P j) ∧
    ∀ i, (∀ j, score P i ≤ score P j) → disagreement (P i) (Function.uncurry f) ≤ 2 * avg e

private theorem assemble {D : Ω → Finset I} {δ : ℝ} {cap : ℕ}
    (ne : Nonempty Ω) (card : Fintype.card Ω ≤ cap) (menu : Menu D q H h δ) (hd : 0 ≤ δ)
    (hp : 0 < H) (hm : H ≤ Fintype.card I) (hk : 1 ≤ K)
    (f : Z → (I → Bool) → G) (e : Z → ℝ)
    (col : ∀ z, Column (f z) K (menuPrice (Fintype.card I) K q H h δ) (e z)) :
    Guarantee D f q cap e :=
  ⟨card, menu.size, exists_medoid _, hidden menu hd hp hm hk f e col⟩

/-- Integer comparisons suffice to select a single function on the whole cube. -/
theorem Guarantee.integer_choice {D : Ω → Finset I} {f : Z → (I → Bool) → Bool}
    {cap s : ℕ} {e : Z → ℝ} (g : Guarantee D f q cap e) (hz : Fintype.card Z = 2^s) :
    let cost := fun i => ∑ j, PairScore.count f (D j) (D i)
    (∃ i, ∀ j, cost i ≤ cost j) ∧ ∀ i, (∀ j, cost i ≤ cost j) →
      disagreement (liftTable f (D i)) (Function.uncurry f) ≤ 2 * avg e := by
  obtain ⟨_,_,⟨i,best⟩,sound⟩ := g
  exact ⟨⟨i,fun j => (PairScore.score_le_iff hz f D i j).mp (best j)⟩,
    fun k hk => sound k fun j => (PairScore.score_le_iff hz f D k j).mpr (hk j)⟩

variable [Field I]

/-- The uniform multiset is chosen before the outer assignment or any votes. -/
theorem field_cut (nodes : Fin q ↪ I) (hh : 1 ≤ h) (room : 2*q.choose 2 ≤ Fintype.card I) (H : ℕ) :
    Menu (fun c : FieldMenu.Kept nodes h => FieldMenu.cut nodes c) q H h
      (2 * (q.choose (h+1) : ℝ) * ((H:ℝ) / Fintype.card I)^(h+1)) :=
  by
    obtain ⟨_,_,size,marg,head⟩ := FieldMenu.field_menu nodes hh room
    refine ⟨size, fun i => ?_, fun A ha => ?_⟩
    · rw [ErosionRates.prob_filter]; exact marg i
    · rw [ErosionRates.prob_filter]; exact head H A ha

/-- Specialization to actual degree-h coefficient lists after collision filtering.
`FieldMenu.nodes_exist` supplies the nodes from the same collision budget. -/
theorem field_hidden (nodes : Fin q ↪ I) (hh : 1 ≤ h) (room : 2*q.choose 2 ≤ Fintype.card I)
    (hp : 0 < H) (hm : H ≤ Fintype.card I) (hk : 1 ≤ K)
    (f : Z → (I → Bool) → G) (e : Z → ℝ)
    (col : ∀ z, Column (f z) K (menuPrice (Fintype.card I) K q H h
      (2 * (q.choose (h+1) : ℝ) * ((H:ℝ) / Fintype.card I)^(h+1))) (e z)) :
    Guarantee (fun c : FieldMenu.Kept nodes h => FieldMenu.cut nodes c) f q ((Fintype.card I)^(h+1)) e :=
  assemble (FieldMenu.kept_nonempty nodes hh room) (FieldMenu.survival nodes hh room).2
    (field_cut nodes hh room H) (by positivity) hp hm hk f e col

#print Guarantee
#check Guarantee.integer_choice
#print axioms Guarantee.integer_choice
#check field_cut
#print axioms field_cut
#check field_hidden
#print axioms field_hidden
end LeakyCovers.HiddenMedoid
