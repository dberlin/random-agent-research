module

public import SplitBoundary
public import Mathlib.Data.Finset.Powerset

@[expose] public section

namespace GeodesicConsensus.Split
open Finset
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

private def chosen (x : Word I) := univ.filter fun i => x i = true

omit [DecidableEq I] in
private lemma size (x : Word I) : (chosen x).card = ones x := by
  rw [ones_card,Fintype.card_subtype]; rfl

private lemma read (X : Finset I) : chosen (fun i => decide (i ∈ X)) = X := by
  ext; simp [chosen]

omit [DecidableEq I] in
private lemma unique {x y : Word I} (eq : chosen x = chosen y) : x = y := by
  funext i
  have h : i ∈ chosen x ↔ i ∈ chosen y := by rw [eq]
  simpa [chosen] using h

theorem layer_count (I : Type) [Fintype I] (k : ℕ) :
    (layer I k).card = (Fintype.card I).choose k := by
  classical
  rw [← card_univ,← card_powersetCard]
  refine card_bij (fun x _ => chosen x) ?_ (fun _ _ _ _ h => unique h) ?_
  · intro x hx
    exact mem_powersetCard.mpr ⟨subset_univ _,(size x).trans (mem_layer.mp hx)⟩
  · intro X hX
    exact ⟨fun i => decide (i ∈ X),mem_layer.mpr (by rw [← size,read,(mem_powersetCard.mp hX).2]),read X⟩

private lemma intersection (R : Finset I) (x : Word I) : (chosen x ∩ R).card = red R x := by
  have e : chosen x ∩ R = R.filter fun i => x i = true := by ext; simp [chosen,and_comm]
  rw [e,red,card_filter]
  apply sum_congr rfl; intro i _; cases x i <;> rfl

/-- Split the actual selected set into red and nonred sites. -/
theorem atom_count (R : Finset I) {l k : ℕ} (h : l ≤ k) :
    ((layer I k).filter fun x => red R x = l).card =
      R.card.choose l * (Fintype.card I - R.card).choose (k-l) := by
  rw [← card_compl,← card_powersetCard,← card_powersetCard,← card_product]
  refine card_bij (fun x _ => (chosen x ∩ R,chosen x \ R)) ?_ ?_ ?_
  · intro x hx
    obtain ⟨u,v⟩ := mem_filter.mp hx
    have a := (intersection R x).trans v
    have b := (size x).trans (mem_layer.mp u)
    refine mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right,a⟩,mem_powersetCard.mpr ⟨?_,?_⟩⟩
    · intro i hi; exact mem_compl.mpr (mem_sdiff.mp hi).2
    · change (chosen x \ R).card = k - l
      rw [← b,← a,← card_sdiff_add_card_inter (chosen x) R,Nat.add_sub_cancel]
  · intro x _ y _ eq
    have a := congrArg Prod.fst eq
    have b := congrArg Prod.snd eq
    apply unique
    have join (S : Finset I) : S ∩ R ∪ S \ R = S := by
      ext; simp only [mem_union,mem_inter,mem_sdiff]; tauto
    exact (join (chosen x)).symm.trans ((congrArg₂ (· ∪ ·) a b).trans (join (chosen y)))
  · rintro ⟨A,B⟩ mem
    obtain ⟨ma,mb⟩ := mem_product.mp mem
    obtain ⟨sa,ca⟩ := mem_powersetCard.mp ma
    obtain ⟨sb,cb⟩ := mem_powersetCard.mp mb
    have dis : Disjoint A B := disjoint_left.mpr fun i ha hb => mem_compl.mp (sb hb) (sa ha)
    have a : (A ∪ B) ∩ R = A := by
      ext i; have p : i ∈ A → i ∈ R := @sa i
      have q : i ∈ B → i ∉ R := fun h => mem_compl.mp (sb h)
      simp only [mem_inter,mem_union]; tauto
    have b : (A ∪ B) \ R = B := by
      ext i; have p : i ∈ A → i ∈ R := @sa i
      have q : i ∈ B → i ∉ R := fun h => mem_compl.mp (sb h)
      simp only [mem_sdiff,mem_union]; tauto
    refine ⟨fun i => decide (i ∈ A ∪ B),mem_filter.mpr ⟨mem_layer.mpr ?_,?_⟩,?_⟩
    · rw [← size,read,card_union_of_disjoint dis,ca,cb,Nat.add_sub_of_le h]
    · rw [← intersection,read,a,ca]
    · rw [read,a,b]

/-- Total variation for the two empirical binary laws. -/
def variation (R : Finset I) (k : ℕ) (x : Word I) : ℝ :=
  |(Fintype.card I : ℝ) * red R x - k * (R.card : ℝ)| / (k * ((Fintype.card I : ℝ) - k))

theorem mean_variation (R : Finset I) (k : ℕ) (pos : 0 < Fintype.card I) :
    let q := Fintype.card I
    let l := k * R.card / q
    layerMean k (variation R k) =
      2 * ((R.card : ℝ) - l) * ((k : ℝ) - l) *
        (R.card.choose l * ((q-R.card).choose (k-l) : ℝ)) /
        (k * ((q : ℝ) - k)) / q.choose k := by
  intro q l
  have bound : l ≤ k := by
    have h : l * q ≤ k * R.card := (Nat.le_div_iff_mul_le pos).mp (le_refl l)
    exact Nat.le_of_mul_le_mul_right (h.trans (Nat.mul_le_mul_left k (card_le_univ R))) pos
  unfold layerMean variation
  simp only [div_eq_mul_inv,← sum_mul]
  rw [absolute_sum R k pos,atom_count R bound,layer_count,Nat.cast_mul]

end
end GeodesicConsensus.Split
