module

public import PachRefineMomentTop

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Real Matrix Finset WithLp
variable {d : ℕ}

def remnant (R K : Finset (Fin d)) := univ \ (R ∪ K)

lemma sum_three (R K : Finset (Fin d)) (dis : Disjoint R K) (f : Vec d) :
    (∑ i, f i) = (∑ i ∈ R, f i)+(∑ i ∈ K, f i)+∑ i ∈ remnant R K, f i := by
  rw [← sum_union dis,add_comm,remnant,sum_sdiff (subset_univ _)]

lemma remnant_card {R K : Finset (Fin d)} (dis : Disjoint R K) :
    (remnant R K).card = d - (R.card+K.card) := by
  rw [remnant,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
    card_union_of_disjoint dis]

lemma slot_price {A Y : Mat d} {v : Fin d → Vec d} {w : Vec d} {I K : Finset (Fin d)}
    (ha : A.IsHermitian) (hy : Y.PosSemidef) (le : (A-Y).PosSemidef)
    (ki : K ⊆ I) (norm : ∀ i ∈ I \ K, ‖toLp 2 (v i)‖ ≤ 1) (wp : ∀ i, 0 < w i)
    (keep : (Y-∑ i ∈ K, w i • vecMulVec (v i) (v i)).PosSemidef)
    {G lam : ℝ} (pos : exp G ≤ (rowGram v I).det) (lp : 0 < lam)
    (cut : ℝ) (size : (bottom ha cut).card+K.card ≤ d)
    (floor : Vec d) (floorOK : ∀ i ∈ remnant (bottom ha cut) (topSlots d K.card),
      0 < floor i ∧ floor i ≤ 1 ∧ floor i ≤ sorted ha i) :
    let L := bottom ha cut
    G+(∑ i ∈ K, log (w i))-lam*Y.trace+(∑ i ∈ remnant L (topSlots d K.card), log (floor i))-
      lam*d+(∑ i, log (charge lam L i (sorted ha i))) ≤ ∑ i, log (sorted ha i) := by
  intro L
  let U := topSlots d K.card
  let V := remnant L U
  have dis := top_clear ha cut size
  have debit : lam*(∑ i ∈ V, floor i) ≤ lam*d := by
    apply mul_le_mul_of_nonneg_left _ lp.le
    have cap := sum_le_sum (s := V) fun i hi => (floorOK i hi).2.1
    rw [sum_const,nsmul_eq_mul,mul_one] at cap
    exact cap.trans (Nat.cast_le.mpr ((card_le_univ V).trans_eq (Fintype.card_fin _)))
  have mid := sum_le_sum (s := V) fun i hi =>
    log_ratio_lower lp (floorOK i hi).1 (floorOK i hi).2.2
  rw [sum_sub_distrib,← Finset.mul_sum] at mid
  have high := top_credit ha hy le ki norm wp keep pos lp
  let f i := log (sorted ha i)-log (charge lam L i (sorted ha i))
  let g i := residualLog lam (sorted ha i)
  have lo : ∑ i ∈ L, f i = 0 := sum_eq_zero fun i hi => by simp [f,charge,hi]
  have off (S : Finset (Fin d)) (sub : ∀ i ∈ S, i ∉ L) : (∑ i ∈ S, f i) = ∑ i ∈ S, g i := by
    refine sum_congr rfl fun i hi => ?_
    simp only [f,g,residualLog,charge,ite_eq_right (sub i hi)]
  have eq := sum_three L U dis f
  rw [lo,zero_add,off U (fun _ hi => disjoint_left.mp dis.symm hi),
    off V (fun _ hi h => (mem_sdiff.mp hi).2 (mem_union_left _ h))] at eq
  change (∑ i, (log (sorted ha i)-log (charge lam L i (sorted ha i)))) = _ at eq
  rw [sum_sub_distrib] at eq
  change G+(∑ i ∈ K, log (w i))-lam*Y.trace ≤ ∑ i ∈ U, g i at high
  change (∑ i ∈ V, log (floor i))-lam*(∑ i ∈ V, floor i) ≤ ∑ i ∈ V, g i at mid
  dsimp only [V,U,g] at eq mid high debit
  linarith only [high,mid,eq,debit]

end PachSelection.Refine
