module

public import PachRefinePrice

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Matrix Finset Real
variable {d : ℕ} {B : Fin d → Mat d}

def fill (B : Fin d → Mat d) (S : Finset (Fin d)) (R : Mat d) (i : Fin d) :=
  if i ∈ S then B i+(1-(B i).trace) • R else 1

lemma fill_sum (B : Fin d → Mat d) (S : Finset (Fin d)) (R : Mat d) :
    (∑ i, if i ∈ S then B i+(1-(B i).trace) • R else R) =
      ∑ i ∈ S, B i + (1 - ∑ i ∈ S, B i).trace • R := by
  let f (i) := B i-(B i).trace • R
  have split (i) : (if i ∈ S then B i+(1-(B i).trace) • R else R) =
      (if i ∈ S then f i else 0)+R := by
    by_cases h : i ∈ S
    · rw [ite_eq_left h,ite_eq_left h,sub_smul,one_smul]
      unfold f; abel
    rw [ite_eq_right h,ite_eq_right h,zero_add]
  simp only [split,sum_add_distrib,Fintype.sum_ite_mem,sum_const,card_univ,Fintype.card_fin]
  unfold f
  rw [sum_sub_distrib,← Finset.sum_smul,trace_sub,trace_one,Fintype.card_fin,trace_sum,sub_smul,
    Nat.cast_smul_eq_nsmul]
  abel

lemma fill_cap (S : Finset (Fin d)) (pb : ∀ i, (B i).PosSemidef)
    (tr : ∀ i, (B i).trace ≤ 1) (iso : (1-∑ i, B i).PosSemidef) :
    let E := 1-∑ i ∈ S, B i
    E.PosSemidef ∧ (1-E).PosSemidef ∧ ((d-S.card:ℕ):ℝ) ≤ E.trace := by
  intro E
  have ps : (∑ i ∈ S, B i).PosSemidef := posSemidef_sum _ fun i _ => pb i
  have pc : (∑ i ∈ univ \ S, B i).PosSemidef := posSemidef_sum _ fun i _ => pb i
  have sum := sum_sdiff (f := B) (subset_univ S)
  rw [← sum,add_comm,← sub_sub] at iso
  refine ⟨by simpa only [E,sub_add_cancel] using iso.add pc,?_,?_⟩
  · simpa only [E,sub_sub_cancel] using ps
  have size := (card_le_univ S).trans_eq (Fintype.card_fin _)
  unfold E
  rw [trace_sub,trace_one,Fintype.card_fin,trace_sum,Nat.cast_sub size]
  exact sub_le_sub_left (by simpa using sum_le_sum (s := S) fun i _ => tr i) _

lemma marked_completion (S : Finset (Fin d)) (small : S.card < d) (pb : ∀ i, (B i).PosSemidef)
    (tr : ∀ i, (B i).trace ≤ 1) (iso : (1-∑ i, B i).PosSemidef) :
    ∃ R : Mat d, R.PosSemidef ∧ R.trace = 1 ∧ (1-((d-S.card:ℕ):ℝ) • R).PosSemidef ∧
      exp (-(S.card:ℝ))*((d-S.card).factorial:ℝ) ≤ mixed (fill B S R) := by
  let E := 1-∑ i ∈ S, B i
  obtain ⟨pe,cap,mass⟩ := fill_cap S pb tr iso
  have count : 0 < ((d-S.card:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt small
  have ep : 0 < E.trace := count.trans_le mass
  let R := E.trace⁻¹ • E
  have pr : R.PosSemidef := pe.smul (inv_nonneg.mpr ep.le)
  have unit : R.trace = 1 := by rw [show R = _ from rfl,trace_smul,smul_eq_mul,inv_mul_cancel₀ ep.ne']
  have size : (1-((d-S.card:ℕ):ℝ) • R).PosSemidef := by
    have price := pr.smul (sub_nonneg.mpr mass)
    have eq : E.trace • R = E := smul_inv_smul₀ ep.ne' E
    rw [sub_smul,eq] at price
    change (1-E).PosSemidef at cap
    simpa only [sub_add_sub_cancel] using cap.add price
  refine ⟨R,pr,unit,size,?_⟩
  let A (i) := if i ∈ S then B i+(1-(B i).trace) • R else R
  refine seed_price (Nat.zero_le _ |>.trans_lt small) S A (fill B S R) ?_ ?_ ?_ ?_
  · intro i
    by_cases h : i ∈ S
    · simpa only [A,ite_eq_left h] using (pb i).add (pr.smul (sub_nonneg.mpr (tr i)))
    simpa [A,h] using pr
  · intro i
    by_cases h : i ∈ S
    · simp only [A,ite_eq_left h,trace_add,trace_smul,unit,smul_eq_mul,mul_one]; ring
    simpa [A,h] using unit
  · unfold A
    rw [fill_sum,show (1-∑ i ∈ S, B i).trace • R = E from smul_inv_smul₀ ep.ne' E]
    unfold E; abel
  intro i
  by_cases h : i ∈ S
  · simp only [fill,A,ite_eq_left h,one_smul,sub_self]; exact PosSemidef.zero
  simpa only [fill,A,ite_eq_right h] using size

end PachSelection.Refine
