module

public import PachRefineMomentSpectralPrice
public import PachClip

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Real Matrix Finset
variable {d : ℕ}

def rate (lam : ℝ) (E J I : Finset (Fin d)) (i : Fin d) := if i ∈ E ∪ J ∪ Iᶜ then 1 else lam

lemma rate_bounds {lam : ℝ} (lp : 0 < lam) (lu : lam ≤ 1) (E J I : Finset (Fin d)) (i) :
    0 < rate lam E J I i ∧ lam ≤ rate lam E J I i ∧ rate lam E J I i ≤ 1 := by
  unfold rate
  split
  · exact ⟨zero_lt_one,lu,le_rfl⟩
  exact ⟨lp,le_rfl,lu⟩

lemma rate_sum {lam : ℝ} (lp : 0 < lam) (E J I : Finset (Fin d)) :
    ∑ i, rate lam E J I i ≤ (E.card:ℝ)+J.card+(d-I.card:ℕ)+(d:ℝ)*lam := by
  let S := E ∪ J ∪ Iᶜ
  have size : S.card ≤ E.card+J.card+(d-I.card) := by
    have h := card_union_le E J
    have g := card_union_le (E ∪ J) Iᶜ
    rw [card_compl,Fintype.card_fin] at g
    unfold S
    omega
  have price (i) : rate lam E J I i ≤ (if i ∈ S then 1 else 0)+lam := by
    unfold rate S
    split <;> linarith only [lp]
  refine (sum_le_sum (s := univ) fun i _ => price i).trans ?_
  rw [sum_add_distrib,Fintype.sum_ite_mem,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    mul_one,card_univ,Fintype.card_fin]
  exact add_le_add (by exact_mod_cast size) le_rfl

structure Clipping (E : Finset (Fin d)) (lam beta : ℝ) (z w : Vec d) : Prop where
  zp : ∀ i, 0 < z i
  wp : ∀ i, 0 < w i
  le : ∀ i, w i ≤ z i
  eq : ∀ i, w i = min (z i) (if i ∈ E then 1/lam else 1/beta)
  mass : ∑ i ∈ Eᶜ, w i = (d:ℝ)

lemma clipping {lam beta : ℝ} (lp : 0 < lam) (bp : 0 < beta) (bu : beta ≤ 1)
    (hd : 0 < d) (E : Finset (Fin d)) (room : d*beta ≤ d-(E.card:ℝ))
    (z : Vec d) (zp : ∀ i, 0 < z i) :
    ∃ r : ℝ, 0 < r ∧ ∃ w, Clipping E lam beta (fun i => r*z i) w := by
  obtain ⟨r,rp,u,eq,_,mass,_⟩ := clip_normalization hd z zp E bp bu room
  let w i := min (r*z i) (if i ∈ E then 1/lam else 1/beta)
  refine ⟨r,rp,w,fun i => mul_pos rp (zp i),fun i => lt_min (mul_pos rp (zp i)) ?_,
    fun _ => min_le_left _ _,fun _ => rfl,?_⟩
  · split <;> positivity
  refine (sum_congr rfl ?_).trans mass
  intro i hi
  simp only [w,eq,ite_eq_right (mem_compl.mp hi)]

end PachSelection.Refine
