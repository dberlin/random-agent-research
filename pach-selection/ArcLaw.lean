module

public import ArcLinear

@[expose] public section
noncomputable section
namespace PachSelection.Spherical.Arc
open Real Set MeasureTheory Matrix Orthant

lemma mass_formula {x : ℝ} (hx : x ∈ Icc 0 π) : 2*π*mass x = x := by
  have endpt : mass π = 1/2 := by rw [mass,end_ray,antipodal (nonzero _)]
  apply sub_eq_zero.mp
  apply le_antisymm
  · exact maximum_zero (f:=fun t => 2*π*mass t-t)
      (by have := mass_continuous; fun_prop) (by rw [endpt]; ring)
      (fun s t hs ht h => by rw [mass_add hs ht h]; ring) hx
  · apply neg_nonpos.mp
    exact maximum_zero (f:=fun t => -(2*π*mass t-t))
      (by have := mass_continuous; fun_prop) (by rw [endpt]; ring)
      (fun s t hs ht h => by rw [mass_add hs ht h]; ring) hx

variable {κ : Type} [Fintype κ] {u v : κ → ℝ}

lemma unit_range (a : u ⬝ᵥ u = 1) (b : v ⬝ᵥ v = 1) : -1 ≤ u ⬝ᵥ v ∧ u ⬝ᵥ v ≤ 1 := by
  have f (w : κ → ℝ) : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have p := f (u+v)
  have q := f (u-v)
  simp only [add_dotProduct,dotProduct_add,sub_dotProduct,dotProduct_sub,a,b,dotProduct_comm v u] at p q
  constructor <;> linarith

/-- Directed transition probability for any pair of Gaussian signs.
    This includes parallel and antipodal rows. -/
theorem transition (a : u ⬝ᵥ u = 1) (b : v ⬝ᵥ v = 1) :
    2*π*drop u v = arccos (u ⬝ᵥ v) := by
  let θ := arccos (u ⬝ᵥ v)
  have e : drop u v = mass θ := by
    obtain ⟨lo,hi⟩ := unit_range a b
    refine transport (a.trans (unit 0).symm) (b.trans (unit θ).symm) ?_
    rw [dot,zero_sub,cos_neg]
    exact (cos_arccos lo hi).symm
  rw [e]
  exact mass_formula ⟨arccos_nonneg _,arccos_le_pi _⟩

private lemma cycle (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (if 0<a then (1:ℝ) else 0) * (if 0<b then 1 else 0) * (if 0<c then 1 else 0) +
    (if a<0 then 1 else 0) * (if b<0 then 1 else 0) * (if c<0 then 1 else 0) +
    (if 0<a then 1 else 0) * (if b<0 then 1 else 0) +
    (if 0<b then 1 else 0) * (if c<0 then 1 else 0) +
    (if 0<c then 1 else 0) * (if a<0 then 1 else 0) = 1 := by
  rcases ha.lt_or_gt with p|p <;> rcases hb.lt_or_gt with q|q <;> rcases hc.lt_or_gt with r|r <;>
    norm_num [p,q,r,not_lt.mpr p.le,not_lt.mpr q.le,not_lt.mpr r.le]

variable {ι : Type} [DecidableEq ι] {i j k : ι}

lemma cycle_masks (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) (w : ι → κ → ℝ) (x : κ → ℝ)
    (a : w i ⬝ᵥ x ≠ 0) (b : w j ⬝ᵥ x ≠ 0) (c : w k ⬝ᵥ x ≠ 0) :
    mask {i,j,k} w x + mask {i,j,k} (-w) x + cut (w i) (w j) x +
      cut (w j) (w k) x + cut (w k) (w i) x = 1 := by
  simp only [mask,Finset.prod_insert (show i ∉ ({j,k} : Finset ι) by simp [hij,hki.symm]),
    Finset.prod_insert (show j ∉ ({k} : Finset ι) by simp [hkj.symm]),Finset.prod_singleton,
    Pi.neg_apply,neg_dotProduct,neg_pos,cut_eq,← mul_assoc]
  exact cycle _ _ _ a b c

end PachSelection.Spherical.Arc
