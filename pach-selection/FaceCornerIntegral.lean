module

public import FaceCornerComparison

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Disphenoid
open Finset Real FacetWeights
variable {ι : Type} [DecidableEq ι] {I : Finset ι} {A B : ArrayOn ι} {i j k l : ι}
variable {s u v x y z : ℝ}

/-- The integrand from the endpoint test, scaled by `2/π`; the parameter
is the actual displacement from regular, not the fraction of `5.16s`. -/
def integrand (s u : ℝ) :=
  2 * rate (s+u) (s+u) (s-1.735*u) - 1.735 * rate (s-1.735*u) (s+u) (s+u)

lemma pair_rates (h : Quad I i j k l) (p : Pattern A i j k l x y z) (hp : Positive I A) :
    factor I A i j = rate x y z ∧ factor I A k l = rate x y z := by
  have hi : i ∈ I := by simp [h.eq]
  have hj : j ∈ I := by simp [h.eq]
  have hk : k ∈ I := by simp [h.eq]
  have hl : l ∈ I := by simp [h.eq]
  exact ⟨(factor_eq (plackett ι) hp h.card hi hj hk hl h.hij h.hki.symm h.hli.symm h.hkj.symm
    h.hlj.symm h.hlk.symm p.diag p.ij p.kl p.ik p.jl p.il p.jk).2.2,
    (factor_eq (plackett ι) hp h.card hk hl hi hj h.hlk.symm h.hki h.hkj h.hli h.hlj h.hij
      p.diag p.kl p.ij ((p.symm k i).trans p.ik) ((p.symm l j).trans p.jl)
      ((p.symm k j).trans p.jk) ((p.symm l i).trans p.il)).2.2⟩

omit [DecidableEq ι] in
lemma segment_pattern (ha : Pattern A i j k l (s+u) (s+u) (s-1.735*u))
    (hb : Pattern B i j k l (s+v) (s+v) (s-1.735*v)) (t : ℝ) :
    Pattern (segment A B t) i j k l (s+(u+t*(v-u))) (s+(u+t*(v-u))) (s-1.735*(u+t*(v-u))) := by
  constructor
  · intro a b; rw [segment,segment,ha.symm a b,hb.symm a b]
  · intro a; rw [segment,ha.diag,hb.diag]; ring
  · rw [segment,ha.ij,hb.ij]; ring
  · rw [segment,ha.kl,hb.kl]; ring
  · rw [segment,ha.ik,hb.ik]; ring
  · rw [segment,ha.jl,hb.jl]; ring
  · rw [segment,ha.il,hb.il]; ring
  · rw [segment,ha.jk,hb.jk]; ring

lemma cell (h : Quad I i j k l) (ha : Pattern A i j k l (s+u) (s+u) (s-1.735*u))
    (hb : Pattern B i j k l (s+v) (s+v) (s-1.735*v))
    (hs : 0 < s) (hs' : s ≤ 0.04) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 5.16*s)
    {m : ℝ} (hm : ∀ w ∈ Set.Icc u v, m ≤ integrand s w) :
    2*(v-u)*m ≤ dropAt I B - dropAt I A := by
  have hA := positive h ha (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have hB := positive h hb (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have hd (a : ι) : A a a = B a a := (ha.diag a).trans (hb.diag a).symm
  obtain ⟨t,ht,he⟩ := plackett_mvt (plackett ι) hA hB (fun a _ => hd a)
  have hp := positive_segment hA hB ht
  have p := segment_pattern ha hb t
  have h₁ := pair_rates h p hp
  have h₂ := pair_rates h.rotate p.rotate hp
  have h₃ := pair_rates h.rotate.rotate p.rotate.rotate hp
  rw [rate_tail] at h₂
  have hd' := edgeSum_four h.hij h.hki h.hkj h.hl h.eq ha.symm hb.symm p.symm hd
  rw [h₁.1,h₁.2,h₂.1,factor_swap (p.symm j l),h₂.2,h₃.1,h₃.2,
    ha.ij,ha.ik,ha.jk,ha.il,ha.jl,ha.kl,hb.ij,hb.ik,hb.jk,hb.il,hb.jl,hb.kl] at hd'
  have hw : u+t*(v-u) ∈ Set.Icc u v := by
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg ht.1.le (sub_nonneg.mpr huv))
    · linarith only [mul_le_of_le_one_left (sub_nonneg.mpr huv) ht.2.le]
  have hh := mul_le_mul_of_nonneg_left (hm _ hw) (sub_nonneg.mpr huv)
  unfold integrand at hh
  unfold dropAt
  linarith only [hh,he,hd']

/-- A finite arithmetic certificate can give lower bounds on a mesh that
ends inside the last original cell. The endpoint angle follows by summing
the Plackett inequalities, even if some cell bounds are negative. -/
def Mesh (s t : ℝ) : Prop := ∃ (N : ℕ) (u m : ℕ → ℝ), u 0 = 0 ∧ u N = t ∧
  (∀ i ≤ N, u i ∈ Set.Icc 0 t) ∧ (∀ i < N, u i ≤ u (i+1)) ∧
  (∀ i < N, ∀ w ∈ Set.Icc (u i) (u (i+1)), m i ≤ integrand s w) ∧
  0 < ∑ i ∈ range N, (u (i+1)-u i)*m i

variable {n : ℕ}
local notation "idx" => Fin (n+2)

theorem of_mesh {I : Finset idx} {i j k l : idx} (h : Quad I i j k l)
    (hs' : FacetWeights.s n ≤ 0.04) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 5.16*FacetWeights.s n)
    (hmesh : Mesh (FacetWeights.s n) t) :
    probability I (model i j k l (FacetWeights.s n+t) (FacetWeights.s n+t)
      (FacetWeights.s n-1.735*t)) < regularAngle I := by
  let a := FacetWeights.s n
  have ha : 0 < a := by unfold a FacetWeights.s; positivity
  let path (v : ℝ) := if v = 0 then regular n else model i j k l (a+v) (a+v) (a-1.735*v)
  have hp (v : ℝ) : Pattern (path v) i j k l (a+v) (a+v) (a-1.735*v) := by
    unfold path
    split_ifs with he
    · subst v
      simp only [mul_zero,sub_zero,add_zero]
      exact ⟨regular_symm,by simp [regular],ite_eq_right h.hij,ite_eq_right h.hlk.symm,
        ite_eq_right h.hki.symm,ite_eq_right h.hlj.symm,ite_eq_right h.hli.symm,ite_eq_right h.hkj.symm⟩
    · exact model_pattern h _ _ _
  obtain ⟨N,u,m,h₀,hN,hu,hm,hl,hsum⟩ := hmesh
  have hb (b : ℕ) (hb : b ∈ range N) : 2*((u (b+1)-u b)*m b) ≤
      dropAt I (path (u (b+1))) - dropAt I (path (u b)) := by
    have hb' := mem_range.mp hb
    rw [← mul_assoc]
    exact cell h (hp _) (hp _) ha hs' (hu b hb'.le).1 (hm b hb')
      ((hu (b+1) hb').2.trans ht') (hl b hb')
  have htotal := sum_le_sum hb
  rw [← mul_sum,sum_range_sub (fun j => dropAt I (path (u j))),h₀,hN] at htotal
  have hh := (mul_pos (by norm_num : (0:ℝ)<2) hsum).trans_le htotal
  simp only [path,ite_eq_right ht.ne',ite_true,dropAt] at hh
  have hr : ratio I (model i j k l (a+t) (a+t) (a-1.735*t)) < ratio I (regular n) := by
    apply lt_of_mul_lt_mul_left _ Real.pi_pos.le
    linarith only [hh]
  exact lt_of_mul_lt_mul_left hr (by positivity : 0 ≤ (2:ℝ)^I.card)

end PachSelection.Orthant.Disphenoid
