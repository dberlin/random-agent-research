module

public import PromiseEndpointBridge

@[expose] public section
noncomputable section
namespace PartialComposition.Endpoint
open Finset Spectral Real Unbounded
open scoped Classical
variable {I Ω : Type} [Fintype Ω] {B : Bits I Ω} {g : Promise Ω}

lemma slow_bridge (B : Bits I Ω) (h : Unbounded.Nonconstant g) :
    ∃ row, Bridge B g π row := by
  obtain ⟨a,ha⟩ := h false
  obtain ⟨b,hb⟩ := h true
  let row := fun (u : ℝ) (x : Ω) =>
    (if a = x then (1+cos u)/2 else 0) + (if b = x then (1-cos u)/2 else 0)
  have test (u : ℝ) (f : V Ω) : mean (row u) f =
      (f a + f b)/2 + cos u*((f a-f b)/2) := by
    simp only [mean,row,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq,mem_univ,ite_true]
    ring
  refine ⟨row,pi_pos,?_,?_,?_,?_,?_,?_⟩
  · intro u x
    apply add_nonneg
    · split <;> linarith only [neg_one_le_cos u]
    split <;> linarith only [cos_le_one u]
  · intro u
    have e := test u (fun _ => 1)
    simp only [mean,mul_one] at e
    linarith only [e]
  · intro u x bad
    have na : a ≠ x := fun eq => by rw [← eq,ha] at bad; contradiction
    have nb : b ≠ x := fun eq => by rw [← eq,hb] at bad; contradiction
    simp [row,na,nb]
  · intro x bad
    have na : a ≠ x := fun eq => bad (eq ▸ ha)
    simp [row,na]
  · intro x bad
    have nb : b ≠ x := fun eq => bad (eq ▸ hb)
    simp [row,nb]
  intro d f deg
  simp only [test]
  by_cases zero : d = 0
  · subst d
    obtain ⟨c,e⟩ := deg.zero_const
    simp only [e,sub_self,zero_div,mul_zero,add_zero]
    exact .const _
  have cosine : Trig d (fun t => cos t) := by
    simpa only [Int.cast_one,one_mul] using Trig.cos (d:=d) 1 (by simp; omega)
  exact (Trig.const _).add (cosine.scale _)

/-- A u-priced path for every nonconstant partial inner function, with no
global requirement on the polynomial witnessing its unbounded degree. -/
theorem promise_bridge [Fintype I] (B : Bits I Ω) (h : Unbounded.Nonconstant g) :
    ∃ time row, Bridge B g time row ∧ time*udeg B g (1/3) ≤ π*(4*3^36) := by
  let u := udeg B g (1/3)
  let C : ℕ := 2*3^36
  have cp : 0 < C := by unfold C; positivity
  by_cases small : u ≤ C
  · obtain ⟨row,proof⟩ := slow_bridge B h
    refine ⟨π,row,proof,mul_le_mul_of_nonneg_left ?_ pi_pos.le⟩
    exact_mod_cast (show u ≤ 4*3^36 by unfold C at small; omega)
  let r := (u-1)/C
  have hr : 0 < r := (Nat.le_div_iff_mul_le cp).mpr (by simp; omega)
  have price : 3^36*(2*r) < u := by
    have fit := Nat.div_mul_le_self (u-1) C
    change r*C ≤ u-1 at fit
    unfold C at fit small
    rw [← mul_assoc,mul_comm (3^36*2)]
    norm_num at fit ⊢
    omega
  obtain ⟨α,β,law⟩ := oriented_laws (B:=B) (g:=g) (r:=r) price
  obtain ⟨time,row,bridge,limit⟩ := bridge_of_laws law hr
  have cap : u ≤ r*(4*3^36) := by
    have high : u-1 < (r+1)*C := (Nat.div_lt_iff_lt_mul cp).mp (Nat.lt_succ_self r)
    rw [add_mul,one_mul] at high
    unfold C at high
    omega
  refine ⟨time,row,bridge,?_⟩
  have le : (u:ℝ) ≤ r*(4*3^36:ℝ) := by exact_mod_cast cap
  exact (mul_le_mul_of_nonneg_left le bridge.positive.le).trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right limit (by positivity))

end PartialComposition.Endpoint
