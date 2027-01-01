module

public import PromiseEndpointLinks
public import PromiseEndpointCrossing

@[expose] public section
noncomputable section
namespace PartialComposition.Endpoint
open Finset Spectral
open scoped Classical
variable {I Ω : Type} [Fintype Ω] {B : Bits I Ω} {g : Promise Ω} {r i : ℕ}
    {α β : V Ω} {a : ℕ → ℝ}

def taper (B : Bits I Ω) (μ : V Ω) (r : ℕ) (a : ℕ → ℝ) : Op Ω :=
  ∑ i ∈ range (r+1), a i • piece B μ r i

lemma taper_dot (B : Bits I Ω) (μ : V Ω) (r : ℕ) (a : ℕ → ℝ) (p q : V Ω) :
    dot (taper B μ r a p) q = ∑ i ∈ range (r+1), a i * dot (piece B μ r i p) q := by
  simp only [dot,taper,LinearMap.sum_apply,Finset.sum_apply,LinearMap.smul_apply,Pi.smul_apply,
    smul_eq_mul,sum_mul,mul_sum,mul_assoc]
  exact sum_comm

lemma taper_dot_piece (B : Bits I Ω) (μ : V Ω) (r : ℕ) (a : ℕ → ℝ) (p q : V Ω) (ir : i ≤ r) :
    dot (taper B μ r a p) (piece B μ r i q) = a i * dot (piece B μ r i p) (piece B μ r i q) := by
  rw [taper_dot,sum_eq_single_of_mem i (mem_range.mpr (Nat.lt_succ_of_le ir))]
  intro j hj ne
  have h : j ≤ r+1 := (mem_range.mp hj).le
  rw [show dot (piece B μ r j p) (piece B μ r i q) = 0 from
    orth B.coord (amp μ) (r+1) h (Nat.le_succ_of_le ir) ne p q,mul_zero]

lemma taper_range (B : Bits I Ω) (μ : V Ω) (r : ℕ) (a : ℕ → ℝ) (p : V Ω) :
    taper B μ r a p ∈ low B μ r (r+1) := by
  rw [taper,LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro i hi
  rw [LinearMap.smul_apply]
  exact (low B μ r (r+1)).smul_mem _ (grows B.coord (amp μ) (r+1)
    (Nat.succ_le_succ (Nat.le_of_lt_succ (mem_range.mp hi))) (layer_mem ..))

lemma taper_small (B : Bits I Ω) (μ : V Ω) (r : ℕ) (a : ℕ → ℝ) (p : V Ω)
    (bound : ∀ i, 0 ≤ a i ∧ a i ≤ 3/2) :
    dot (taper B μ r a p) (taper B μ r a p) ≤ 3/2 * dot p (taper B μ r a p) := by
  rw [sym p,taper_dot,taper_dot,mul_sum]
  apply sum_le_sum
  intro i hi
  have ir : i ≤ r := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [sym (piece B μ r i p),taper_dot_piece B μ r a p p ir]
  have idn : dot (piece B μ r i p) p = dot (piece B μ r i p) (piece B μ r i p) :=
    component B.coord (amp μ) (r+1) (Nat.le_succ_of_le ir) p p
  rw [idn]
  exact mul_le_mul_of_nonneg_right (bound i).2 (mul_nonneg (bound i).1 (pos _))

lemma taper_anchor (B : Bits I Ω) (μ : V Ω) (r : ℕ) (a : ℕ → ℝ) :
    taper B μ r a (amp μ) = a 0 • amp μ := by
  have h : amp μ ∈ filtration B.coord (amp μ) (r+1) 1 := by
    rw [level _ _ _ 0 (Nat.succ_pos _)]
    exact ⟨_,Deg.const 1,by simp⟩
  rw [taper,LinearMap.sum_apply,sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos _))]
  · rw [LinearMap.smul_apply,piece,layer,LinearMap.sub_apply,(P ..).fix _ h,cut_zero,sub_zero]
  intro i _ ne
  rw [LinearMap.smul_apply,piece,layer_kill _ _ _ _ (grows _ _ _ (Nat.one_le_iff_ne_zero.mpr ne) h),smul_zero]

lemma taper_adj (B : Bits I Ω) (μ : V Ω) (r : ℕ) (a : ℕ → ℝ) (p q : V Ω) :
    dot (taper B μ r a p) q = dot p (taper B μ r a q) := by
  rw [sym p,taper_dot,taper_dot]
  apply sum_congr rfl
  intro i _
  change a i * dot (layer B.coord (amp μ) (r+1) i p) q =
    a i * dot (layer B.coord (amp μ) (r+1) i q) p
  rw [layer_adj,sym p]

omit [Fintype Ω] in
lemma matched_anchor (B : Bits I Ω) (α β : V Ω) (r : ℕ) : Matched B α β r (amp α) (amp β) := by
  exact ⟨_,Deg.constant 1,funext fun _ => mul_one _,funext fun _ => mul_one _⟩

def graphMap (T : Transport B α β r) (a : ℕ → ℝ) := T.forward.comp (taper B α r a)

lemma end_taper (law : Oriented B g r α β) (T : Transport B α β r) (top : a 0 = 3/2)
    (bound : ∀ i, 0 ≤ a i ∧ a i ≤ 3/2) : Final B α β r (graphMap T a) := by
  have pair := on_match law T (matched_anchor B α β r)
  constructor
  · rw [graphMap,LinearMap.comp_apply,taper_anchor,map_smul,pair.1,top]
  intro p
  let z := taper B α r a p
  have matched : Matched B α β r z (graphMap T a p) := by
    have e := T.left z
    rw [(cut ..).fix z (taper_range ..)] at e
    exact e
  refine ⟨z,matched,taper_small B α r a p bound,?_⟩
  rw [graphMap,LinearMap.comp_apply,transport_adjoint law T,pair.2,taper_adj,taper_anchor,top]
  simp only [dot,Pi.smul_apply,smul_eq_mul,mul_sum,mul_left_comm _ (3/2:ℝ)]

end PartialComposition.Endpoint
