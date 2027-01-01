module

public import PromiseEndpointTaper
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

@[expose] public section
noncomputable section
namespace PartialComposition.Endpoint
open Finset Spectral Real
open scoped Classical
variable {I Ω : Type} [Fintype Ω] {B : Bits I Ω} {g : Promise Ω} {r : ℕ} {α β : V Ω}

/-- All parameters here are half-angles, so the physical endpoint time is 2t. -/
def stop (r : ℕ) : ℝ := arctan (3/2) / r
def slope (r : ℕ) (t : ℝ) (i : ℕ) := tan (((r-i:ℕ):ℝ)*t)

lemma stop_nonneg (r : ℕ) : 0 ≤ stop r := by unfold stop; positivity

lemma slope_range (hr : 0 < r) {t : ℝ} (ht : t ∈ Set.Icc 0 (stop r)) (i : ℕ) :
    0 ≤ ((r-i:ℕ):ℝ)*t ∧ ((r-i:ℕ):ℝ)*t ≤ arctan (3/2) := by
  have rr : (r:ℝ) ≠ 0 := by positivity
  exact ⟨mul_nonneg (by positivity) ht.1,calc
    _ ≤ (r:ℝ)*stop r := mul_le_mul (by exact_mod_cast Nat.sub_le r i) ht.2 ht.1 (by positivity)
    _ = _ := mul_div_cancel₀ _ rr⟩

lemma angle_mem (hr : 0 < r) {t : ℝ} (ht : t ∈ Set.Icc 0 (stop r)) (i : ℕ) :
    ((r-i:ℕ):ℝ)*t ∈ Set.Ioo (-(π/2)) (π/2) := by
  have e := slope_range hr ht i
  exact ⟨lt_of_lt_of_le (by linarith only [Real.pi_pos]) e.1,e.2.trans_lt (arctan_lt_pi_div_two _)⟩

lemma slope_limit (hr : 0 < r) {t : ℝ} (ht : t ∈ Set.Icc 0 (stop r)) (i : ℕ) :
    0 ≤ slope r t i ∧ slope r t i ≤ 3/2 := by
  have e := slope_range hr ht i
  have a := angle_mem hr ht i
  exact ⟨tan_nonneg_of_nonneg_of_le_pi_div_two e.1 a.2.le,
    (strictMonoOn_tan.monotoneOn a (arctan_mem_Ioo _) e.2).trans_eq (tan_arctan _)⟩

lemma graph_zero (T : Transport B α β r) : graphMap T (slope r 0) = 0 := by
  ext p x
  simp [graphMap,taper,slope]

lemma graph_continuous (hr : 0 < r) (T : Transport B α β r) :
    Continuous (fun p : Set.Icc 0 (stop r) × V Ω => graphMap T (slope r p.1.val) p.2) := by
  apply T.forward.continuous_of_finiteDimensional.comp
    (f:=fun p : Set.Icc 0 (stop r) × V Ω => taper B α r (slope r p.1.val) p.2)
  simp only [taper,LinearMap.sum_apply,LinearMap.smul_apply]
  apply continuous_finsetSum
  intro i _
  have c : Continuous (fun p : Set.Icc 0 (stop r) × V Ω => slope r p.1.val i) :=
    continuousOn_tan_Ioo.comp_continuous
      (continuous_const.mul (continuous_subtype_val.comp continuous_fst)) (fun p => angle_mem hr p.1.property i)
  exact c.smul ((piece B α r i).continuous_of_finiteDimensional.comp continuous_snd)

lemma polar_eval (g : Promise Ω) (u v : V Ω) :
    form g (u+v) = form g u + form g v + 2 * dot (product (sign g) u) v := by
  simp only [form_eval,dot,Pi.add_apply,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  change _ = _ + 2*(sign g x*u x*v x)
  ring

lemma radical_eq {R : Op Ω} {z : V Ω} (h : ∀ w, graph g R (z+w) = graph g R w) (w : V Ω) :
    dot (product (sign g) z) w + dot (product (sign g) (R z)) (R w) = 0 := by
  have e : graph g R z = 0 := by simpa using h 0
  have a := h w
  rw [graph_eval] at e
  rw [graph_eval,map_add R,polar_eval,polar_eval,graph_eval] at a
  linarith only [e,a]

lemma sign_iso (g : Promise Ω) (p q : V Ω) :
    dot (product (sign g) p) (product (sign g) q) = dot p q := by
  apply sum_congr rfl
  intro x _
  change sign g x*p x*(sign g x*q x) = p x*q x
  rcases sign_cases g x with e|e <;> rw [e] <;> ring

/-- A nonzero vector at a strictly positive time and the full bilinear
kernel identity needed for the graph reflection. -/
theorem angle_kernel (law : Oriented B g r α β) (hr : 0 < r) (T : Transport B α β r) :
    ∃ t, 0 < t ∧ t ≤ stop r ∧ ∃ z : V Ω, z ≠ 0 ∧
      let R := graphMap T (slope r t)
      ∀ w, dot (product (sign g) z) w + dot (product (sign g) (R z)) (R w) = 0 := by
  let X := Set.Icc 0 (stop r)
  let : PreconnectedSpace X := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let x : X := ⟨0,le_rfl,stop_nonneg _⟩
  let y : X := ⟨stop r,stop_nonneg _,le_rfl⟩
  have top : slope r (stop r) 0 = 3/2 := by
    rw [slope,Nat.sub_zero,stop,mul_div_cancel₀ _ (by positivity),tan_arctan]
  have final := end_taper law T top (slope_limit hr y.property)
  obtain ⟨t,z,nz,k⟩ := graph_crossing (R:=fun t : X => graphMap T (slope r t.val))
    law (graph_continuous hr T) (x:=x) (y:=y) (graph_zero T) final
  refine ⟨t.val,?_,t.property.2,z,nz,radical_eq k⟩
  apply lt_of_le_of_ne t.property.1
  intro e
  have h := radical_eq k (product (sign g) z)
  rw [← e,graph_zero,LinearMap.zero_apply,LinearMap.zero_apply,sign_iso] at h
  exact nz ((dot_zero_iff _).mp (by simpa [dot] using h))

end PartialComposition.Endpoint
