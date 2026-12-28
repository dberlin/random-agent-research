module

public import PachPlusDraw
public import PachFloorSelect

/-! # From the simultaneous draw to Theorem 2′

Use the *same* shifted reference sum for every retained transversal. The
inclusive height cutoff is enough: multiplication by the height ratio keeps
the correction in the convex trim. Strict positivity permits transfer from
the closure of the optimized frame orbit without changing any index set. -/

@[expose] public section
noncomputable section
namespace PachSelection
open Finset Matrix PlusCell PlusPerm
open scoped Classical

namespace PlusRay
variable {k : ℕ}

/-- The strict gap in the minimum principle, including `k=1`. -/
theorem gap (hk : 0 < k) :
    let d := (Fintype.card (Fin (k+1)) : ℝ)
    d * trimLevel k < 1 ∧
    d * (scale k / ((k : ℝ) + 1)) + 2 * d * trimLevel k *
      ((1 + d * radius k) / (1 - d * trimLevel k)) < 1 := by
  let b := scale k
  let L := cutoff k
  let t := tau k
  let d := (k : ℝ) + 1
  have hd : 0 < d := by unfold d; positivity
  have hb : 0 < b := (parameters hk).2.2
  have hL : 0 < L := zero_lt_one.trans_le (parameters hk).1
  have ht : 0 < t := by
    have : 0 < cutoff k := hL
    unfold t tau; positivity
  have he : b + 4 * b * (1+L) * t = 1 := by
    rw [show b = 1 / (1 + 4 * (1+L) * t) from rfl]
    field_simp
  have hb1 : b < 1 := by linarith only [he, show 0 < 4 * b * (1+L) * t by positivity]
  let q := b^2 * t
  have hq : 0 < q := by unfold q; positivity
  have hpay : q * (1+b*L) ≤ (1-b)/4 := by
    calc
      _ ≤ b * t * (1+L) := by
        have h1 : q ≤ b*t := mul_le_mul_of_nonneg_right
          (by nlinarith [mul_le_of_le_one_right hb.le hb1.le]) ht.le
        exact mul_le_mul h1 (add_le_add_right (mul_le_of_le_one_left hL.le hb1.le) _)
          (by positivity) (by positivity)
      _ = _ := by linarith only [he]
  have hsmall : q < 1/2 := by
    linarith only [hb, hpay, le_mul_of_one_le_right hq.le
      (show 1 ≤ 1+b*L from le_add_of_nonneg_right (by positivity))]
  have hgap : 2 * q * ((1+b*L)/(1-q)) < 1-b := by
    rw [← mul_div_assoc, div_lt_iff₀ (by linarith : 0 < 1-q)]
    linarith only [hpay, mul_pos (sub_pos.mpr hb1) (sub_pos.mpr hsmall)]
  simp only [Fintype.card_fin, Nat.cast_add_one]
  change d * (q/d) < 1 ∧ d * (b/d) + 2*d*(q/d) * ((1 + d*(b*L/d))/(1 - d*(q/d))) < 1
  rw [mul_div_cancel₀ _ hd.ne', mul_div_cancel₀ _ hd.ne', mul_assoc 2,
    mul_div_cancel₀ _ hd.ne', mul_div_cancel₀ _ hd.ne']
  exact ⟨by linarith, by linarith only [hgap]⟩

variable {κ : Fin (k+1) → Type*} [∀ i, Fintype (κ i)]
  (X : ∀ i, κ i → Fin (k+1) → ℝ)
  (hd : ∀ J : ∀ i, κ i, (Matrix.of fun i => X i (J i)).det ≠ 0)
  (hu : ∀ i j, X i j ⬝ᵥ X i j = 1)

private theorem cutoff_mem {A σ E : Type*} {R : Finset A} {sgn : A → σ} {u : A → ℝ}
    {B : A → Set E} {x y : A} {v : E} :
    y ∈ cutoffRows R sgn u B x v ↔ y ∈ R ∧ sgn y = sgn x ∧ u y ≤ u x ∧ v ∈ B y :=
  mem_filter

/-- The sampled index always passes the inclusive test when its shift survives. -/
theorem mem_plusRows {i : Fin (k+1)} (C : FiberChart (κ i) (ShiftSpace i))
    (x : κ i) {H : Set (ShiftSpace i)} {z : ShiftSpace i} (hz : z ∈ H) :
    x ∈ C.plusRows H x z := by
  have hh : 0 < C.height x := by unfold FiberChart.height; positivity
  exact cutoff_mem.mpr ⟨mem_univ _, rfl, le_rfl, (mem_translatedCell_iff hh z).mpr hz⟩

include hu in
/-- Positive height matching converts an actual retained index to a row
of `(1+S+Y)D`. The candidate's normalized shift belongs to the same trim. -/
theorem rescale (i : Fin (k+1)) (J : ∀ l, κ l) (j : κ i)
    {H : Set (ShiftSpace i)} (hH : Convex ℝ H) (h0 : 0 ∈ H) (z : ShiftSpace i)
    (hj : j ∈ (frameChart X i J hd).plusRows H (J i) z) :
    ∃ (r : ℝ) (w : ShiftSpace i), 0 < r ∧ w ∈ H ∧
      r • X i j = X i (J i) + lightPad i (-z + w) ᵥ* (Matrix.of fun l => X l (J l)) := by
  let C := chartCoordinates X i J hd
  let x := chartRow i (X i (J i))
  let y := chartRow i (X i j)
  let v := shiftToCenter (C.sgn x) (C.height x) (C.w x) z
  let a : ℝ := if C.sgn y then 1 else -1
  let z' := (a / C.height y) • (C.w y - v)
  obtain ⟨_, hsign, hheight, hz'⟩ := cutoff_mem.mp hj
  have hs : C.sgn x = C.sgn y := hsign.symm
  have hr : C.height y / C.height x ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(div_pos (C.height_pos y) (C.height_pos x)).le, (div_le_one (C.height_pos x)).mpr hheight⟩
  have hv : v = C.w y - (a * C.height y) • z' := by
    have hy := C.height_pos y
    have he : a * C.height y * (a / C.height y) = 1 := by
      unfold a; split <;> field_simp
    unfold z'
    rw [smul_smul, he, one_smul, sub_sub_cancel]
  have hx := chartRow_transverse X hd i J (J i)
  have hy := chartRow_transverse X hd i J j
  let w := (C.height y / C.height x) • z'
  refine ⟨_, w, C.ratio_pos hx hy hs, hH.smul_mem_of_zero_mem h0 (show z' ∈ H from hz') hr, ?_⟩
  have he := C.rescale_center (chartRow_unit i _ (hu i (J i))) (chartRow_unit i _ (hu i j))
    hx hy hs z z' hv
  rw [C.rows_apply] at he
  have he' := he.trans (congrArg (x + ·) (chartRows_pad X i J (-z+w)).symm)
  funext m
  obtain ⟨l,rfl⟩ := (Equiv.optionSubtypeNe i).surjective m
  exact congrArg (fun u => u.ofLp l) he'

/-- The retained lists at this single draw, unchanged on transfer to the original frame. -/
def kept (J : ∀ i, κ i) (s : LightShifts (k+1)) (i : Fin (k+1)) : Finset (κ i) :=
  (frameChart X i J hd).plusRows (trim i (scale k) (cutoff k) (trimLevel k) s) (J i) (s i)

include hu in
/-- A single explicitly nonzero reference sum works simultaneously, even for
repeated entries in the indexed lists. -/
theorem shifted_sum (hk : 0 < k) (J : ∀ i, κ i) (s : LightShifts (k+1))
    (hs : ∀ i, s i ∈ trim i (scale k) (cutoff k) (trimLevel k) s) :
    let r := 1 ᵥ* ((1 + lightShift s) * (Matrix.of fun i => X i (J i)))
    r ≠ 0 ∧ ∀ L : ∀ i, κ i, (∀ i, L i ∈ kept X hd J s i) →
      ∃ w : Fin (k+1) → ℝ, (∀ i, 0 < w i) ∧ w ᵥ* (Matrix.of fun i => X i (L i)) = r := by
  let D := Matrix.of fun i => X i (J i)
  let S := lightShift s
  let T := kept X hd J s
  let K := {L : ∀ i, κ i // ∀ i, L i ∈ T i}
  obtain ⟨hL, ht, hb⟩ := parameters hk
  have hc : 0 ≤ trimLevel k := by unfold trimLevel; positivity
  have hH (i) := trim_geometry i hb.le hL hc s
  choose a z ha hz he using fun (L : K) i =>
    rescale X hd hu i J (L.val i) (hH i).2.1 (hH i).2.2 (s i) (L.property i)
  let Y := fun L : K => Matrix.of fun i => lightPad i (z L i)
  have hS (i j) : |S i j| ≤ radius k := by
    change |-(lightPad i (s i) j)| ≤ _
    rw [abs_neg]; exact ((bounds hb.le hL (hs i).1).1 j).1
  have hSS (i j) : |(S*S) i j| ≤ trimLevel k := by
    change |((-lightPad i (s i)) ᵥ* S) j| ≤ _
    rw [neg_vecMul, Pi.neg_apply, abs_neg]; exact (hs i).2 j
  have hY (L : K) (i j) : Y L i j ≤ scale k / ((k : ℝ) + 1) :=
    ((bounds hb.le hL (hz L i).1).1 j).2
  have hYS (L : K) (i j) : |(Y L * S) i j| ≤ trimLevel k := (hz L i).2 j
  have hrow (L : K) (i) : 0 ≤ ∑ j, Y L i j := (bounds hb.le hL (hz L i).1).2.2.1
  have hp := shifted_positive_ray S Y D hS hSS hY hYS hrow (by positivity) hc (gap hk).1 (gap hk).2
  have hr (L : K) (i) : ((1 + S + Y L) * D) i = a L i • X i (L.val i) := by
    have h1 : (1 : Matrix (Fin (k+1)) (Fin (k+1)) ℝ) i = Pi.single i 1 := by
      ext j; simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    change ((1 : Matrix (Fin (k+1)) (Fin (k+1)) ℝ) i + -lightPad i (s i) + lightPad i (z L i)) ᵥ* D = _
    rw [h1, add_assoc, add_vecMul, single_one_vecMul, he L i, map_add, map_neg]
    rfl
  have hall (L : ∀ i, κ i) (h : ∀ i, L i ∈ T i) :
      ∃ w : Fin (k+1) → ℝ, (∀ i, 0 < w i) ∧
        w ᵥ* (Matrix.of fun i => X i (L i)) = 1 ᵥ* ((1+S)*D) := by
    let t : K := ⟨L,h⟩
    obtain ⟨w, hw, hwe⟩ := hp t
    refine ⟨fun i => w i * a t i, fun i => mul_pos (hw i) (ha t i), ?_⟩
    rw [← hwe, vecMul_eq_sum, vecMul_eq_sum]
    exact sum_congr rfl fun i _ => by rw [hr, mul_smul]; rfl
  refine ⟨?_, hall⟩
  obtain ⟨w, hw, hwe⟩ := hall J (fun i => mem_plusRows _ _ (hs i))
  intro hn
  have hD : IsUnit D := (isUnit_iff_isUnit_det D).mpr (isUnit_iff_ne_zero.mpr (hd J))
  have hw0 : w = 0 := vecMul_injective_of_isUnit hD ((hwe.trans hn).trans (zero_vecMul D).symm)
  exact (hw 0).ne' (congrFun hw0 0)

end PlusRay

variable {k : ℕ}

/-- Theorem 2′ on nonsingular homogeneous lists. Both the radial and the
balanced optimizer may be limit configurations. Neither is assumed attained. -/
theorem weighted_rays_plus (hk : 0 < k) (hg : Gurvits (k+1)) : WeightedRays k (alphaPlus k) := by
  intro κ _ _ p hp hs V hd
  refine radial_selection V p hp hs hd (fun U hnorm hdet _ => ?_)
  have hU (i j) : U i j ⬝ᵥ U i j = 1 := by
    have h : ‖WithLp.toLp 2 (U i j)‖ ^ 2 = 1 := by rw [hnorm, one_pow]
    rw [EuclideanSpace.real_norm_sq_eq] at h
    simpa only [dotProduct, sq, WithLp.ofLp_toLp] using h
  have hn (i j) : U i j ≠ 0 := by
    intro he; simpa [he] using hU i j
  obtain ⟨X, hx, hX, hu, J, s, h⟩ := exists_plus_draw hk hg U p hU hdet hp hs
  have ray : HasCommonRay X (PlusRay.kept X hX J s) :=
    ⟨_, (PlusRay.shifted_sum X hX hu hk J s (fun i => (h i).1)).2⟩
  exact ⟨_, fun i => (h i).2.2, ray.of_closure hx hn hX⟩

/-- The common ray after both transfers is nonzero in the original row coordinates. -/
theorem weighted_rays_plus_nonzero (hk : 0 < k) (hg : Gurvits (k+1))
    (κ : Fin (k+1) → Type) [∀ i, Fintype (κ i)] [∀ i, Nonempty (κ i)]
    (p : ∀ i, κ i → ℝ) (hp : ∀ i j, 0 < p i j) (hs : ∀ i, ∑ j, p i j = 1)
    (V : ∀ i, κ i → Fin (k+1) → ℝ)
    (hd : ∀ J : ∀ i, κ i, (Matrix.of fun i => V i (J i)).det ≠ 0) :
    ∃ (T : ∀ i, Finset (κ i)) (r : Fin (k+1) → ℝ), (∀ i, alphaPlus k ≤ ∑ j ∈ T i, p i j) ∧ r ≠ 0 ∧
      ∀ J : ∀ i, κ i, (∀ i, J i ∈ T i) →
        ∃ w : Fin (k+1) → ℝ, (∀ i, 0 < w i) ∧ w ᵥ* (Matrix.of fun i => V i (J i)) = r :=
  (weighted_rays_plus hk hg).nonzero (PlusDraw.alphaPlus_pos hk) κ p hp hs V hd

/-- Weighted indexed lists, uniform finite sets, arbitrary Borel laws and the
selection constant all receive the same explicit fraction, with no loss. -/
theorem theorem2_prime (hk : 0 < k) (hg : Gurvits (k+1)) :
    WeightedGuarantees k (alphaPlus k) ∧ Guarantees k (alphaPlus k) ∧
    MeasureGuarantees k (alphaPlus k) ∧ alphaPlus k ≤ selectionConstant k := by
  have hp := PlusDraw.alphaPlus_pos hk
  have hw := (weighted_rays_plus hk hg).weighted hp
  exact ⟨hw, hw.guarantees, hw.measures hp, hw.guarantees.le_selectionConstant⟩

#check PlusRay.rescale
#check PlusRay.shifted_sum
#check weighted_rays_plus
#check weighted_rays_plus_nonzero
#check theorem2_prime
#print axioms PlusRay.gap
#print axioms PlusRay.mem_plusRows
#print axioms PlusRay.rescale
#print axioms PlusRay.shifted_sum
#print axioms weighted_rays_plus
#print axioms weighted_rays_plus_nonzero
#print axioms theorem2_prime

end PachSelection
