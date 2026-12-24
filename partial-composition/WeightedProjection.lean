module
public import WeightedCut
public import WeightedGrowth

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted
open Finset
open scoped Classical

variable {n h a c x y : ℕ} {w : Fin n → ℕ} {B : ℝ}

private theorem suffix_order (order : Antitone w) (h : ℕ) : Antitone (suffix w h) := by
  intro i j hij
  exact Nat.cast_le.mpr (order (Nat.add_le_add_left hij h))

private theorem stretch {g G r s : ℕ} {v : Fin n → ℝ} (pos : ∀ i, 0 ≤ v i)
    (order : Antitone v) (hb : 0 ≤ B) (hg : 0 < g) (gr : g ≤ r) (rs : r ≤ s)
    (inc : s + g ≤ r + G) (base : gauge v r ≤ (g:ℝ)*B) : gauge v s ≤ (G:ℝ)*B := by
  have hr := hg.trans_le gr
  have area : s*g ≤ r*G := by
    have gg : g ≤ G := by omega
    have u := Nat.mul_le_mul_right g inc
    have d := Nat.mul_le_mul_left (G-g) gr
    rw [Nat.sub_mul, Nat.sub_mul] at d
    rw [Nat.add_mul, Nat.add_mul] at u
    rw [Nat.mul_comm g r, Nat.mul_comm G r] at d
    have := Nat.mul_le_mul_left r gg
    omega
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hr : (0:ℝ) < r)
  refine (gauge_ratio pos order hr rs).trans ((mul_le_mul_of_nonneg_left base (Nat.cast_nonneg s)).trans ?_)
  rw [← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast area) hb

/-- A single cutoff works at every feasible projection of every opposite pair.
Unlike `common_deletion`, this uses no polynomial degrees or inner promises. -/
theorem formula_projection (f : Promise (Cube (Fin n))) (w : Fin n → ℕ) (order : Antitone w) :
    ∃ h ≤ n, (∀ i : Fin n, i.val < h → formula f w < (w i : ℝ)) ∧
      (∀ i : Fin n, h ≤ i.val → (w i : ℝ) ≤ formula f w) ∧
      ∀ a c b, Opposite f a c b → h < c-a ∧
        ∀ x y : ℕ, x ≤ a → a ≤ x+h → y ≤ c → c ≤ y+h → y ≤ n-h →
          gauge (suffix w h) (min y (n-h-x)) ≤ ↑(y-x) * (5/4 * formula f w) := by
  have dec : Antitone (fun i => (w i:ℝ)) := fun _ _ ij => Nat.cast_le.mpr (order ij)
  obtain ⟨k,kn,heavy,light⟩ := threshold _ dec (formula f w)
  refine ⟨k,kn,heavy,light,?_⟩
  intro a c b pair
  have cn := pair.2.1
  obtain ⟨j,jg,base⟩ := local_cut w pair
  have nn := formula_nonneg f w
  obtain ⟨gap,price⟩ := cut_bound w order nn heavy light jg (by omega) (by omega) base
  refine ⟨gap,?_⟩
  intro x y lx ux ly uy yn
  exact stretch (fun i => Nat.cast_nonneg _) (suffix_order order k) (by positivity)
    (by omega) (by omega) (by omega) (by omega) price

/-- Moving either boundary outward cannot increase the minimized cost. -/
theorem layerCost_mono (order : Antitone w) (xa : x ≤ a) (ac : a < c) (cy : c ≤ y) (yn : y ≤ n) :
    layerCost w x y ≤ layerCost w a c := by
  rw [layerCost, dite_eq_left (show x < y by omega), layerCost, dite_eq_left ac]
  apply le_inf'
  intro j hj
  have jg := mem_range.mp hj
  apply (inf'_le _ (mem_range.mpr (show j < y-x by omega))).trans
  unfold deletionCost
  have dp : (0:ℝ) < ↑(c-a-j) := Nat.cast_pos.mpr (by omega)
  have nn : 0 ≤ gauge (suffix w j) (min c (n-a)-j) :=
    add_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  rw [div_le_iff₀ (Nat.cast_pos.mpr (show 0 < y-x-j by omega)), mul_comm]
  apply stretch (v:=suffix w j) (g:=c-a-j) (r:=min c (n-a)-j) (fun i => Nat.cast_nonneg _)
    (suffix_order order j) (div_nonneg nn dp.le) (by omega) (by omega) (by omega) (by omega)
  rw [mul_div_cancel₀ _ dp.ne']

/-- A gap threshold needs only its two boundary layers, with no loss in the formula. -/
theorem formula_boundary {f : Promise (Cube (Fin n))} {b : Bool} (order : Antitone w)
    (pair : Opposite f a c b)
    (outer : ∀ x y t, Opposite f x y t → x ≤ a ∧ c ≤ y) :
    formula f w = layerCost w a c := by
  apply le_antisymm
  · apply max'_le
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · rw [layerCost, dite_eq_left pair.1]
      apply le_inf'
      intro j _
      exact div_nonneg (add_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _)
        (Real.sqrt_nonneg _)) (Nat.cast_nonneg _)
    obtain ⟨⟨x,y,t⟩,hm,rfl⟩ := mem_image.mp hz
    have hp := mem_pairs.mp hm
    obtain ⟨lo,hi⟩ := outer x y t hp
    exact layerCost_mono order lo pair.1 hi hp.2.1
  · unfold formula
    apply le_max'
    exact mem_insert_of_mem (mem_image.mpr ⟨(a,c,b),mem_pairs.mpr pair,rfl⟩)

#check formula_boundary
#print axioms formula_boundary
#check formula_projection
#print axioms formula_projection
#check layerCost_mono
#print axioms layerCost_mono
end PartialComposition.Weighted
