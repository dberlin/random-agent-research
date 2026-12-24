module
public import WeightedTailIndex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted
open Finset
open scoped Classical

variable {n h j g r : ℕ} {B : ℝ}

/-- Restoring `d` light positions increases the square-root term by at most
one quarter of the new gap budget. The tangent is tight at scale ratio four. -/
private theorem restore_tail {G R d T : ℝ} (hg : 0 < G) (gr : G ≤ R)
    (hd : 0 ≤ d) (base : Real.sqrt (R*T) ≤ G*B) :
    Real.sqrt ((R+d)*T) ≤ Real.sqrt (R*T) + (G+d)*B/4 := by
  have hr := hg.trans_le gr
  have scale : (R+d)/R ≤ (G+d)/G := by
    rw [div_le_div_iff₀ hr hg]
    nlinarith [mul_le_mul_of_nonneg_right gr hd]
  have tangent : Real.sqrt ((R+d)/R) ≤ 1 + (G+d)/G / 4 := by
    have hn := Real.sq_sqrt (show 0 ≤ (R+d)/R by positivity)
    nlinarith [sq_nonneg (Real.sqrt ((R+d)/R) - 2)]
  calc
    _ = Real.sqrt ((R+d)/R) * Real.sqrt (R*T) := by
      rw [← Real.sqrt_mul (by positivity : 0 ≤ (R+d)/R)]; congr 1; field_simp
    _ ≤ (1 + (G+d)/G / 4) * Real.sqrt (R*T) :=
      mul_le_mul_of_nonneg_right tangent (Real.sqrt_nonneg _)
    _ ≤ _ := by
      rw [add_mul, one_mul]
      apply add_le_add_right
      exact (mul_le_mul_of_nonneg_left base (by positivity : 0 ≤ (G+d)/G / 4)).trans_eq
        (by field_simp)

/-- Any feasible individual deletion can be replaced by the common strict
threshold cut. The surviving count gap stays positive. -/
theorem cut_bound (w : Fin n → ℕ) (order : Antitone w) (hb : 0 ≤ B)
    (heavy : ∀ i : Fin n, i.val < h → B < (w i : ℝ))
    (light : ∀ i : Fin n, h ≤ i.val → (w i : ℝ) ≤ B)
    (jg : j < g) (gr : g ≤ r) (rn : r ≤ n)
    (base : gauge (suffix w j) (r-j) ≤ ↑(g-j) * B) :
    h < g ∧ gauge (suffix w h) (r-h) ≤ ↑(g-h) * (5/4*B) := by
  have jr := jg.le.trans gr
  rw [suffix_gauge w jr] at base
  have ht : 0 ≤ outside w r := sum_nonneg fun _ _ => sq_nonneg _
  have gap : h < g := by
    by_contra! bad
    let k : Fin n := ⟨g-1, by omega⟩
    have hk := heavy k (by dsimp [k]; omega)
    have strict := mul_lt_mul_of_pos_left hk (Nat.cast_pos.mpr (show 0 < g-j by omega))
    have part := le_segment w (B:=(w k:ℝ)) jg.le (gr.trans rn)
      (fun i _ hi => Nat.cast_le.mpr (order (show i ≤ k by change i.val ≤ g-1; omega)))
    have rest : 0 ≤ segment w g r := sum_nonneg fun _ _ => Nat.cast_nonneg _
    rw [← segment_add w jg.le gr] at base
    exact strict.not_ge (part.trans ((le_add_of_nonneg_right rest).trans
      ((le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans base)))
  refine ⟨gap, ?_⟩
  rw [suffix_gauge w (gap.le.trans gr)]
  rcases le_total j h with jh | hj
  · have paid := le_segment w (B:=B) jh (gap.le.trans (gr.trans rn))
      (fun i _ hi => (heavy i hi).le)
    rw [← segment_add w jh (gap.le.trans gr), show g-j = h-j+(g-h) by omega,
      Nat.cast_add, add_mul] at base
    have sh := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (show r-h ≤ r-j by omega)) ht)
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (g-h)) hb]
  · have cost := segment_le w (B:=B) hj (jr.trans rn) (fun i hi _ => light i hi)
    have head : 0 ≤ segment w j r := sum_nonneg fun _ _ => Nat.cast_nonneg _
    have tail := restore_tail (G:=↑(g-j)) (R:=↑(r-j)) (d:=↑(j-h))
      (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (by omega)) (Nat.cast_nonneg _)
      ((le_add_of_nonneg_left head).trans base)
    rw [← segment_add w hj jr, show r-h = r-j+(j-h) by omega,
      show g-h = g-j+(j-h) by omega, Nat.cast_add, Nat.cast_add]
    linarith

/-- The maximum includes zero, even for an empty outer promise. -/
theorem formula_nonneg (f : Promise (Cube (Fin n))) (w : Fin n → ℕ) : 0 ≤ formula f w :=
  le_max' _ _ (mem_insert_self ..)

/-- The chosen deletion may initially depend on the opposite pair. -/
theorem local_cut {f : Promise (Cube (Fin n))} {a c : ℕ} {b : Bool}
    (w : Fin n → ℕ) (pair : Opposite f a c b) :
    ∃ j < c-a, gauge (suffix w j) (min c (n-a)-j) ≤ ↑(c-a-j) * formula f w := by
  have bound : layerCost w a c ≤ formula f w := by
    unfold formula
    apply le_max'
    exact mem_insert_of_mem (mem_image.mpr ⟨(a,c,b), mem_pairs.mpr pair, rfl⟩)
  have ac : a < c := pair.1
  rw [layerCost, dite_eq_left ac] at bound
  have ne : (range (c-a)).Nonempty := ⟨0, mem_range.mpr (by omega)⟩
  obtain ⟨j,hj,cost⟩ := (Finset.inf'_le_iff (f:=deletionCost w a c) (a:=formula f w) ne).mp bound
  have lt := mem_range.mp hj
  refine ⟨j,lt,?_⟩
  rw [deletionCost, div_le_iff₀ (Nat.cast_pos.mpr (show 0 < c-a-j by omega)), mul_comm] at cost
  exact cost

#check cut_bound
#print axioms cut_bound
#check local_cut
#print axioms local_cut
end PartialComposition.Weighted
