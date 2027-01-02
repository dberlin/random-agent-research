module

public import ExteriorPlane

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Plane
open Finset Polynomial PackedSigns

/-- Only the first `cols` lanes of each stride may contain data. -/
def cap (w stride cols rows t : ℕ) : ℕ :=
  let b := radix w ^ stride
  (b^rows - 1) / (b-1) * (ones w cols * t)

def source (w stride cols rows t : ℕ) (z : ℤ) : Bool :=
  decide (0 < cols) && decide (cols ≤ stride) && decide (0 < rows) &&
    decide (2*t < 2^w) && valid w (rows*stride) z (cap w stride cols rows t)

variable {w stride cols rows t : ℕ} {z : ℤ}

lemma cap_eq (w rows t : ℕ) (hc : 0 < cols) (hs : cols ≤ stride) :
    cap w stride cols rows t = natural w (rows*stride) (fun i => if i%stride < cols then t else 0) := by
  have hpow : 2 ≤ radix w ^ stride := by
    have hb : 2 ≤ radix w := Nat.le_self_pow (by omega) 2
    exact hb.trans (Nat.le_self_pow (by omega) _)
  simp only [cap, natural]
  rw [← Nat.geomSum_eq hpow, ones_eq, sum_mul, blocks]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_mul, mul_sum]
  refine (sum_congr rfl ?_).trans (sum_subset (range_mono hs) ?_)
  · intro i hi
    have hi' := mem_range.mp hi
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : i < stride), ite_eq_left hi',
      pow_add, ← pow_mul, Nat.mul_comm stride j]
    ring
  · intro i hi hnot
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (mem_range.mp hi), ite_eq_right (mt mem_range.mpr hnot),
      mul_zero]

theorem source_plane (h : source w stride cols rows t z) :
    ∃ p : Plane, Box p cols rows ∧ encode w stride p = z ∧ mass p ≤ (rows*cols*t:ℕ) := by
  simp only [source, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hc,hs⟩,hr⟩,ht⟩,hv⟩ := h
  have hstride := hc.trans_le hs
  rw [cap_eq w rows t hc hs] at hv
  obtain ⟨f,he,hf⟩ := valid_box (fun _ _ => by split <;> omega) hv
  let p := of_coeff rows stride f
  have hb := box_of_coeff f hr hstride
  have hw (j i : ℕ) (hj : j < rows) (hi : i < stride) :
      |(p.coeff j).coeff i| ≤ ((if i < cols then t else 0 : ℕ) : ℤ) := by
    have hidx : j*stride+i < rows*stride := by
      have := Nat.mul_le_mul_right stride hj
      rw [Nat.succ_mul] at this
      omega
    have := hf _ hidx
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi] at this
    rw [show p = of_coeff rows stride f from rfl, coeff_of_coeff f hj hi]
    exact this
  have hp : Box p cols rows := by
    refine ⟨hb.hy,fun j hj => ?_⟩
    rw [Nat.lt_iff_le_pred hc, natDegree_le_iff_coeff_eq_zero]
    intro i hi
    by_cases hi' : i < stride
    · have := hw j i hj hi'
      rw [ite_eq_right (by omega : ¬i < cols), Nat.cast_zero] at this
      exact abs_nonpos_iff.mp this
    · exact coeff_eq_zero_of_natDegree_lt ((hb.hx j hj).trans_le (by omega))
  refine ⟨p,hp,(encode_of_coeff w f hr hstride).trans he.symm,?_⟩
  rw [mass_eq_sum hp, blocks]
  calc
    _ ≤ ∑ _j ∈ range rows, ∑ _i ∈ range cols, (t:ℤ) := by
      refine sum_le_sum fun j hj => sum_le_sum fun i hi => ?_
      have hlt := mem_range.mp hi
      have hh := hw j i (mem_range.mp hj) (hlt.trans_le hs)
      rw [ite_eq_left hlt] at hh
      rw [lane_eq p hlt j]
      exact hh
    _ = _ := by simp [mul_assoc]

end SphericalCovering.AngularLoss.Exterior.C16.Plane
