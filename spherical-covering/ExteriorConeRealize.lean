module

public import ExteriorConeControl
public import ExteriorConeCubic
import ExteriorConeDiagonal
import ExteriorConeScale
import all ExteriorSupport

public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Left
open Finset Real BernsteinCone Support
open Set (Icc)

namespace Lift

@[expose] section

def den (s : Strip) : ℤ := (Binary.scale : ℤ) * (degree s).factorial

/-- Bernstein control `a` of the block starting at `o`, scaled by `den`.
The row at `o = a = 0` just reads the scalar L. -/
def mode (s : Strip) (o a i j : ℕ) : ℤ :=
  zsum (fun l => Binary.scaled (literal s i j (o+l)) * basis (degree s) a l) (a+1)

/-- Take the signed forward difference before charging the Chebyshev tail. -/
def step (s : Strip) (o a i j : ℕ) : ℤ :=
  (degree s : ℤ) * (mode s o (a+1) i j - mode s o a i j)

def bounds (s : Strip) (k : ℕ) (f : ℕ → ℕ → ℤ) : ℚ × ℚ :=
  let h := enclose (count s) k (ys s) (cubicData s f)
  let d := cubicScale (count s) * den s
  ((h.1 : ℚ)/d, (h.2 : ℚ)/d)

end
end Lift
open Lift

@[expose] def box (s : Strip) (k : ℕ) : Box :=
  let row := fun o a => bounds s k (mode s o a)
  let diff := fun o a => bounds s k (step s o a)
  { L := (row 0 0).1
    h := fun i => (row 1 i).1
    H := fun i => (row 1 i).2
    c := fun i => (row (2+degree s) i).1
    C := fun i => (row (2+degree s) i).2
    b := fun i => (row (3+2*degree s) i).1
    B := fun i => (row (3+2*degree s) i).2
    dh := fun i => (diff 1 i).1
    dc := fun i => (diff (2+degree s) i).1
    DC := fun i => (diff (2+degree s) i).2 }

noncomputable section
variable {s : Strip} {n k o a : ℕ} {K t u : ℝ}

private def series (s : Strip) (n : ℕ) (K : ℝ) (f : ℕ → ℕ → ℤ) :=
  (∑ j ∈ range (nt s), ∑ i ∈ range (nr s),
    (f i j : ℝ)*cheb (xCoord s (√K)) i*cheb (yCoord s (1/n)) j) / den s

private lemma bound_series (hs : s.Covers n K) (cell : Cell s k K) (f : ℕ → ℕ → ℤ) :
    series s n K f ∈ Icc ((bounds s k f).1 : ℝ) ((bounds s k f).2 : ℝ) := by
  obtain ⟨hx,hy⟩ := cell.coords hs
  have h := enclose_sound s f (count_pos s) cell.index (by cases s <;> decide : ys s ≤ 82) hx hy
  have hc : 0 < (cubicScale (count s) : ℝ) := by
    have := count_pos s
    simp only [cubicScale,Int.cast_mul,Int.cast_ofNat,Int.cast_pow,Int.cast_natCast]
    positivity
  have hd : 0 < (den s : ℝ) := by
    have := Nat.factorial_pos (degree s)
    rw [den,Int.cast_mul,Int.cast_natCast,Int.cast_natCast]
    exact mul_pos Support.scale_pos (by positivity)
  simp only [series,bounds,Rat.cast_div,Rat.cast_intCast,Int.cast_mul,Set.mem_Icc,
    ← div_div,div_le_div_iff_of_pos_right hd,div_le_iff₀ hc,le_div_iff₀ hc]
  simpa only [Set.mem_Icc,mul_comm _ (cubicScale (count s) : ℝ)] using h

private lemma mode_eq (ho : o+degree s < width s) (ha : a ≤ degree s) (n : ℕ) (K : ℝ) :
    series s n K (mode s o a) = ∑ l ∈ range (degree s+1),
      field s (√K) (1/n) (o+l) * ((a.choose l : ℝ) / (degree s).choose l) := by
  rw [series,sum_comm]
  simp only [field,sum_mul,sum_div]
  rw [sum_comm (s := range (degree s+1))]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm (s := range (degree s+1))]
  refine sum_congr rfl fun j hj => ?_
  rw [mode,cast_zsum,sum_mul,sum_mul,sum_div]
  refine (sum_congr rfl fun l hl => ?_).trans (sum_subset (range_mono (Nat.succ_le_succ ha)) ?_)
  · have h := Nat.le_of_lt_succ (mem_range.mp hl)
    rw [weight_dyadic (mem_range.mp hi) (mem_range.mp hj) (by omega : o+l < width s),
      Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,← basis_exact (h.trans ha),
      Int.cast_mul,Int.cast_natCast,den,Int.cast_mul,Int.cast_natCast,Int.cast_natCast]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  · intro l _ hl
    simp only [mem_range] at hl
    rw [Nat.choose_eq_zero_of_lt (by omega : a < l),Nat.cast_zero,zero_div,mul_zero]

private lemma mode_mean (ho : o+degree s < width s) (n : ℕ) (K : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
    (bernstein (degree s) u hu.1 hu.2).mean (fun a => series s n K (mode s o a)) =
      Diagonal.value (degree s) (fun l => field s (√K) (1/n) (o+l)) u := by
  have h (a : Fin (degree s+1)) := mode_eq ho (Nat.le_of_lt_succ a.isLt) n K
  simp_rw [h]
  rw [mean_sum,Diagonal.value]
  refine sum_congr rfl fun l hl => ?_
  rw [Weights.mean_mul,bernstein_monomial (Nat.le_of_lt_succ (mem_range.mp hl))]

private lemma step_bound (hs : s.Covers n K) (cell : Cell s k K) (o a : ℕ) (z : ℝ) :
    (degree s:ℝ)*((series s n K (mode s o (a+1))+z)-(series s n K (mode s o a)+z)) ∈
      Icc ((bounds s k (step s o a)).1 : ℝ) ((bounds s k (step s o a)).2 : ℝ) := by
  have h := bound_series hs cell (step s o a)
  rw [add_sub_add_right_eq_sub,series,series,← sub_div,← mul_div_assoc]
  simp only [series,step,Int.cast_mul,Int.cast_natCast,Int.cast_sub,mul_assoc,sub_mul,
    sum_sub_distrib,← mul_sum] at h
  simpa only [mul_assoc] using h

private lemma shifted {l r d : ℚ} {x z : ℝ} (hx : x ∈ Icc (l:ℝ) r) (hz : |z| ≤ (d:ℝ)) :
    x+z ∈ Icc ((l-d : ℚ) : ℝ) ((r+d : ℚ) : ℝ) := by
  rw [Rat.cast_sub,Rat.cast_add,sub_eq_add_neg]
  exact ⟨add_le_add hx.1 (abs_le.mp hz).1,add_le_add hx.2 (abs_le.mp hz).2⟩

private lemma price_bound (hs : s.Covers n K) (cell : Cell s k K) (hm : angularM n 0 ≤ 3/2) :
    ((box s k).L:ℝ)/3 ≤ centerPrice s n K := by
  have h := (bound_series hs cell (mode s 0 0)).1
  have he : series s n K (mode s 0 0) = L s n K := by
    rw [mode_eq (by unfold width; omega : 0+degree s < width s) (Nat.zero_le _) n K,
      sum_eq_single_of_mem 0 (mem_range.mpr (Nat.zero_lt_succ _))]
    · simp [L]
    intro l _ hl
    simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hl)]
  rw [he] at h
  have hl : 0 ≤ L s n K := le_trans (by cases s <;> norm_num [tailL]) (scale_lower hs)
  have hp := angularM_zero_pos (n := n) (by exact_mod_cast (by linarith [hs.1] : 1 < (n:ℝ)))
  exact (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 3)).trans
    (div_le_div_of_nonneg_left hl (by positivity : 0 < 2*angularM n 0) (by linarith only [hm]))

private lemma value_diff (D : ℕ) (f : ℕ → ℝ) (z : ℝ) :
    Differentiable ℝ (fun u => Diagonal.value D f u + z) := by
  unfold Diagonal.value
  fun_prop

/-- The actual corrections are constant in the argument of each field, so they
shift all controls equally and cancel from both derivative rows. -/
def realize (hs : s.Covers n K) (ht : t ∈ SignedTangent.band n) (ht₀ : 0 < t)
    (he : SignedTangent.H n t = K*SignedTangent.L n t) (hb : C16.Bounds s n K)
    (cell : Cell s k K) (hm : angularM n 0 ≤ 3/2) : Realizes s n K (actual hs t) (box s k) := by
  let p := (profile hs).complete hs
  let h := p.hShift n K (centerPrice s n K) (reference n K t)
  let c := p.cShift n K (centerPrice s n K) (reference n K t)
  obtain ⟨hh,hc⟩ := shift_bounds hs ht ht₀ he hb
  have hh' : |h| ≤ (dhShift s : ℝ) := hh.trans (by cases s <;> norm_num [dhShift])
  have hc' : |c| ≤ (dcShift s : ℝ) := hc.trans (by cases s <;> norm_num [dcShift])
  refine {
    H := fun a => series s n K (mode s 1 a) + h
    C := fun a => series s n K (mode s (2+degree s) a) + c
    B := fun a => series s n K (mode s (3+2*degree s) a)
    price := price_bound hs cell hm
    hexact := ?_
    cexact := ?_
    bexact := ?_
    h := fun a _ => shifted (bound_series hs cell (mode s 1 a)) hh'
    c := fun a _ => shifted (bound_series hs cell (mode s (2+degree s) a)) hc'
    bnd := fun a _ => bound_series hs cell (mode s (3+2*degree s) a)
    dh := fun a _ => (step_bound hs cell 1 a h).1
    dc := fun a _ => step_bound hs cell (2+degree s) a c
    hd := value_diff (degree s) (H s n K) h
    cd := value_diff (degree s) (C s n K) c }
  · intro u hu
    rw [Weights.mean_add,Weights.mean_const,mode_mean (by unfold width; omega) n K hu]
    rfl
  · intro u hu
    rw [Weights.mean_add,Weights.mean_const,mode_mean (by unfold width; omega) n K hu]
    rfl
  · intro u hu
    exact (mode_mean (by unfold width; omega : 3+2*degree s+degree s < width s) n K hu).symm

end
end SphericalCovering.AngularLoss.Exterior.C16.Cone.Left
