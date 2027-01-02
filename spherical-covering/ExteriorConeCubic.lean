module

public import ExteriorConeRegions
public import ExteriorSupport
import all ExteriorSupport

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Left
open Finset Support Set

structure CubicRow where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

/-- Signed low modes and the absolute mass of all remaining modes, shared by all cells. -/
structure CubicData where
  row₀ : CubicRow
  row₁ : CubicRow
  tail : ℤ

def lowRow (f : ℕ → ℕ → ℤ) (j : ℕ) : CubicRow :=
  ⟨f 0 j, f 1 j, f 2 j, f 3 j⟩

def cubicData (s : Strip) (f : ℕ → ℕ → ℤ) : CubicData :=
  let rest := fun j => zsum (fun i => |f (4+i) j|) (nr s-4)
  ⟨lowRow f 0, lowRow f 1, rest 0 + rest 1 +
    zsum (fun j => zsum (fun i => |f i (2+j)|) (nr s)) (nt s-2)⟩

def cubicScale (N : ℕ) : ℤ := 3*(N:ℤ)^3*41

def atHeight (p : CubicData) (y : ℤ) : CubicRow :=
  ⟨41*p.row₀.a+y*p.row₁.a, 41*p.row₀.b+y*p.row₁.b,
   41*p.row₀.c+y*p.row₁.c, 41*p.row₀.d+y*p.row₁.d⟩

/-- Endpoint control (`step = 0`) or its inward derivative correction (`step = ±2`). -/
def cubicControl (p : CubicRow) (n z step : ℤ) : ℤ :=
  3*n^3*p.a + (3*z+step)*n^2*p.b + (3*(2*z*z-n*n)+step*4*z)*n*p.c +
    (3*(4*z^3-3*z*n*n)+step*(12*z*z-3*n*n))*p.d

def hull (a b : ℤ × ℤ) : ℤ × ℤ := (min a.1 b.1, max a.2 b.2)

def ends (a b : ℤ) : ℤ × ℤ := (min a b, max a b)

def rowHull (p : CubicRow) (n z : ℤ) :=
  hull (ends (cubicControl p n z 0) (cubicControl p n z 2))
    (ends (cubicControl p n (z+2) (-2)) (cubicControl p n (z+2) 0))

/-- Integer bounds with denominator `cubicScale N`, before field normalization. -/
def enclose (N c ys : ℕ) (p : CubicData) : ℤ × ℤ :=
  let z := 2*(c:ℤ)-N
  let h := hull (rowHull (atHeight p (-41)) N z) (rowHull (atHeight p ((ys:ℤ)-41)) N z)
  let e := cubicScale N * p.tail
  (h.1-e, h.2+e)

noncomputable section

private def interval (b : ℤ × ℤ) := Icc (b.1:ℝ) (b.2:ℝ)

private lemma hull_sub (a b : ℤ × ℤ) :
    interval a ⊆ interval (hull a b) ∧ interval b ⊆ interval (hull a b) := by
  simp only [interval,hull,Int.cast_min,Int.cast_max]
  exact ⟨Icc_subset_Icc (min_le_left _ _) (le_max_left _ _),
    Icc_subset_Icc (min_le_right _ _) (le_max_right _ _)⟩

private lemma ends_mem (a b : ℤ) : (a:ℝ) ∈ interval (ends a b) ∧ (b:ℝ) ∈ interval (ends a b) := by
  simp only [interval,ends,Int.cast_min,Int.cast_max]
  exact ⟨⟨min_le_left _ _, le_max_left _ _⟩, ⟨min_le_right _ _, le_max_right _ _⟩⟩

private def mix (t a b : ℝ) := (1-t)*a+t*b

private lemma mix_mem {t a b : ℝ} {h : ℤ × ℤ} (ht : t ∈ Icc (0:ℝ) 1)
    (ha : a ∈ interval h) (hb : b ∈ interval h) : mix t a b ∈ interval h :=
  convex_Icc _ _ ha hb (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)

private def poly (p : CubicRow) (x : ℝ) :=
  (p.a:ℝ) + p.b*x + p.c*(2*x^2-1) + p.d*(4*x^3-3*x)

private lemma row_mem (p : CubicRow) (n z : ℤ) (x t : ℝ) (ht : t ∈ Icc (0:ℝ) 1)
    (hx : (n:ℝ)*x = z+2*t) : 3*(n:ℝ)^3*poly p x ∈ interval (rowHull p n z) := by
  let a := cubicControl p n z 0
  let b := cubicControl p n z 2
  let c := cubicControl p n (z+2) (-2)
  let d := cubicControl p n (z+2) 0
  obtain ⟨hl,hr⟩ := hull_sub (ends a b) (ends c d)
  have hab := mix_mem ht (hl (ends_mem a b).1) (hl (ends_mem a b).2)
  have hbc := mix_mem ht (hl (ends_mem a b).2) (hr (ends_mem c d).1)
  have hcd := mix_mem ht (hr (ends_mem c d).1) (hr (ends_mem c d).2)
  refine Eq.mp (congrArg (fun w => w ∈ interval (rowHull p n z)) ?_)
    (mix_mem ht (mix_mem ht hab hbc) (mix_mem ht hbc hcd))
  simp only [mix,a,b,c,d,cubicControl,poly]
  push_cast
  rw [show (z:ℝ) = n*x-2*t by linarith only [hx]]
  ring

private lemma head_mem (p : CubicData) (n z : ℤ) (ys : ℕ) (x y t : ℝ)
    (ht : t ∈ Icc (0:ℝ) 1) (hx : (n:ℝ)*x = z+2*t) (hy : y ∈ Icc (-1) ((ys:ℝ)/41-1)) :
    3*(n:ℝ)^3*41*(poly p.row₀ x + poly p.row₁ x*y) ∈ interval
      (hull (rowHull (atHeight p (-41)) n z) (rowHull (atHeight p ((ys:ℤ)-41)) n z)) := by
  obtain ⟨v,hv,he⟩ : ∃ v ∈ Icc (0:ℝ) 1, y = (ys:ℝ)/41*v-1 := by
    by_cases h : ys = 0
    · subst ys
      refine ⟨0,⟨le_rfl,zero_le_one⟩,?_⟩
      push_cast at hy ⊢
      linarith [hy.1,hy.2]
    have hh : 0 < (ys:ℝ)/41 := by positivity
    refine ⟨(y+1)/(ys/41),⟨div_nonneg (by linarith [hy.1]) hh.le,
      (div_le_one hh).mpr (by linarith [hy.2])⟩,?_⟩
    rw [mul_div_cancel₀ _ hh.ne',add_sub_cancel_right]
  obtain ⟨hl,hr⟩ := hull_sub (rowHull (atHeight p (-41)) n z)
    (rowHull (atHeight p ((ys:ℤ)-41)) n z)
  convert mix_mem hv (hl (row_mem _ n z x t ht hx)) (hr (row_mem _ n z x t ht hx)) using 1
  rw [he]
  simp only [mix,poly,atHeight]
  push_cast
  ring

private lemma tail_bound (f : ℕ → ℕ → ℤ) (j a m : ℕ) {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |∑ i ∈ range m, (f (a+i) j : ℝ)*cheb x (a+i)*cheb y j| ≤
      (zsum (fun i => |f (a+i) j|) m : ℝ) := by
  rw [cast_zsum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul,abs_mul,Int.cast_abs]
  exact (mul_le_of_le_one_right (by positivity) (cheb_bound hy j)).trans
    (mul_le_of_le_one_right (abs_nonneg _) (cheb_bound hx _))

private lemma row_error (s : Strip) (f : ℕ → ℕ → ℤ) (j : ℕ) {x y : ℝ}
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |(∑ i ∈ range (nr s), (f i j : ℝ)*cheb x i*cheb y j) - poly (lowRow f j) x*cheb y j| ≤
      (zsum (fun i => |f (4+i) j|) (nr s-4) : ℝ) := by
  have h : (∑ i ∈ range 4, (f i j : ℝ)*cheb x i*cheb y j) = poly (lowRow f j) x*cheb y j := by
    rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_one]
    simp only [cheb,poly,lowRow]
    ring
  rw [show nr s = 4+(nr s-4) by cases s <;> decide, sum_range_add, h,
    add_sub_cancel_left, Nat.add_sub_cancel_left]
  exact tail_bound f j 4 _ hx hy

private lemma series_error (s : Strip) (f : ℕ → ℕ → ℤ) {x y : ℝ}
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |(∑ j ∈ range (nt s), ∑ i ∈ range (nr s), (f i j : ℝ)*cheb x i*cheb y j) -
      (poly (cubicData s f).row₀ x + poly (cubicData s f).row₁ x*y)| ≤
      ((cubicData s f).tail : ℝ) := by
  have h₀ := row_error s f 0 hx hy
  have h₁ := row_error s f 1 hx hy
  rw [show poly (lowRow f 0) x*cheb y 0 = poly (lowRow f 0) x by simp [cheb]] at h₀
  rw [show cheb y 1 = y by simp [cheb]] at h₁
  simp only [cubicData,Int.cast_add]
  rw [show nt s = 2+(nt s-2) by cases s <;> decide, sum_range_add, Nat.add_sub_cancel_left,
    sum_range_succ, sum_range_one, add_sub_right_comm, add_sub_add_comm]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h₀ h₁)) ?_)
  rw [cast_zsum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  simpa only [zero_add] using tail_bound f (2+j) 0 (nr s) hx hy

theorem enclose_sound (s : Strip) (f : ℕ → ℕ → ℤ) {N c ys : ℕ} {x y : ℝ}
    (hN : 0 < N) (hc : c < N) (hys : ys ≤ 82)
    (hx : x ∈ Icc (2*(c:ℝ)/N-1) (2*((c:ℝ)+1)/N-1)) (hy : y ∈ Icc (-1) ((ys:ℝ)/41-1)) :
    (cubicScale N : ℝ) * (∑ j ∈ range (nt s), ∑ i ∈ range (nr s), (f i j : ℝ)*cheb x i*cheb y j) ∈
      Icc ((enclose N c ys (cubicData s f)).1 : ℝ) ((enclose N c ys (cubicData s f)).2 : ℝ) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hl := (div_le_iff₀ hn).mp (sub_le_iff_le_add.mp hx.1)
  have hr := (le_div_iff₀ hn).mp (le_sub_iff_add_le.mp hx.2)
  have hx' : |x| ≤ 1 := abs_le.mpr ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) c],
    by nlinarith [show (c:ℝ)+1 ≤ N by exact_mod_cast hc]⟩
  have hy' : |y| ≤ 1 := abs_le.mpr ⟨hy.1,by linarith [hy.2,show (ys:ℝ) ≤ 82 by exact_mod_cast hys]⟩
  let t := ((x+1)*N-2*c)/2
  have ht : t ∈ Icc (0:ℝ) 1 := by unfold t; constructor <;> linarith
  have hh := head_mem (cubicData s f) N (2*(c:ℤ)-N) ys x y t ht (by unfold t; push_cast; ring) hy
  have hs : (cubicScale N : ℝ) = 3*((N:ℤ):ℝ)^3*41 := by simp [cubicScale]
  have hp : 0 < (cubicScale N : ℝ) := by rw [hs]; positivity
  have he := mul_le_mul_of_nonneg_left (series_error s f hx' hy') hp.le
  rw [← abs_of_pos hp,← abs_mul,mul_sub,abs_of_pos hp] at he
  rw [← hs] at hh
  simp only [enclose,Int.cast_sub,Int.cast_add,Int.cast_mul,Set.mem_Icc]
  constructor <;> linarith only [hh.1,hh.2,(abs_le.mp he).1,(abs_le.mp he).2]

end
end SphericalCovering.AngularLoss.Exterior.C16.Cone.Left
