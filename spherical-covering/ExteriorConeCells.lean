module

public import ExteriorConeLeftFinish

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Left
open Real Set

def count : Strip → ℕ | .first => 6 | .second => 4 | .third => 6
def ys : Strip → ℕ | .first => 60 | .second => 60 | .third => 70
def edge (s : Strip) (k : ℕ) : ℚ :=
  let (r,w) : ℚ × ℚ := match s with
    | .first => (1,415/1000)
    | .second => (141/100,59/100)
    | .third => (2,45/100)
  r+w*k/count s

def cutoff : Strip → ℚ | .first | .second => 2 | .third => 9/4
def span (s : Strip) (k : ℕ) := 1/(cutoff s*edge s k)

def lowerA (s : Strip) (k : ℕ) := (edge s k)^2-1
def upperA (s : Strip) (k : ℕ) := ((edge s (k+1))^2-1)*41/40

noncomputable section
variable {s : Strip} {n k : ℕ} {K : ℝ}

structure Cell (s : Strip) (k : ℕ) (K : ℝ) : Prop where
  index : k < count s
  lower : (edge s k : ℝ) ≤ √K
  upper : √K ≤ (edge s (k+1) : ℝ)

lemma count_pos (s : Strip) : 0 < count s := by cases s <;> decide
lemma edge_pos (s : Strip) (k : ℕ) : 0 < (edge s k : ℝ) := by
  cases s <;> norm_num [edge,count] <;> positivity

lemma cover (hs : s.Covers n K) : ∃ k, Cell s k K := by
  have h : (edge s 0 : ℝ) ≤ √K ∧ √K ≤ (edge s (count s) : ℝ) := by
    have hr := covers_rectangle hs
    cases s <;> norm_num [rectangle,edge,count] at hr ⊢ <;> constructor <;> linarith
  have aux (m : ℕ) (h₁ : √K ≤ (edge s (m+1) : ℝ)) :
      ∃ k ≤ m, (edge s k : ℝ) ≤ √K ∧ √K ≤ (edge s (k+1) : ℝ) := by
    induction m with
    | zero => exact ⟨0,le_rfl,h.1,h₁⟩
    | succ i ih =>
      rcases le_total (edge s (i+1) : ℝ) (√K) with hl|hr
      · exact ⟨i+1,le_rfl,hl,h₁⟩
      obtain ⟨j,hj,hj'⟩ := ih hr
      exact ⟨j,Nat.le_succ_of_le hj,hj'⟩
  have := count_pos s
  obtain ⟨k,hk,hl,hr⟩ := aux (count s-1) (by rw [Nat.sub_add_cancel this]; exact h.2)
  exact ⟨k,by omega,hl,hr⟩

lemma Cell.coords (c : Cell s k K) (hs : s.Covers n K) :
    xCoord s (√K) ∈ Icc (2*(k:ℝ)/count s-1) (2*((k:ℝ)+1)/count s-1) ∧
    yCoord s (1/n) ∈ Icc (-1) ((ys s:ℝ)/41-1) := by
  have hl := c.lower
  have hr := c.upper
  have ht : 1/(n:ℝ) ≤ 1/41 := one_div_le_one_div_of_le (by norm_num) hs.1
  rw [one_div] at ht
  cases s <;> norm_num [edge,count,ys,xCoord,yCoord] at hl hr ⊢ <;>
    refine ⟨⟨?_,?_⟩,?_⟩ <;> linarith

lemma Cell.span_bound (c : Cell s k K) : limit s K ∈ Icc (0:ℝ) (span s k) := by
  have hl : (cutoff s : ℝ) = -left s := by cases s <;> norm_num [cutoff,left]
  have hp : 0 < -left s := by cases s <;> norm_num [left]
  have he := edge_pos s k
  have hr := he.trans_le c.lower
  unfold limit span
  push_cast
  rw [hl]
  exact ⟨by positivity,one_div_le_one_div_of_le (mul_pos hp he) (mul_le_mul_of_nonneg_left c.lower hp.le)⟩

lemma Cell.squared (c : Cell s k K) (hs : s.Covers n K) :
    (edge s k : ℝ)^2 ≤ K ∧ K ≤ (edge s (k+1) : ℝ)^2 := by
  have hk := zero_lt_one.trans hs.2.1
  exact ⟨(pow_le_pow_left₀ (edge_pos _ _).le c.lower 2).trans_eq (sq_sqrt hk.le),
    (sq_sqrt hk.le).symm.trans_le (pow_le_pow_left₀ (sqrt_nonneg _) c.upper 2)⟩

lemma Cell.regular (c : Cell s k K) (hs : s.Covers n K) :
    n*regularA n K ∈ Icc (lowerA s k : ℝ) (upperA s k : ℝ) := by
  have hn := hs.1
  have hk := hs.2.1
  have h₁ : 0 < (n:ℝ)-1 := by linarith
  obtain ⟨hl,hr⟩ := c.squared hs
  unfold regularA lowerA upperA
  push_cast
  rw [← mul_div_assoc]
  constructor
  · rw [le_div_iff₀ h₁]
    nlinarith
  · rw [div_le_iff₀ h₁]
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) h₁.le,mul_nonneg (sub_nonneg.mpr hk.le) (sub_nonneg.mpr hn)]

end
end SphericalCovering.AngularLoss.Exterior.C16.Cone.Left
