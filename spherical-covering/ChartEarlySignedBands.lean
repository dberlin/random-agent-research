module

public import ChartEarlySignedCharges
public import ChartEarlySharpAdaptive
public import ChartEarlySharpCut

@[expose] public section
namespace SphericalCovering.ChartEarly.Signed.DirectRows
open ChartGaussian ChartGaussian.Envelope ChartMiddle.Cost

/-- `l,d` bound the degree statistic D. The other entries round the
four radical expressions, √D, and the displacement cap derived from D. -/
structure Band where
  l : ℚ
  d : ℚ
  g : ℚ
  f : ℚ
  t : ℚ
  k : ℚ
  s : ℚ
  cap : ℚ

structure Strip where
  x : ℚ
  y : ℚ
  R : ℚ

variable (b : Band) (w : Strip)

def Band.valid := decide (0 ≤ b.l ∧ b.l ≤ b.d ∧ b.d ≤ 2 ∧
  0 ≤ b.g ∧ 2*b.d ≤ b.g^2 ∧ 0 ≤ b.f ∧ b.d-4/41 ≤ b.f^2 ∧
  0 ≤ b.t ∧ 8-4*b.l ≤ b.t^2 ∧ 0 ≤ b.k ∧ (39/20 ≤ b.k^2 ∨ 3-b.l ≤ b.k^2) ∧
  0 ≤ b.s ∧ b.d ≤ b.s^2 ∧ 0 ≤ b.cap ∧ (59/50 ≤ b.cap ∨ (1 < b.l ∧ (7/8)^2 ≤ (b.l-1)*b.cap^2)))

def Band.c (y : ℚ) : Envelope.Row 3 → ℚ
  | .c1 => b.g
  | .c2 => b.f*y
  | .c3 => 97/100*y^3
  | .c4 => b.t
  | .c5 => b.k*y^2

def Band.q (y : ℚ) : Envelope.Row 4 → ℚ
  | .h1 | .h3 => b.d
  | .h2 => b.s*y
  | .h4 => min 1 (2-b.l)
  | .h5 => 2*y^2/41+b.f*(b.k*y)
  | .h6 | .h7 => y^2
  | .h8 => 4-b.l
  | .h9 => y
  | .h10 => (b.k*y)^2+y^4/41
  | .h11 | .h15 => y^4
  | .h12 => y^4/41+(97/100*y^2)*(b.k*y)
  | .h13 => 4
  | .h14 => 2*y^2

def Strip.valid := decide (0 ≤ w.x ∧ w.x ≤ w.y ∧ 0 ≤ w.R ∧ w.R ≤ 59/50) && Sharp.Adaptive.ok w.x w.R

lemma Strip.check (hw : w.valid = true) :
    (0 ≤ w.x ∧ w.x ≤ w.y ∧ 0 ≤ w.R ∧ w.R ≤ 59/50) ∧ Sharp.Adaptive.ok w.x w.R = true := by
  simpa only [Strip.valid,Bool.and_eq_true,decide_eq_true_eq] using hw

def lead (x : ℚ) := (Window.row.e.lo)*(1-x^2/39)+Window.row.ell.lo*(x^2/39)

def limit := min w.R b.cap

def pass := decide (limit b w * price t3 (b.c w.y) + (limit b w)^2 * price t4 (b.q w.y) <
  min (lead w.x) (lead w.y))

/-- Check adjacency over both axes before transporting the scalar rows. -/
def bandsCover : ℚ → List Band → Bool
  | _, [] => false
  | lo, b::bs => decide (b.l ≤ lo) && b.valid && (decide (2 ≤ b.d) || bandsCover b.d bs)

def stripsCover : ℚ → List Strip → Bool
  | lo, [] => decide (25/4 ≤ lo)
  | lo, w::ws => decide (w.x ≤ lo) && w.valid && stripsCover w.y ws

lemma Band.nonneg (hb : b.valid = true) {y : ℚ} (hy : 0 ≤ y) :
    (∀ i, 0 ≤ b.c y i) ∧ (∀ i, 0 ≤ b.q y i) := by
  obtain ⟨hl,hld,hd,hg,_,hf,_,ht,_,hk,_,hs,_⟩ := of_decide_eq_true hb
  have hd' := hl.trans hld
  have hm : 0 ≤ min 1 (2-b.l) := le_min zero_le_one (sub_nonneg.mpr (hld.trans hd))
  have hh : 0 ≤ 4-b.l := by linarith
  constructor <;> intro i <;> cases i <;> simp only [Band.c,Band.q] <;>
    first | assumption | positivity

lemma Band.contains {D : ℝ} {lo : ℚ} {bs : List Band} (h : bandsCover lo bs = true)
    (hl : (lo:ℝ) ≤ D) (hu : D ≤ 2) : ∃ b ∈ bs, b.valid = true ∧ (b.l:ℝ) ≤ D ∧ D ≤ b.d := by
  induction bs generalizing lo with
  | nil => simp [bandsCover] at h
  | cons b bs ih =>
    simp only [bandsCover,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases le_or_gt D (b.d:ℝ) with hd|hd
    · exact ⟨b,List.mem_cons_self,h.1.2,(Rat.cast_le.mpr h.1.1).trans hl,hd⟩
    · rcases h.2 with hd'|ht
      · have hx : (2:ℝ) ≤ b.d := by exact_mod_cast hd'
        exact False.elim (hd.not_ge (hu.trans hx))
      obtain ⟨a,ha,hx⟩ := ih ht hd.le
      exact ⟨a,List.mem_cons_of_mem _ ha,hx⟩

lemma Strip.contains {ρ : ℝ} {lo : ℚ} {ws : List Strip} (h : stripsCover lo ws = true)
    (hl : (lo:ℝ) ≤ ρ) (hu : ρ^2 ≤ 39) : ∃ w ∈ ws, w.valid = true ∧ (w.x:ℝ) ≤ ρ ∧ ρ ≤ w.y := by
  induction ws generalizing lo with
  | nil =>
    simp only [stripsCover,decide_eq_true_eq] at h
    have hx := Rat.cast_le (K := ℝ) |>.mpr h
    push_cast at hx
    exfalso; nlinarith only [hu,pow_le_pow_left₀ (by norm_num) (hx.trans hl) 2]
  | cons w ws ih =>
    simp only [stripsCover,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases le_total ρ (w.y:ℝ) with hd|hd
    · exact ⟨w,List.mem_cons_self,h.1.2,(Rat.cast_le.mpr h.1.1).trans hl,hd⟩
    · obtain ⟨a,ha,hx⟩ := ih h.2 hd
      exact ⟨a,List.mem_cons_of_mem _ ha,hx⟩

end SphericalCovering.ChartEarly.Signed.DirectRows
