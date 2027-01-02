module

public import ChartHighTemplate

@[expose] public section
namespace SphericalCovering.ChartHighTemplate
open ChartGaussian.TestData ChartFixed ChartHighTree ChartAdaptive
open ChartGaussian.Moments.Mass.Taylor.JetBall ChartPartition ChartShared Real

/-- All bounds move outwards; actual validity flags belong to the inner
certificate and are independent of the signed plan's validity flags. -/
def surrounds (B A : FixedBox) :=
  decide (A.ok = true ∧ B.lo ≤ A.lo ∧ A.hi ≤ B.hi)

def window (w f : Frame) :=
  surrounds w.h f.h && surrounds w.ell f.ell && surrounds w.mult f.mult &&
  surrounds w.gap f.gap && surrounds w.ref.H f.ref.H && surrounds w.ref.line f.ref.line &&
  surrounds w.ref.k₁ f.ref.k₁ && surrounds w.ref.k₂ f.ref.k₂ && surrounds w.mu f.mu &&
  decide (w.lo ≤ f.lo ∧ f.hi ≤ w.hi)

variable {B A : FixedBox} {x : ℝ} {E : Enclosure}

lemma contains (h : surrounds B A = true) (hx : A.Contains x) : B.Contains x := by
  obtain ⟨ha,hl,hu⟩ := of_decide_eq_true h
  intro _
  exact ⟨(div_le_div_of_nonneg_right (by exact_mod_cast hl) S_pos.le).trans (hx ha).1,
    (hx ha).2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hu) S_pos.le)⟩

lemma spans (h : surrounds B A = true) (he : Spans A E) : Spans B E :=
  ⟨contains h he.lo,contains h he.hi⟩

variable {w f : Frame} {I : ChartQuotient.Input.Hull} {a b : ℝ}

lemma fits (h : window w f = true) (e : Fits f I E a b) : Fits w I E a b := by
  simp only [window,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩,h₇⟩,h₈⟩,h₉⟩,hl,hu⟩ := h
  exact ⟨spans h₁ e.h,spans h₂ e.ell,spans h₃ e.mult,contains h₄ e.gap,e.positive,
    ⟨spans h₅ e.ref.axial,spans h₆ e.ref.line,spans h₇ e.ref.one,spans h₈ e.ref.two⟩,
    spans h₉ e.mu,(ChartDerivBox.grid_mono _ hl).trans e.lo,
    e.hi.trans (ChartDerivBox.grid_mono _ hu)⟩

/-- One signed mesh is certified against a window encompassing several
moving reference intervals. Each inner clip uses its own narrow quotient,
curvature, displacement and regular-moment bounds. -/
theorem grouped {s : Card} {q : Costs} {m : Mesh s.start} {order : ℕ}
    (psi : Enclosure) (path : PricePath s.n order s.center)
    (h : s.valid q m = true) (hw : window w s.frame = true) (hm : m.pass s.n w s.mass = true)
    (bounds : (Card.data (Card.affine_of_valid h) path).input.Quotients (s.hull psi))
    (rows : Rows s.n s.left s.U s.δ q.real 0 (√((s.n:ℝ)-2))) :
    Checked s.n s.left s.right := by
  refine Card.checkedWith psi path h (fits hw (Card.fits psi ?_)) hm bounds rows
  simp only [Card.valid,Bool.and_eq_true] at h
  exact h.1.1.2

end SphericalCovering.ChartHighTemplate
