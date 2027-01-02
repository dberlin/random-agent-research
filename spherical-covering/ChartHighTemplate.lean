module

public import ChartHighTemplateCosts

@[expose] public section
namespace SphericalCovering.ChartHighTemplate.Card
open ChartGaussian.TestData ChartGaussian.Moments.Mass.Taylor.JetBall ChartFixed ChartHighTree
open ChartMesh ChartShared ChartAdaptive ChartPartition Real

variable (s : Card)

def aligned : Bool :=
  let f := s.frame
  let mu := fun x : ℚ => 1-(x-1)/((s.n:ℚ)-1)
  decide (low f.h ≤ high f.h ∧ low f.ell ≤ high f.ell ∧ low f.mult ≤ high f.mult ∧
    low f.gap ≤ high f.gap ∧ 0 < high f.gap ∧ low f.ref.H ≤ high f.ref.H ∧
    low f.ref.line ≤ high f.ref.line ∧ low f.ref.k₁ ≤ high f.ref.k₁ ∧
    low f.ref.k₂ ≤ high f.ref.k₂ ∧ low f.mu ≤ mu s.U ∧ mu s.U ≤ high f.mu ∧
    low f.mu ≤ mu s.left ∧ mu s.left ≤ high f.mu ∧
    (f.lo:ℚ)/4096 ≤ s.c-|s.v| ∧ s.c+|s.v| ≤ (f.hi:ℚ)/4096)

def covers : Bool :=
  decide (1 ≤ s.left ∧ s.U ≤ (s.n:ℚ) ∧ s.right+s.n*s.δ ≤ s.U ∧
    (s.start:ℚ)/4096 ≤ 2*s.left/s.n-1)

def valid (q : Costs) (m : Mesh s.start) :=
  s.affine && s.affordable && s.drift && s.aligned && s.covers && s.priced q m

noncomputable section
variable {s} {q : Costs} {m : Mesh s.start} {order : ℕ}

lemma fits (psi : Enclosure) (h : s.aligned = true) :
    Fits s.frame (s.hull psi) (band s.n s.left s.U) (s.c-|((s.v):ℝ)|) (s.c+|((s.v):ℝ)|) := by
  simp only [aligned,decide_eq_true_eq,← Rat.cast_le (K := ℝ),← Rat.cast_lt (K := ℝ)] at h
  push_cast at h
  simp only [low_cast,high_cast] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄,h₁₅⟩ := h
  refine ⟨spans_of_order h₁,spans_of_order h₂,spans_of_order h₃,(spans_of_order h₄).hi,h₅,
    ⟨spans_of_order h₆,spans_of_order h₇,spans_of_order h₈,spans_of_order h₉⟩,
    ⟨fun _ => ⟨h₁₀,h₁₁⟩,fun _ => ⟨h₁₂,h₁₃⟩⟩,?_,?_⟩
  · simpa only [ChartDerivBox.grid,Nat.cast_ofNat] using h₁₄
  · simpa only [ChartDerivBox.grid,Nat.cast_ofNat] using h₁₅

lemma affine_of_valid (h : s.valid q m = true) : s.affine = true := by
  simp only [valid,Bool.and_eq_true] at h
  exact h.1.1.1.1.1

/-- All framing decisions are independent of the price checkpoint, the
quotient proof and the regular-moment row subdivision. -/
theorem checkedBy (psi : Enclosure) (path : PricePath s.n order s.center)
    (h : s.valid q m = true)
    (verify : 1 ≤ (s.left:ℝ) → (s.U:ℝ) ≤ s.n → 1 < s.n →
      s.mass.Contains (s.budget.mass (s.hull psi)) →
      Tests s.n (s.hull psi) (s.c-|(s.v:ℝ)|) (s.c+|(s.v:ℝ)|) s.left s.U (atGrid s.start)
        (s.budget.mass (s.hull psi)) m.kappa.error m.line.error m.transverse.error m.correction.error)
    (bounds : (data (affine_of_valid h) path).input.Quotients (s.hull psi))
    (rows : Rows s.n s.left s.U s.δ q.real 0 (√((s.n:ℝ)-2))) :
    Checked s.n s.left s.right := by
  have ha := affine_of_valid h
  simp only [valid,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨_,hb⟩,hd⟩,_⟩,hc⟩,hp⟩ := h
  simp only [covers,decide_eq_true_eq,← Rat.cast_le (K := ℝ)] at hc
  push_cast at hc
  obtain ⟨hl,hu,hr,hs⟩ := hc
  obtain ⟨haff,hmass⟩ := pass psi hb
  obtain ⟨hell,hloss⟩ := loss psi hb hd
  have tests := verify hl hu (by have := haff.dimension; omega) hmass
  have hleft := left_eq ha path
  have hright := right_eq ha path
  exact .whole ⟨data ha path,s.hull psi,s.budget,q.real,atGrid s.start,s.left,s.U,s.δ,
    m.kappa.error,m.line.error,m.transverse.error,m.correction.error,haff,bounds,hell,hleft.ge,
    by rw [hright]; exact hr,hloss,hs,components psi hp,tests,rows⟩ hleft.le hright.ge

theorem checkedWith (psi : Enclosure) (path : PricePath s.n order s.center)
    (h : s.valid q m = true) {frame : Frame}
    (hf : Fits frame (s.hull psi) (band s.n s.left s.U) (s.c-|(s.v:ℝ)|) (s.c+|(s.v:ℝ)|))
    (hm : m.pass s.n frame s.mass = true)
    (bounds : (data (affine_of_valid h) path).input.Quotients (s.hull psi))
    (rows : Rows s.n s.left s.U s.δ q.real 0 (√((s.n:ℝ)-2))) :
    Checked s.n s.left s.right :=
  checkedBy psi path h (fun hl hu hn hmass => Mesh.tests hf hmass hl hu hn hm) bounds rows

theorem checked (psi : Enclosure) (path : PricePath s.n order s.center)
    (h : s.valid q m = true) (hm : m.pass s.n s.frame s.mass = true)
    (bounds : (data (affine_of_valid h) path).input.Quotients (s.hull psi))
    (rows : Rows s.n s.left s.U s.δ q.real 0 (√((s.n:ℝ)-2))) :
    Checked s.n s.left s.right := by
  refine checkedWith psi path h (fits psi ?_) hm bounds rows
  simp only [valid,Bool.and_eq_true] at h
  exact h.1.1.2

end
end SphericalCovering.ChartHighTemplate.Card
