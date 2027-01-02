module

public import ChartHighRowsData

@[expose] public section
namespace SphericalCovering.ChartHighRows
open ChartGaussian ChartGaussian.Moments ChartGaussian.Inversion ChartGaussian.TestData
open ChartMiddle ChartMiddle.Cost ChartMiddle.Regular

def lead (f : Bool → Box) : Box := sub (product P (f true)) (scale (1/2) (f false))

def cubic (p : Pattern) : Box :=
  sub (product Q (cubes true p)) (scale (1/6) (cubes false p))

def row (R Y Z rad : ℚ) : Data :=
  ⟨R,Y,Z,1/2000,rad,5,lead ChartHighRows.E,lead ChartHighRows.L,ChartHighRows.cubic⟩

noncomputable section
variable {u : ℝ} {F : Base}

private lemma sum_six {n : ℕ} {A : Label 3 n} {p : Pattern}
    (he : (List.ofFn (powers A)).Perm (p ++ List.replicate (n-p.length) 0)) : p.sum = 6 := by
  simpa [List.sum_ofFn,powers_sum,List.sum_replicate] using he.sum_eq.symm

lemma Enclosed.blocks (h : Enclosed u F) (σ : Setoid (Slot 3)) :
    (Cost.select 101 ChartHighRows.cubic σ).Contains
      (tangentQ (5/2) * block (n := 101) (regular F u true) σ -
        block (n := 101) (regular F u false) σ / 6) := by
  unfold block
  split
  · next hσ =>
    let A := hσ.choose
    obtain ⟨p,hs,hp,he⟩ := to_pattern (powers A)
    have hsum := sum_six he
    have hz := shape_of_perm hp he
    have ha : Setoid.ker A = σ := hσ.choose_spec
    have eq := select_compatible 101 ChartHighRows.cubic A p hs hp he
    rw [ha] at eq
    rw [eq]
    have hh := (tangent_at.2.product (h.raw true _ p hs hz hsum)).sub
      ((h.raw false _ p hs hz hsum).scale (a := 1/6) (by norm_num))
    push_cast at hh
    rw [show ∀ z : ℝ, 1/6*z = z/6 from fun z => by ring] at hh
    exact hh
  · next hσ =>
    have he : ¬ ∃ p, represents 101 σ p := by
      rintro ⟨p,A,hA,_⟩; exact hσ ⟨A,hA⟩
    simp [Cost.select,he,Enclosure.Contains]

/-- Changing the quartic or its upper parameter does not change the regular
moment obligations. No upper bound from a middle-dimensional slab is used. -/
lemma Enclosed.checks (h : Enclosed u F) (w : Fin 4 ↪ Fin 101) (R Y Z rad : ℚ)
    (U : ℝ) (poly : Polynomial ℝ) :
    RegularChecks F { ((row R Y Z rad).choice w).input 18 (1/2000) with U, poly } u := by
  obtain ⟨he,hl⟩ := h.orbit true w
  obtain ⟨he',hl'⟩ := h.orbit false w
  have h₁ := (tangent_at.1.product he).sub (he'.scale (a := 1/2) (by norm_num))
  have h₂ := (tangent_at.1.product hl).sub (hl'.scale (a := 1/2) (by norm_num))
  push_cast at h₁ h₂
  rw [show ∀ z : ℝ, 1/2*z = z/2 from fun z => by ring] at h₁ h₂
  exact ⟨h₁,h₂,h.blocks⟩

end
end SphericalCovering.ChartHighRows
