module

public import PachCoordinates
public import PachPayment

/-! Construct the projective chart separately on each replacement fiber. -/

@[expose] public section

namespace PachSelection

open Finset Matrix MeasureTheory Module

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ι → Type*}

abbrev ShiftSpace (i : ι) := EuclideanSpace ℝ {l // l ≠ i}

/-- Simultaneously reindex the colors and ambient coordinates so `i` is first. -/
def chartRow (i : ι) (x : ι → ℝ) : EuclideanSpace ℝ (Option {l // l ≠ i}) :=
  WithLp.toLp 2 (fun l => x (Equiv.optionSubtypeNe i l))

theorem chartRow_unit (i : ι) (x : ι → ℝ) (hx : x ⬝ᵥ x = 1) : ‖chartRow i x‖ = 1 := by
  have h : ‖chartRow i x‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    exact ((Equiv.optionSubtypeNe i).sum_comp (fun j => x j * x j)).trans hx
  nlinarith [norm_nonneg (chartRow i x)]

variable (X : ∀ i, κ i → ι → ℝ)

def chartRows (i : ι) (J : ∀ l, κ l) (l : {l // l ≠ i}) := chartRow i (X l (J l))

theorem chartRows_det (i : ι) (J : ∀ l, κ l) :
    (RowCoordinates.D (chartRows X i J) (chartRow i (X i (J i)))).det =
      (Matrix.of fun l => X l (J l)).det := by
  refine Eq.trans ?_ (Matrix.det_submatrix_equiv_self (Equiv.optionSubtypeNe i) _)
  congr 1
  ext a b
  cases a <;> rfl

variable (hd : ∀ J : ∀ l, κ l, (Matrix.of fun l => X l (J l)).det ≠ 0)

/-- The sampled row certifies independence, but contributes no data to the chart. -/
def chartCoordinates (i : ι) (J : ∀ l, κ l)
    (hd : ∀ I : ∀ l, κ l, (Matrix.of fun l => X l (I l)).det ≠ 0) :
    RowCoordinates (chartRows X i J) :=
  RowCoordinates.ofIndependent (RowCoordinates.independent_of_det_ne_zero
    (x := chartRow i (X i (J i))) (by rw [chartRows_det]; exact hd J))

def assembleChart (i : ι) (r : {l // l ≠ i} → EuclideanSpace ℝ (Option {l // l ≠ i}))
    (hr : LinearIndependent ℝ r) : FiberChart (κ i) (ShiftSpace i) :=
  let C := RowCoordinates.ofIndependent hr
  ⟨C.B, C.inj, fun j => C.w (chartRow i (X i j)), fun j => C.sgn (chartRow i (X i j))⟩

def frameChart (i : ι) (J : ∀ l, κ l)
    (hd : ∀ I : ∀ l, κ l, (Matrix.of fun l => X l (I l)).det ≠ 0) : FiberChart (κ i) (ShiftSpace i) :=
  assembleChart X i (chartRows X i J) (chartCoordinates X i J hd).independent

theorem frameChart_update (i : ι) (J : ∀ l, κ l) (j : κ i) :
    frameChart X i (Function.update J i j) hd = frameChart X i J hd := by
  have he : chartRows X i (Function.update J i j) = chartRows X i J := by
    funext l
    simp only [chartRows, Function.update_of_ne l.property]
  unfold frameChart
  exact (show ∀ r s, r = s → ∀ hr hs, assembleChart X i r hr = assembleChart X i s hs from by
    rintro r _ rfl hr hs; rfl) _ _ he (chartCoordinates X i (Function.update J i j) hd).independent
      (chartCoordinates X i J hd).independent

theorem frameChart_det (hX : ∀ i j, X i j ⬝ᵥ X i j = 1) (i : ι) (J : ∀ l, κ l) :
    |(Matrix.of fun l => X l (J l)).det| =
      |(frameChart X i J hd).B.det| / (frameChart X i J hd).height (J i) := by
  rw [← chartRows_det X i J]
  exact (chartCoordinates X i J hd).abs_det_of_det_ne_zero _
    (chartRow_unit i _ (hX i (J i))) (by rw [chartRows_det]; exact hd J)

variable [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]

/-- The same optimized frame works for every color and all measurable trims.
The other shifts are fixed when choosing the trim. -/
theorem exists_balanced_frame_light [∀ i, Nonempty (κ i)]
    (V : ∀ i, κ i → ι → ℝ) (p : ∀ i, κ i → ℝ)
    (hV : ∀ i j, V i j ⬝ᵥ V i j = 1)
    (hdet : ∀ J : ∀ i, κ i, (Matrix.of fun i => V i (J i)).det ≠ 0)
    (hp : ∀ i j, 0 < p i j) (hs : ∀ i, ∑ j, p i j = 1) :
    ∃ Y ∈ closure (frameOrbit V), ∃ q ∈ frameLaws κ,
      ∃ h : ∀ J : ∀ l, κ l, (Matrix.of fun l => Y l (J l)).det ≠ 0,
      (∀ i j, Y i j ⬝ᵥ Y i j = 1) ∧ (∀ i j, 0 < q i j) ∧
      (∀ J, 0 < frameWeight q Y J) ∧ (∑ i, frameMoment (q i) (Y i)) = 1 ∧
      (∀ i j, q i j * √(replacementMoment q Y i j) ≤ p i j * √(∑ J, frameWeight q Y J)) ∧
      ∀ (i : ι) (K H : Set (ShiftSpace i)) (α η : ℝ),
        MeasurableSet K → 0 < volume.real K → MeasurableSet H → H ⊆ K → 0 < α → 0 ≤ η →
        (∑ J, frameWeight q Y J * (frameChart Y i J h).light K H (p i) α η (J i)) ≤
          √((∑ J, frameWeight q Y J) * Fintype.card ι) *
            (α * (1 + η) ^ Fintype.card ι * Fintype.card ι *
              volume.real (Metric.closedBall (0 : WithLp 2 (ShiftSpace i × ℝ)) 1) / volume.real K) := by
  obtain ⟨Y, hy, q, hq, hu, hpos, hw, hiso, hb⟩ := exists_balanced_frame V p hV hdet hp hs
  have h (J : ∀ l, κ l) : (Matrix.of fun l => Y l (J l)).det ≠ 0 := by
    intro he
    have hz := hw J
    simp [frameWeight, he] at hz
  refine ⟨Y, hy, q, hq, h, hu, hpos, hw, hiso, hb, ?_⟩
  intro i K H α η hK hvol hH hHK hα hη
  have dim : finrank ℝ (ShiftSpace i) + 1 = Fintype.card ι := by
    rw [finrank_euclideanSpace, ← Fintype.card_option]
    exact Fintype.card_congr (Equiv.optionSubtypeNe i)
  have he := balancedFrame_light_payment Y p q i hq (fun j => (hp i j).le) (hb i)
    (fun J => frameChart Y i J h) (frameChart_update Y h i) (frameChart_det Y h hu i)
    hK hvol hH hHK hα hη
  rw [← Nat.cast_add_one, dim] at he
  exact he

end

end PachSelection

end
