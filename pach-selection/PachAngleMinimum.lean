module

public import PachAngleReindex
public import PachAngleRealization

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex

open Finset FacetWeights Orthant
variable {n q : ℕ}
local notation "ι" => Fin (n+2)

def faces (n q : ℕ) := powersetCard q (univ : Finset (Fin (n+2)))

lemma mem_faces {I : Finset ι} : I ∈ faces n q ↔ I.card = q := by simp [faces]

lemma faces_nonempty (hqn : q ≤ n) : (faces n q).Nonempty := by
  obtain ⟨I, _, hc⟩ := exists_subset_card_eq (s := (univ : Finset ι))
    (show q ≤ (univ : Finset ι).card by simp; omega)
  exact ⟨I, mem_faces.mpr hc⟩

/-- The scalar regular benchmark; any set of the right cardinality gives it. -/
def benchmark (hqn : q ≤ n) := regularAngle (faces_nonempty hqn).choose

lemma benchmark_eq (hqn : q ≤ n) {I : Finset ι} (hc : I.card = q) :
    benchmark hqn = regularAngle I :=
  regularAngle_eq ((mem_faces.mp (faces_nonempty hqn).choose_spec).trans hc.symm)

/-- The least normalized angle among the faces of codimension `q`. -/
def minimumAngle (T : FacetSimplex n) (hqn : q ≤ n) : ℝ :=
  ((faces n q).image T.internalAngle).min' ((faces_nonempty hqn).image _)

lemma minimum_attained (T : FacetSimplex n) (hqn : q ≤ n) :
    ∃ I : Finset ι, I.card = q ∧ T.internalAngle I = T.minimumAngle hqn := by
  obtain ⟨I, hi, he⟩ := mem_image.mp (min'_mem _ ((faces_nonempty hqn).image T.internalAngle))
  exact ⟨I, mem_faces.mp hi, he⟩

lemma minimum_le (T : FacetSimplex n) (hqn : q ≤ n) {I : Finset ι} (hc : I.card = q) :
    T.minimumAngle hqn ≤ T.internalAngle I :=
  min'_le _ _ (mem_image_of_mem _ (mem_faces.mpr hc))

/-- The union of the two growing-codimension classes in Theorem 13. -/
def Admissible (T : FacetSimplex n) (q : ℕ) : Prop :=
  (∀ i j, i ≠ j → -(T.u i ⬝ᵥ T.u j) ≤ 1 / (100 * (q : ℝ)^4)) ∨
    (400 * q^6 ≤ n+1 ∧ ∀ i j, i ≠ j → T.u i ⬝ᵥ T.u j ≤ 0)

lemma regular_admissible (T : FacetSimplex n) (hr : T.Regular)
    (h : s n ≤ 1 / (100 * (q : ℝ)^4) ∨ 400 * q^6 ≤ n+1) : T.Admissible q := by
  rcases h with h | h
  · left
    intro i j hij
    rw [T.normals_of_regular hr, regular, ite_eq_right hij, neg_neg]
    exact h
  · refine Or.inr ⟨h, ?_⟩
    intro i j hij
    rw [T.normals_of_regular hr, regular, ite_eq_right hij]
    exact neg_nonpos.mpr (by unfold s; positivity)

lemma admissible_dimension (T : FacetSimplex n) (h : T.Admissible q) :
    s n ≤ 1 / (100 * (q : ℝ)^4) ∨ 400 * q^6 ≤ n+1 := by
  rcases h with h | h
  · obtain ⟨i,j,hij,he⟩ := edge_attained T.weights.x
    exact Or.inl (T.weights.s_le.trans (he.symm.trans_le (h i j hij)))
  · exact Or.inr h.1

lemma minimum_regular (T : FacetSimplex n) (hqn : q ≤ n) (hr : T.Regular) :
    T.minimumAngle hqn = benchmark hqn := by
  obtain ⟨I,hc,he⟩ := T.minimum_attained hqn
  rw [← he, T.regular_attains hr, benchmark_eq hqn hc]

/-- Theorem 13, growing codimensions: a scalar comparison and its equality
case, with the minimum taken over the finite set of actual face angles. -/
theorem minimum_comparison (hP : Plackett ι) (hq : 4 ≤ q) (hqn : q ≤ n)
    (T : FacetSimplex n) (ha : T.Admissible q) :
    T.minimumAngle hqn ≤ benchmark hqn ∧ (T.minimumAngle hqn = benchmark hqn ↔ T.Regular) := by
  obtain ⟨⟨I,hI,hle⟩,heq⟩ := T.growing_comparison hP q hq hqn ha
  refine ⟨(T.minimum_le hqn hI).trans (hle.trans_eq (benchmark_eq hqn hI).symm),
    ⟨fun he => heq.mp ?_, T.minimum_regular hqn⟩⟩
  intro J hJ
  rw [← benchmark_eq hqn hJ, ← he]
  exact T.minimum_le hqn hJ

/-- The maximum is attained, not merely approached. The dimension premise
here is equivalent to nonemptiness of the admissible class. -/
theorem maximum_attained (hP : Plackett ι) (hq : 4 ≤ q) (hqn : q ≤ n)
    (h : s n ≤ 1 / (100 * (q : ℝ)^4) ∨ 400 * q^6 ≤ n+1) :
    IsGreatest {r : ℝ | ∃ T : FacetSimplex n, T.Admissible q ∧ T.minimumAngle hqn = r}
      (benchmark hqn) := by
  obtain ⟨T,hr⟩ := regular_exists n
  refine ⟨⟨T,T.regular_admissible hr h,T.minimum_regular hqn hr⟩,?_⟩
  rintro _ ⟨U,hu,rfl⟩
  exact (minimum_comparison hP hq hqn U hu).1

end PachSelection.FacetSimplex
