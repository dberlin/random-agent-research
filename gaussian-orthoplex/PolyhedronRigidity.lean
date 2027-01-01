module

public import PolyhedronGap
public import PressurePairs

@[expose] public section
open MeasureTheory ProbabilityTheory Set NormedSpace
open scoped RealInnerProductSpace

namespace GaussianOrthoplex

variable {α : Type*} {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin (2 * d)

theorem signed_directions_injective {u : I → E} (hs : IsSignedONB u) : Function.Injective u := by
  obtain ⟨b, e, he⟩ := hs
  intro i j hij
  obtain ⟨⟨k, p⟩, rfl⟩ := e.surjective i
  obtain ⟨⟨l, q⟩, rfl⟩ := e.surjective j
  rw [he, he] at hij
  have hk : ⟪b k, b k⟫ = 1 := (inner_eq_one_iff_of_norm_eq_one (b.orthonormal.1 k)
    (b.orthonormal.1 k)).mpr rfl
  have h := congrArg (fun z => ⟪b k, z⟫) hij
  by_cases hkl : k = l
  · subst l
    cases p <;> cases q <;> first | rfl | norm_num [inner_neg_right, hk] at h
  · have hz : ⟪b k, b l⟫ = 0 := b.orthonormal.2 hkl
    cases p <;> cases q <;> norm_num [inner_neg_right, hk, hz] at h

/-- No repeated or redundant row survives equality, including a zero normal with a zero level. -/
def IsTangentBox (n : α → E) (h : α → ℝ) (t : ℝ) : Prop :=
  ∃ e : I ≃ α, (∀ i, n i ≠ 0) ∧ (∀ i, h i = ‖n i‖ * t) ∧
    IsSignedONB (fun j => normalize (n (e j)))

theorem forced_tangent_box [Fintype α] {n : α → E} {h : α → ℝ} {t : ℝ}
    (hc : Fintype.card α ≤ 2 * d) {u : I → E} (hs : IsSignedONB u)
    (hfaces : ∀ j, ∃ i, n i ≠ 0 ∧ normalize (n i) = u j ∧ h i = ‖n i‖ * t) :
    IsTangentBox n h t := by
  choose f hf he hh using hfaces
  have hinj : Function.Injective f := by
    intro i j hij
    apply signed_directions_injective hs
    rw [← he i, ← he j, hij]
  have hcard : Fintype.card I = Fintype.card α :=
    le_antisymm (Fintype.card_le_of_injective f hinj) (by rwa [Fintype.card_fin])
  have hb := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩
  refine ⟨Equiv.ofBijective f hb, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨j, rfl⟩ := hb.2 i
    exact hf j
  · intro i
    obtain ⟨j, rfl⟩ := hb.2 i
    exact hh j
  · change IsSignedONB (fun j => normalize (n (f j)))
    rwa [show (fun j => normalize (n (f j))) = u from funext he]

theorem tangent_box_as_cube {n : α → E} {h : α → ℝ} {t : ℝ} (hs : IsTangentBox n h t) :
    ∃ u : I → E, IsSignedONB u ∧ polyhedron n h = {x | ∀ j, ⟪u j, x⟫ ≤ t} := by
  obtain ⟨e, hn, hh, hu⟩ := hs
  refine ⟨_, hu, ?_⟩
  ext x
  have he (i : α) : ⟪n i, x⟫ ≤ h i ↔ ⟪normalize (n i), x⟫ ≤ t := by
    rw [normal_split, hh i, mul_le_mul_iff_right₀ (norm_pos_iff.mpr (hn i))]
  change (∀ i, ⟪n i, x⟫ ≤ h i) ↔ ∀ j, ⟪normalize (n (e j)), x⟫ ≤ t
  constructor
  · exact fun hx j => (he (e j)).mp (hx (e j))
  · intro hx i
    obtain ⟨j, rfl⟩ := e.surjective i
    exact (he _).mpr (hx j)

end GaussianOrthoplex
