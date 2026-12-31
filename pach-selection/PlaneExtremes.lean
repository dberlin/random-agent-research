module

public import PachSphericalSupport

@[expose] public section
noncomputable section
namespace PachSelection.Spherical
open Finset Matrix
variable {n : ℕ} {κ : Type} [Fintype κ]
local notation "ι" => Fin n

/-- Normals in a common linear plane. Neither a particular basis for the
    plane nor its dimension being exactly two is required. -/
def Planar (u : ι → κ → ℝ) : Prop :=
  ∃ a b : κ → ℝ, ∀ i, ∃ s t : ℝ, u i = s • a + t • b

private lemma chart {a b x z : κ → ℝ} {s t : ℝ} (h : b ⬝ᵥ z ≠ 0)
    (w : κ → ℝ) (e : w = s • a + t • b) (hw : 0 < w ⬝ᵥ z) :
    w ⬝ᵥ x / (w ⬝ᵥ z) = s/(w ⬝ᵥ z) * (a ⬝ᵥ x - a ⬝ᵥ z * (b ⬝ᵥ x)/(b ⬝ᵥ z)) +
      b ⬝ᵥ x / (b ⬝ᵥ z) := by
  field_simp
  simp only [e,add_dotProduct,smul_dotProduct,smul_eq_mul]
  ring

private lemma bounded_pair (hn : 2 ≤ n) (f : ι → ℝ) :
    ∃ i j : ι, i ≠ j ∧ ∀ k, f i ≤ f k ∧ f k ≤ f j := by
  have h : (univ : Finset ι).Nonempty := card_pos.mp (by simp; omega)
  obtain ⟨i,_,lo⟩ := exists_min_image univ f h
  obtain ⟨j,_,hi⟩ := exists_max_image univ f h
  by_cases he : i=j
  · subst j
    let r : ι := ⟨0,by omega⟩
    let s : ι := ⟨1,hn⟩
    have eq (k : ι) : f i = f k := le_antisymm (lo k (mem_univ _)) (hi k (mem_univ _))
    exact ⟨r,s,fun h => Nat.zero_ne_one (congrArg Fin.val h),fun k => by rw [← eq k,← eq s,← eq r]; simp⟩
  exact ⟨i,j,he,fun k => ⟨lo k (mem_univ _),hi k (mem_univ _)⟩⟩

/-- Normalize rows in the section z·u=1. Each linear test becomes an
    affine function of one scalar, so its minimum occurs at an endpoint. -/
theorem Planar.extremes {u : ι → κ → ℝ} (hu : Planar u) (hn : 2 ≤ n)
    (hp : 0 < chance univ u) :
    ∃ i j : ι, i ≠ j ∧ ∀ x, 0 < u i ⬝ᵥ x → 0 < u j ⬝ᵥ x → ∀ k, 0 < u k ⬝ᵥ x := by
  obtain ⟨z,hz⟩ := (chance_positive u).mp hp
  obtain ⟨a,b,rows⟩ := hu
  have order : ∃ a b : κ → ℝ, b ⬝ᵥ z ≠ 0 ∧ ∀ i, ∃ s t : ℝ, u i = s • a + t • b := by
    by_cases hb : b ⬝ᵥ z = 0
    · refine ⟨b,a,?_,?_⟩
      · intro ha
        let i : ι := ⟨0,by omega⟩
        obtain ⟨s,t,e⟩ := rows i
        have h := hz i
        simp [e,add_dotProduct,smul_dotProduct,ha,hb] at h
      · intro i
        obtain ⟨s,t,e⟩ := rows i
        exact ⟨t,s,e.trans (add_comm _ _)⟩
    exact ⟨a,b,hb,rows⟩
  obtain ⟨v,w,hw,coeff⟩ := order
  choose s t eq using coeff
  let f (i : ι) := s i / (u i ⬝ᵥ z)
  obtain ⟨i,j,ne,range⟩ := bounded_pair hn f
  refine ⟨i,j,ne,fun x hi hj k => ?_⟩
  let c := v ⬝ᵥ x - v ⬝ᵥ z * (w ⬝ᵥ x)/(w ⬝ᵥ z)
  have form (l : ι) : u l ⬝ᵥ x / (u l ⬝ᵥ z) = f l * c + w ⬝ᵥ x / (w ⬝ᵥ z) :=
    chart hw _ (eq l) (hz l)
  have h₀ := div_pos hi (hz i)
  have h₁ := div_pos hj (hz j)
  rw [form] at h₀ h₁
  rw [← div_pos_iff_of_pos_right (hz k),form]
  rcases le_total 0 c with h|h
  · exact h₀.trans_le (add_le_add (mul_le_mul_of_nonneg_right (range k).1 h) le_rfl)
  · exact h₁.trans_le (add_le_add (mul_le_mul_of_nonpos_right (range k).2 h) le_rfl)

end PachSelection.Spherical
