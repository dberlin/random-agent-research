module

public import PachOrthantWitness

@[expose] public section
noncomputable section
namespace PachSelection.OrthantWitness
open MeasureTheory Submodule Finset
open scoped RealInnerProductSpace
variable {d : ℕ}
local notation "ι" => Fin d
variable {E : Fin d → Set (V d)}

/-- Averaging support at the two chord endpoints cancels the displacement
along the chosen axis. We use the sum of the normalized witnesses, so no
division by two is necessary. -/
lemma Admissible.center (h : Admissible E) (j : ι) :
    Admissible (fun i => steiner (axis j) (E i)) := by
  intro s
  obtain ⟨v,hv,hE,hj⟩ := normalized h s j
  obtain ⟨w,hw,hF,hj'⟩ := normalized h (toggle s j) j
  have hc : v j + w j = 0 := by rw [hj,hj']; cases he : s j <;> simp [toggle,he]
  obtain ⟨ha,he⟩ := agrees_add hv (reflected_agrees j hw)
  refine ⟨v+flip j w,ha,?_⟩
  rintro i x ⟨u,hu,hx,hy⟩
  have hx' := hE i _ hx
  have hy' := hF i _ hy
  have hr : ⟪flip j x,w⟫ = ⟪x,flip j w⟫ := by
    simpa only [flip_flip] using ((flip j).inner_map_map x (flip j w))
  change ⟪flip j x + u,w⟫ ≤ _ at hy'
  rw [inner_add_left] at hx' hy'
  rw [hr] at hy'
  have hz : ⟪u,v⟫+⟪u,w⟫ = 0 := by
    obtain ⟨t,rfl⟩ := mem_span_singleton.mp hu
    rw [real_inner_smul_left,real_inner_smul_left,EuclideanSpace.inner_single_left,
      EuclideanSpace.inner_single_left]
    simpa [mul_add] using congrArg (t * ·) hc
  have hab : |flip j w i| = |w i| := by rw [flip_apply]; split <;> simp
  rw [inner_add_right,he,hab]
  linarith only [hx',hy',hz]

def SymmetricOn (F : ι → Set (V d)) (J : Finset ι) :=
  ∀ j ∈ J, ∀ i, ∀ x ∈ F i, flip j x ∈ F i

lemma center_symmetry {J : Finset ι} (h : SymmetricOn E J) (j : ι) :
    SymmetricOn (fun i => steiner (axis j) (E i)) (insert j J) := by
  rintro k hk i x ⟨v,hv,hx,hy⟩
  change flip j x+v ∈ E i at hy
  by_cases hkj : k = j
  · subst k
    refine ⟨v,hv,hy,?_⟩
    change flip j (flip j x)+v ∈ E i
    rwa [flip_flip]
  · have hk' := (mem_insert.mp hk).resolve_left hkj
    have h₁ := h k hk' i _ hx
    have h₂ := h k hk' i _ hy
    rw [map_add,flip_axis hkj hv] at h₁ h₂
    rw [flip_comm] at h₂
    exact ⟨v,hv,h₁,h₂⟩

lemma simultaneous (hE : Admissible E) (hc : ∀ i, IsCompact (E i))
    (hv : ∀ i, Convex ℝ (E i)) (J : Finset ι) :
    ∃ F : ι → Set (V d), Admissible F ∧ SymmetricOn F J ∧
      ∀ i, IsCompact (F i) ∧ Convex ℝ (F i) ∧ volume (F i) = volume (E i) := by
  induction J using Finset.induction_on with
  | empty => exact ⟨E,hE,by simp [SymmetricOn],fun i => ⟨hc i,hv i,rfl⟩⟩
  | @insert j J _ ih =>
    obtain ⟨F,hF,hs,hb⟩ := ih
    refine ⟨fun i => steiner (axis j) (F i),hF.center j,center_symmetry hs j,fun i => ?_⟩
    obtain ⟨h₁,h₂,h₃⟩ := hb i
    exact ⟨steiner_compact _ h₁,steiner_convex _ h₂,(steiner_volume _ (axis_rank j) h₁ h₂).trans h₃⟩

lemma absolute_mem (hs : SymmetricOn E univ) (i : ι) (x : V d) (hx : x ∈ E i) :
    WithLp.toLp 2 (fun j => |x j|) ∈ E i := by
  let g (J : Finset ι) := WithLp.toLp 2 (fun j => if j ∈ J then |x j| else x j)
  have h (J : Finset ι) : g J ∈ E i := by
    induction J using Finset.induction_on with
    | empty => simpa [g] using hx
    | @insert j J hj ih =>
      by_cases hp : 0 ≤ x j
      · have he : g (insert j J) = g J := by
          ext k
          by_cases hk : k = j
          · subst k; simp [g,abs_of_nonneg hp]
          · simp [g,hk]
        rwa [he]
      · have he : g (insert j J) = flip j (g J) := by
          ext k
          by_cases hk : k = j
          · subst k; simp [g,hj,flip_apply,abs_of_neg (not_le.mp hp)]
          · simp [g,hk,flip_apply]
        rw [he]
        exact hs j (mem_univ _) i _ ih
  simpa [g] using h univ

end PachSelection.OrthantWitness
