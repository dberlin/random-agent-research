module

public import PachCenterFrame
public import PachLemmaThree

@[expose] public section
noncomputable section
namespace PachSelection.OrthantWitness
open MeasureTheory Metric Finset
open scoped RealInnerProductSpace
variable {d : ℕ}
local notation "ι" => Fin d

/-- A one-body comparison, not a simultaneous or spherical statement. -/
def CoreBound (d : ℕ) (b : ℝ) := ∀ C : Set (V d), IsCompact C → Convex ℝ C →
  (interior C).Nonempty → ∃ u, b * volume.real C ≤ volume.real (core C u)

lemma core_center {C : Set (V d)} (hc : Convex ℝ C) {u : V d}
    (hp : 0 < volume.real (core C u)) : u ∈ C := by
  have hn : (core C u).Nonempty := Set.nonempty_iff_ne_empty.mpr fun he => by simp [he] at hp
  obtain ⟨z,hz⟩ := hn
  have h := hc hz.1 hz.2 (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  rwa [show (1/2:ℝ) • (u+z)+(1/2:ℝ) • (u-z) = u by module] at h

lemma core_transfer (hd : 0 < d) {R : ι → Set (V d)} (h : Independent R)
    (hc : ∀ i, Convex ℝ (R i)) (hp : ∀ i, 0 < volume.real (R i))
    (u : ι → V d) (hu : ∀ i, 0 < volume.real (core (closure (R i)) (u i))) :
    Function.Injective (build u) ∧ Admissible (fun i => build u ⁻¹' core (closure (R i)) (u i)) := by
  have hw (s : ι → Bool) : ∃ f : StrongDual ℝ (V d),
      (∀ i, 0 < polarity s i * f (u i)) ∧
      ∀ i, ∀ z ∈ core (closure (R i)) (u i), |f z| ≤ polarity s i * f (u i) := by
    obtain ⟨f,hf,hs⟩ := signed_separator hd h hc hp s
    have he (i : ι) := core_bound (u := u i)
      (show polarity s i = 1 ∨ polarity s i = -1 by unfold polarity; split <;> simp) (hs i)
    exact ⟨f,fun i => core_strict hf (hu i) (he i),he⟩
  refine ⟨build_injective u (fun s => (hw s).imp fun _ hf => hf.1),?_⟩
  intro s
  obtain ⟨f,hs,he⟩ := hw s
  let v : V d := WithLp.toLp 2 fun i => f (u i)
  refine ⟨v,fun i => ?_,?_⟩
  · have hi := hs i
    cases hsi : s i <;> simpa [hsi,polarity,v] using hi
  · intro i x hx
    have hb := he i (build u x) hx
    rw [real_inner]
    change ∑ j, f (u j)*x j ≤ |f (u i)|
    rw [← build_eval]
    refine (le_abs_self _).trans (hb.trans ?_)
    unfold polarity
    split
    · rw [one_mul]; exact le_abs_self _
    · rw [neg_one_mul]; exact neg_le_abs _

/-- The simultaneous inequality for independent convex subsets of the
unit ball. They need not be closed: separation precedes closure, and
only weak inequalities are transported to the closed sets. -/
theorem independent_volume (hd : 0 < d) {b : ℝ} (hb : 0 < b) (hcore : CoreBound d b)
    {R : ι → Set (V d)} (h : Independent R) (hc : ∀ i, Convex ℝ (R i))
    (hp : ∀ i, 0 < volume.real (R i)) (hr : ∀ i, R i ⊆ closedBall 0 1) :
    ∏ i, (b*volume.real (R i)) ≤ (2^d/(d.factorial:ℝ))^d := by
  have hsub (i) := closure_minimal (hr i) isClosed_closedBall
  have hk (i) := (isCompact_closedBall (0 : V d) 1).of_isClosed_subset isClosed_closure (hsub i)
  choose u hu using fun i => hcore _ (hk i) (hc i).closure
    ((nonempty_interior (hc i) (hp i)).mono (interior_mono subset_closure))
  let F (i : ι) := core (closure (R i)) (u i)
  have hle (i) : b*volume.real (R i) ≤ volume.real (F i) :=
    (mul_le_mul_of_nonneg_left (measureReal_mono subset_closure (hk i).measure_lt_top.ne) hb.le).trans
      (hu i)
  have hpos (i) := (mul_pos hb (hp i)).trans_le (hle i)
  obtain ⟨hin,he⟩ := core_transfer hd h hc hp u hpos
  have hnorm (i) : ‖u i‖ ≤ 1 := by
    simpa only [mem_closedBall,dist_zero_right] using hsub i (core_center (hc i).closure (hpos i))
  let e := (LinearEquiv.ofInjectiveEndo (build u) hin).toContinuousLinearEquiv
  have h₁ (i) : IsCompact (build u ⁻¹' F i) :=
    e.toHomeomorph.isClosedEmbedding.isCompact_preimage (core_compact (hk i) (u i))
  have h₂ (i) : Convex ℝ (build u ⁻¹' F i) := (core_convex (hc i).closure (u i)).linear_preimage _
  refine le_trans ?_ (volume_product h₁ h₂ he)
  exact prod_le_prod₀ (fun i _ => (mul_pos hb (hp i)).le)
    (fun i _ => (hle i).trans (pullback_volume hin hnorm (F i)))

end PachSelection.OrthantWitness
