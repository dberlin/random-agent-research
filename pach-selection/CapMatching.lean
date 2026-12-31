module

public import CapSelections
public import CapEmpirical
public import LogObstruction

@[expose] public section
noncomputable section
namespace PachSelection.LiftBound.Cap
open MeasureTheory Metric Finset OrthantWitness ApexGap ApexSection Filter WithLp
open scoped Classical
variable {k n : ℕ}
local notation "ι" => Fin (k+1)
local notation "E" => PachPoint k

lemma compact_support (hk : 63 ≤ k) : ∃ K : Set E, IsCompact K ∧ (color hk).μ Kᶜ = 0 ∧
    ∀ y ∈ K, direction y ∈ cut k := by
  let K := closedBall (0:E) ((k:ℝ)+1) ∩ direction ⁻¹' cut k
  have hc : IsCompact K := (isCompact_closedBall _ _).inter_right
    ((isClosed_le continuous_const (by fun_prop) : IsClosed (cut k)).preimage continuous_direction)
  refine ⟨K,hc,?_,fun _ h => h.2⟩
  change law k Kᶜ = 0
  rw [law_apply hc.measurableSet.compl]
  have h : source k ∩ affine ⁻¹' Kᶜ = ∅ := by
    have he := restricted_sector (cut k)
    rw [Set.inter_self,← source_sector] at he
    refine Set.eq_empty_of_forall_notMem fun x hx => hx.2 ⟨affine_bound hx.1,?_⟩
    exact (show x ∈ source k ∩ affine ⁻¹' (direction ⁻¹' cut k) by rw [he]; exact hx.1).2
  rw [h,measure_empty,mul_zero]

/-- Per-color guarantees are on the empirical law of the indexed list.
    Every deletion is charged to the original uniform weights. -/
def Robust (x : Fin n → E) :=
  (points x).card = n ∧ (∀ i, direction (x i) ∈ cut k) ∧
    SecondMoment (empiricalWeight n) (rows x) (1/(3*((k:ℝ)+1))) ∧
    Nonempty (Coupling (empiricalWeight n) (rows x) 6 (1/((k:ℝ)+1)^2)) ∧
    ∀ s : Finset (Fin n), (∑ i ∈ sᶜ, empiricalWeight n i) ≤ 2/((k:ℝ)+1)^3 →
      ballKappa (k+1) / (12*Real.exp 1) ≤ volume.real (capHull (rows x) s)

private lemma robust_of (hk : 63 ≤ k) (hn : 0 < n) (x : Fin n → E) (hi : Function.Injective x)
    (hc : ∀ i, direction (x i) ∈ cut k)
    (hm : SecondMoment (empiricalWeight n) (rows x) (1/(3*((k:ℝ)+1))))
    (hu : Nonempty (Coupling (empiricalWeight n) (rows x) 6 (1/((k:ℝ)+1)^2))) : Robust x := by
  refine ⟨?_,hc,hm,hu,?_⟩
  · rw [points,card_image_of_injective _ hi,card_univ,Fintype.card_fin]
  intro s hs
  obtain ⟨c⟩ := hu
  rw [← Nat.cast_succ] at hs c hm
  exact cap_volume (by omega) (fun _ => by unfold empiricalWeight; positivity) (empirical_total hn)
    (fun i => (direction_norm (x i)).le) hm c hs

/-- The finite obstruction following Theorem 2‴. The law, GP allocation,
    coupling, covariance, deleted volume and upper angle comparison are
    all derived, independently of the uniform sharp lower rate. -/
theorem matching (hk : 63 ≤ k) :
    ∀ᶠ n : ℕ in atTop, ∃ X : ι → Fin n → E,
      Function.Injective (Function.uncurry X) ∧
      (∀ e : ι ↪ ι × Fin n, AffineIndependent ℝ (Function.uncurry X ∘ e)) ∧
      (∀ i, Robust (X i)) ∧
      ∀ Y : ι → Finset E, (∀ i, Y i ⊆ points (X i)) → ∀ p : E,
        (∀ y : ι → E, (∀ i, y i ∈ Y i) → p ∈ convexHull ℝ (Set.range y)) →
        ∃ i, ((Y i).card:ℝ) ≤ 4 * regularSolidAngle k * n := by
  obtain ⟨K,hc,hK,hcap⟩ := compact_support hk
  have hr := regularSolidAngle_pos (by omega : 0 < k)
  obtain ⟨q,hq,hf,hgrid⟩ := grid_obstruction (fun _ => color hk) (fun _ => K) (fun _ => hc)
    (fun _ => hK) (show 0 < 7/2*regularSolidAngle k by positivity) (by
      intro S p hp
      obtain ⟨i,h⟩ := obstruction hk S p hp
      exact ⟨i,h.trans_lt (by linarith only [hr])⟩)
  obtain ⟨α,inst,P,hp,near⟩ := refine_grid hc q hq hf (show 0 < 1/((k:ℝ)+1)^2 by positivity)
  let m := Fintype.card α
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (7*m),
    eventually_ge_atTop (64*(k+1)*m)] with n hn hlarge hsize
  obtain ⟨A⟩ := allocate _ (fun _ => measureReal_nonneg) (P.total (color hk).μ) n
  obtain ⟨x,generic,hx⟩ := realize hk P A hc hK
  have inj := generic.inj (by omega)
  let X := Function.curry x
  have good (i : ι) (j : Fin n) : X i j ∈ K ∧ P.tag (X i j) = A.cell j := hx (i,j)
  refine ⟨X,inj,generic.affine_independent,?_,
    selected _ P A q hp X good hlarge hr hgrid⟩
  intro i
  have hi : Function.Injective (X i) := fun _ _ he => congrArg Prod.snd (inj he)
  exact robust_of hk hn (X i) hi (fun j => hcap _ (good i j).1)
    (empirical_moment hk P A hK near (X i) (good i) hn (by exact_mod_cast hsize))
    (coupling hk P A hK near (X i) (good i) hn (show m ≤ n by omega))

end PachSelection.LiftBound.Cap
