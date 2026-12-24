module

public import Generated
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Order.Filter.Finite

@[expose] public section
noncomputable section
namespace SliceCore.Block
open Classical Filter

variable {V W J F : Type} [Field F] [AddCommGroup W] [Module F W]

private def directionMap (L : Submodule F (V → W)) (a : V → F) : W →ₗ[F] ((V → W) ⧸ L) :=
  L.mkQ.comp (LinearMap.pi fun v => a v • LinearMap.id)

private theorem directionMap_zero (L : Submodule F (V → W)) (a : V → F) (w : W) :
    directionMap L a w = 0 ↔ (fun v => a v • w) ∈ L :=
  Submodule.Quotient.mk_eq_zero L

variable [FiniteDimensional F W]

/-- On the quotient by N, a good direction has a left inverse. Every bad parameter
on a line with that leading direction is an eigenvalue of one endomorphism. -/
private theorem direction_line (L : Submodule F (V → W)) (N : Submodule F W)
    (hN : ∀ f : V → W, (∀ v, f v ∈ N) → f ∈ L) (a b : V → F)
    (ha : ∀ w : W, (fun v => a v • w) ∈ L → w ∈ N) :
    ∀ᶠ t : F in cofinite, ∀ w : W, (fun v => (b v + t * a v) • w) ∈ L → w ∈ N := by
  have hk (c : V → F) : N ≤ LinearMap.ker (directionMap L c) := by
    intro w hw
    exact (directionMap_zero L c w).mpr (hN _ fun v => N.smul_mem _ hw)
  have hker : LinearMap.ker (directionMap L a) ≤ N := fun w hw =>
    ha w ((directionMap_zero L a w).mp hw)
  obtain ⟨r, hr⟩ := (N.liftQ _ (hk a)).exists_leftInverse_of_injective
    (N.ker_liftQ_eq_bot _ _ hker)
  let T : Module.End F (W ⧸ N) := -(r.comp (N.liftQ _ (hk b)))
  filter_upwards [T.finite_hasEigenvalue.eventually_cofinite_notMem] with t ht w hw
  by_contra hn
  apply ht
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := N.mkQ w)
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, mt (Submodule.Quotient.mk_eq_zero N).mp hn⟩
  have he : directionMap L b w + t • directionMap L a w = 0 := by
    change L.mkQ (fun v => b v • w) + t • L.mkQ (fun v => a v • w) = 0
    rw [← map_smul, ← map_add]
    apply (Submodule.Quotient.mk_eq_zero L).mpr
    simpa only [add_smul, mul_smul, Pi.add_def, Pi.smul_def] using hw
  have hrw : r (directionMap L a w) = N.mkQ w := DFunLike.congr_fun hr (N.mkQ w)
  change -r (directionMap L b w) = t • N.mkQ w
  have h := congrArg r he
  rw [map_add, map_smul, hrw, map_zero] at h
  exact (eq_neg_of_add_eq_zero_right h).symm

/-- Choose one direction over `B` supported exactly on `X` which works for every quotient. -/
theorem avoid_directions [Fintype V] [Fintype J] (B : Subfield F) [Infinite B]
    (X : Finset V) (ne : X.Nonempty) (L : J → Submodule F (V → W)) (N : J → Submodule F W)
    (pivot : ∀ j, ∃ z ∈ X, ∀ w : W, (fun v => if v = z then w else 0) ∈ L j → w ∈ N j)
    (contains : ∀ j (f : V → W), (∀ v, f v ∈ N j) → f ∈ L j) :
    ∃ a : V → F, (∀ v, a v ∈ B) ∧ (∀ v ∉ X, a v = 0) ∧ (∀ v ∈ X, a v ≠ 0) ∧
      ∀ j (w : W), (fun v => a v • w) ∈ L j → w ∈ N j := by
  obtain ⟨_, _⟩ := ne
  let good (a : V → F) (j : J) := ∀ w : W, (fun v => a v • w) ∈ L j → w ∈ N j
  suffices ∀ s : Finset J, ∃ a : V → F, (∀ v, a v ∈ B) ∧ (∀ v ∉ X, a v = 0) ∧
      (∀ v ∈ X, a v ≠ 0) ∧ ∀ j ∈ s, good a j by
    simpa only [Finset.mem_univ, forall_true_left, good] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun v => if v ∈ X then 1 else 0, fun v => by by_cases h : v ∈ X <;> simp [h],
      fun _ h => by simp [h], fun _ h => by simp [h], by simp⟩
  | @insert j s _ ih =>
    obtain ⟨a, ma, ha, ha', hs⟩ := ih
    obtain ⟨z, hz, hp⟩ := pivot j
    let b : V → F := fun v => if v = z then 1 else 0
    have hb : good b j := by
      intro w hw
      apply hp
      simpa only [b, ite_smul, one_smul, zero_smul] using hw
    have old : ∀ᶠ t : F in cofinite, ∀ k ∈ s, good (fun v => b v + t * a v) k :=
      (eventually_all_finset s).mpr fun k hk => direction_line _ _ (contains k) a b (hs k hk)
    have fresh : ∀ᶠ t : F in cofinite, good (fun v => a v + t⁻¹ * b v) j :=
      inv_injective.tendsto_cofinite.eventually (direction_line _ _ (contains j) b a hb)
    have inf : (B : Set F).Infinite := Set.infinite_coe_iff.mp (inferInstance : Infinite B)
    obtain ⟨t, mt, ⟨⟨ht, ht'⟩, ho⟩, hf⟩ := (inf.frequently_cofinite.and_eventually
      ((((eventually_cofinite_ne (0 : F)).and (eventually_cofinite_ne (-1 / a z))).and old).and
        fresh)).exists
    refine ⟨fun v => b v + t * a v, ?_, ?_, ?_, ?_⟩
    · intro v
      apply B.add_mem _ (B.mul_mem mt (ma v))
      unfold b
      split <;> simp
    · intro v hv
      have hvz : v ≠ z := fun h => hv (h ▸ hz)
      simp [b, hvz, ha v hv]
    · intro v hv
      by_cases h : v = z
      · subst v
        simp only [b, ite_true]
        intro he
        exact ht' ((eq_div_iff (ha' z hz)).mpr (eq_neg_of_add_eq_zero_right he))
      · simpa [b, h] using mul_ne_zero ht (ha' v hv)
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · intro w hw
        apply hf
        have h := (L k).smul_mem t⁻¹ hw
        simpa only [Pi.smul_def, add_smul, mul_smul, smul_add, inv_smul_smul₀ ht,
          add_comm] using h
      · exact ho k hk

#check avoid_directions
#print axioms avoid_directions
end SliceCore.Block
