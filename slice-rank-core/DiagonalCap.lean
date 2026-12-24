module

public import Generated
public import Mathlib.GroupTheory.CosetCover
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
noncomputable section
namespace SliceCore.Block
open Classical

variable {I V F Z : Type} [Field F] {A D : Finset I} {S : I → Finset V} {t b : ℕ}

/-- Restriction to the supported grid on the active axes is injective. -/
theorem small_finrank [Nonempty V] (W : Submodule F (Table I V F))
    (ho : ∀ u ∈ W, On D u) (hf : ∀ u ∈ W, Fits S D u)
    (hb : ∀ i ∈ D, (S i).card ≤ b) : Module.finrank F W ≤ b ^ D.card := by
  let X := (i : ↥D) → ↥(S i.val)
  let extend (y : X) (i : I) : V :=
    if h : i ∈ D then (y ⟨i, h⟩).val else Classical.choice ‹Nonempty V›
  let ev : W →ₗ[F] (X → F) :=
    { toFun := fun u y => u.val (extend y)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective ev := by
    apply (injective_iff_map_eq_zero ev).mpr
    intro u hu
    apply Subtype.ext
    funext x
    by_contra hx
    let y : X := fun i => ⟨x i, hf _ u.property x hx i i.property⟩
    apply hx
    exact (ho _ u.property x (extend y) (fun i hi => by simp [extend, hi, y])).trans
      (congrFun hu y)
  refine (LinearMap.finrank_le_finrank_of_injective hinj).trans ?_
  unfold X
  rw [Module.finrank_pi, Fintype.card_pi]
  calc
    _ ≤ ∏ _ : ↥D, b := Finset.prod_le_prod fun i _ => by
      simpa only [Fintype.card_coe] using hb i i.property
    _ = _ := by simp

private theorem common_form [Infinite F] [Fintype Z] {M : Type} [AddCommGroup M] [Module F M]
    (W : Submodule F M) (T : Z → M) (hn : ∀ z, T z ∉ W) :
    ∃ L : M →ₗ[F] F, (∀ x ∈ W, L x = 0) ∧ ∀ z, L (T z) ≠ 0 := by
  let Q := M ⧸ W
  let K (z : Z) : Submodule F (Module.Dual F Q) :=
    LinearMap.ker (Module.Dual.eval F Q (W.mkQ (T z)))
  have hex : ∃ f : Module.Dual F Q, ∀ z, f ∉ K z := by
    by_contra! h
    have cover : (⋃ z, (K z : Set (Module.Dual F Q))) = Set.univ :=
      Set.eq_univ_of_forall fun f => Set.mem_iUnion.mpr (h f)
    obtain ⟨z, hz⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ cover
    have hnz : W.mkQ (T z) ≠ 0 := by simpa using hn z
    obtain ⟨g, hg⟩ := Module.Projective.exists_dual_ne_zero F hnz
    exact hg (show g ∈ K z by rw [hz]; trivial)
  obtain ⟨f, hf⟩ := hex
  refine ⟨f.comp W.mkQ, fun x hx => ?_, fun z => hf z⟩
  rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr hx,
    map_zero]

private def supported (F : Type) [Field F] (D : Finset I) (S : I → Finset V) :
    Submodule F (Table I V F) where
  carrier := {u | On D u ∧ Fits S D u}
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ h => (h rfl).elim⟩
  add_mem' := by
    rintro u v ⟨hu, fu⟩ ⟨hv, fv⟩
    refine ⟨fun x y h => congrArg₂ (· + ·) (hu x y h) (hv x y h), fun x hx => ?_⟩
    by_cases h : u x = 0
    · exact fv x (by simpa [h] using hx)
    · exact fu x h
  smul_mem' := by
    rintro c u ⟨hu, fu⟩
    exact ⟨fun x y h => congrArg (c • ·) (hu x y h),
      fun x hx => fu x fun h => hx (by simp [h])⟩

variable [Fintype I] [Fintype V] [Nonempty V]

private theorem span_bound (L : Table I V F →ₗ[F] F) (C U : Z → Table I V F)
    (hu : ∀ w, On D (U w) ∧ Fits S D (U w)) (hb : ∀ i ∈ D, (S i).card ≤ b) :
    Module.finrank F (Submodule.span F (Set.range fun w z => L (C z * U w))) ≤ b ^ D.card := by
  let W := supported F D S
  let f : W →ₗ[F] (Z → F) :=
    { toFun := fun u z => L (C z * u.val)
      map_add' := by intros; funext; simp [mul_add]
      map_smul' := by intros; funext; simp }
  refine le_trans (Submodule.finrank_mono (show _ ≤ LinearMap.range f from ?_))
    (f.finrank_range_le.trans (small_finrank W (D := D) (S := S)
      (fun _ h => h.1) (fun _ h => h.2) hb))
  apply Submodule.span_le.mpr
  rintro _ ⟨w, rfl⟩
  exact ⟨⟨U w, hu w⟩, rfl⟩

variable [Fintype Z]

private theorem rank_sum_bound {J : Type} [Fintype J] (M : J → Matrix Z Z F) :
    (∑ i, M i).rank ≤ ∑ i, (M i).rank := by
  let W (i : J) := Submodule.span F (Set.range (M i).col)
  let f : ((i : J) → W i) →ₗ[F] (Z → F) :=
    { toFun := fun x => ∑ i, (x i).val
      map_add' := by intros; simp [Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum] }
  simp only [Matrix.rank_eq_finrank_span_cols]
  refine le_trans (Submodule.finrank_mono (show _ ≤ LinearMap.range f from ?_))
    (f.finrank_range_le.trans_eq (Module.finrank_pi_fintype F))
  apply Submodule.span_le.mpr
  rintro _ ⟨w, rfl⟩
  refine ⟨fun i => ⟨(M i).col w, Submodule.subset_span ⟨w, rfl⟩⟩, ?_⟩
  funext z
  simp [f, Matrix.col, Matrix.sum_apply]

/-- Simultaneous separation preserves a diagonal test; each split contributes at most
one smaller-side dimension to its rank. -/
theorem diagonal_cap [Infinite F] (sep : Separates A V F t b) (G : System A V F t)
    (D : Fin (t+1) → Finset I) (sub : ∀ i, D i ⊆ A)
    (C U : Fin (t+1) → Z → Table I V F) (hc : ∀ i z, On (A \ D i) (C i z))
    (hu : ∀ i z, On (D i) (U i z))
    (diag : ∀ z w, (∑ i, C i z * U i w) ∈ G.space ↔ z ≠ w) :
    Fintype.card Z ≤ (t+1) * b ^ (A.card / 2) := by
  let T (z : Z) := ∑ i, C i z * U i z
  have ht (z : Z) : On A (T z) := by
    intro x y h
    simp only [T, Finset.sum_apply, Pi.mul_apply]
    exact Finset.sum_congr rfl fun i _ => congrArg₂ (· * ·)
      (hc i z x y fun j hj => h j (Finset.sdiff_subset hj))
      (hu i z x y fun j hj => h j (sub i hj))
  obtain ⟨P, S, hb, hs, hn⟩ := sep (fun _ => G) T ht fun z h => (diag z z).mp h rfl
  obtain ⟨L, hl, hnz⟩ := common_form (P.image G).space (fun z => P.act A (T z)) hn
  let c i z := P.act (A \ D i) (C i z)
  let u i w := P.act (D i) (U i w)
  let M (i : Fin (t+1)) : Matrix Z Z F := Matrix.of fun z w => L (c i z * u i w)
  have entries (z w : Z) : (∑ i, M i) z w = L (P.act A (∑ i, C i z * U i w)) := by
    rw [Matrix.sum_apply, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => congrArg L (P.split (sub i) (hc i z) (hu i w)).symm
  have full : (∑ i, M i).rank = Fintype.card Z := by
    have heq : (∑ i, M i) = Matrix.diagonal (fun z => L (P.act A (T z))) := by
      ext z w
      rw [entries, Matrix.diagonal_apply]
      split
      · subst w; rfl
      · exact hl _ (P.map_mem G ((diag z w).mpr ‹z ≠ w›))
    rw [heq, Matrix.rank_diagonal]
    exact Fintype.card_congr (Equiv.subtypeUnivEquiv hnz)
  rw [← full]
  refine (rank_sum_bound M).trans ?_
  calc
    _ ≤ ∑ _ : Fin (t+1), b ^ (A.card / 2) := by
      apply Finset.sum_le_sum
      intro i _
      have right : (M i).rank ≤ b ^ (D i).card := by
        rw [Matrix.rank_eq_finrank_span_cols]
        exact span_bound L (c i) (u i) (S := S) (D := D i)
          (fun w => ⟨P.localize (sub i) (hu i w), hs (sub i) (hu i w)⟩)
          (fun j hj => hb j (sub i hj))
      have left : (M i).rank ≤ b ^ (A \ D i).card := by
        rw [Matrix.rank_eq_finrank_span_row]
        have hr : (M i).row = fun z w => L (u i w * c i z) := by
          funext z w
          exact congrArg L (mul_comm _ _)
        rw [hr]
        exact span_bound L (u i) (c i) (S := S) (D := A \ D i)
          (fun z => ⟨P.localize Finset.sdiff_subset (hc i z), hs Finset.sdiff_subset (hc i z)⟩)
          (fun j hj => hb j (Finset.sdiff_subset hj))
      rw [Finset.card_sdiff_of_subset (sub i)] at left
      by_cases h : b = 0
      · subst b
        by_cases hd : (D i).card = 0
        · rw [hd, Nat.sub_zero] at left
          by_cases ha : A.card = 0
          · simpa [ha] using left
          · rw [zero_pow ha] at left
            exact left.trans (Nat.zero_le _)
        · rw [zero_pow hd] at right
          exact right.trans (Nat.zero_le _)
      · by_cases hd : (D i).card ≤ A.card / 2
        · exact right.trans (Nat.pow_le_pow_right (by omega) hd)
        · exact left.trans (Nat.pow_le_pow_right (by omega) (by omega))
    _ = _ := by simp

#print axioms small_finrank
#print axioms diagonal_cap
end SliceCore.Block
