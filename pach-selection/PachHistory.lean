module

public import PachForcedRows
public import PachOrderedGram

/-! Recover ordered witnesses from the simultaneous construction and price each good Gram. -/

@[expose] public section

namespace PachSelection

open Matrix Finset WithLp Module

variable {d : ℕ} {ι : Fin d → Type*}

private theorem sp_range (f : Fin d → EuclideanSpace ℝ (Fin d)) (I : Finset (Fin d)) :
    sp f I = Submodule.span ℝ (f '' (I : Set (Fin d))) := by
  rw [Set.image_eq_range]
  rfl

private theorem sp_update (f : Fin d → EuclideanSpace ℝ (Fin d)) (I : Finset (Fin d))
    {i : Fin d} (h : i ∉ I) (x : EuclideanSpace ℝ (Fin d)) :
    sp (Function.update f i x) I = sp f I := by
  rw [sp_range, sp_range]
  exact congrArg (Submodule.span ℝ) (Set.image_congr fun j hj =>
    Function.update_of_ne (show j ≠ i from fun e => h (e ▸ hj)) _ _)

/-- Time stamps impose the construction order only on selected colours. -/
structure RowHistory (w : ∀ i, ι i → ℝ) (v : ∀ i, ι i → Fin d → ℝ)
    (E : Fin d → Matrix (Fin d) (Fin d) ℝ) (t : ℝ) (S : Finset (Fin d))
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (a : Fin d → ℕ)
    (x : Fin d → EuclideanSpace ℝ (Fin d)) (τ : Fin d → ℕ) (G : Fin d → Finset (Fin d)) : Prop where
  span_eq : sp x S = W
  inj : Set.InjOn τ (S : Set (Fin d))
  bound : ∀ j ∈ S, τ j < S.card
  chosen : ∀ j ∈ S, ∃ r, 0 < w j r ∧ x j = toLp 2 (v j r)
  count : ∀ k, (S.filter (fun j => k ∈ G j)).card = a k
  step : ∀ j ∈ S, let z := res x τ S j
                  let u := NormedSpace.normalize z
                  t ≤ ‖z‖ ∧ ‖u‖ = 1 ∧ ∀ k ∈ G j, ∀ y ∈ (sp x (prev τ S j)).map
                    (E k).toEuclideanLin, t ≤ ‖(E k).toEuclideanLin u - y‖

variable {w : ∀ i, ι i → ℝ} {v : ∀ i, ι i → Fin d → ℝ}
    {E : Fin d → Matrix (Fin d) (Fin d) ℝ} {t : ℝ} {S : Finset (Fin d)}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {a : Fin d → ℕ}

theorem ForcedRows.history (f : ForcedRows w v E t S W a) :
    ∃ x τ G, RowHistory w v E t S W a x τ G := by
  induction f with
  | nil => exact ⟨0, 0, fun _ => ∅, by constructor <;> simp [sp_range, Set.InjOn]⟩
  | @step S W a earlier i fresh r pos B _ h ih =>
    obtain ⟨x, τ, G, H⟩ := ih
    let y := toLp 2 (v i r)
    let X := Function.update x i y
    let T := Function.update τ i S.card
    let F := Function.update G i B
    have ne (j) (hj : j ∈ S) : j ≠ i := fun e => fresh (e ▸ hj)
    have hT (j) (hj : j ∈ S) : T j = τ j := Function.update_of_ne (ne j hj) _ _
    have hF (j) (hj : j ∈ S) : F j = G j := Function.update_of_ne (ne j hj) _ _
    have hX (j) (hj : j ∈ S) : X j = x j := Function.update_of_ne (ne j hj) _ _
    have old : sp X S = W := (sp_update x S fresh y).trans H.span_eq
    have last : prev T (insert i S) i = S := by
      ext j
      simp only [prev, mem_filter, mem_insert]
      refine ⟨fun h => h.1.resolve_left (fun e => h.2.ne (congrArg T e)), fun hj => ?_⟩
      exact ⟨Or.inr hj, by rw [hT j hj]; simpa [T] using H.bound j hj⟩
    have prior (j) (hj : j ∈ S) : sp X (prev T (insert i S) j) = sp x (prev τ S j) := by
      have he : prev T (insert i S) j = prev τ S j := by
        ext l
        simp only [prev, mem_filter, mem_insert, hT j hj]
        constructor
        · rintro ⟨rfl | hl, lt⟩
          · simp [T] at lt
            exact False.elim (lt.asymm (H.bound j hj))
          · exact ⟨hl, (hT l hl) ▸ lt⟩
        · rintro ⟨hl, lt⟩
          exact ⟨Or.inr hl, by rw [hT l hl]; exact lt⟩
      rw [he]
      exact sp_update x _ (fun h => fresh (mem_filter.mp h).1) _
    refine ⟨X, T, F, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [sp_range, coe_insert, Set.image_insert_eq, Submodule.span_insert, ← sp_range, old, sup_comm]
      simp [X, y]
    · intro j hj l hl e
      rcases mem_insert.mp hj with rfl | hjS <;> rcases mem_insert.mp hl with rfl | hlS
      · rfl
      · rw [hT l hlS] at e
        exact False.elim ((H.bound l hlS).ne (by simpa [T] using e.symm))
      · rw [hT j hjS] at e
        exact False.elim ((H.bound j hjS).ne (by simpa [T] using e))
      · rw [hT j hjS, hT l hlS] at e
        exact H.inj hjS hlS e
    · intro j hj
      rw [card_insert_of_notMem fresh]
      rcases mem_insert.mp hj with rfl | hj
      · simp [T]
      · rw [hT j hj]; exact (H.bound j hj).trans (Nat.lt_succ_self _)
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact ⟨r, pos, by simp [X, y]⟩
      · rw [hX j hj]; exact H.chosen j hj
    · intro k
      have eq : S.filter (fun j => k ∈ F j) = S.filter (fun j => k ∈ G j) :=
        filter_congr fun j hj => by rw [hF j hj]
      rw [filter_insert, eq]
      have out : i ∉ S.filter (fun j => k ∈ G j) := fun h => fresh (mem_filter.mp h).1
      by_cases hk : k ∈ B <;> simp [F, hk, card_insert_of_notMem out, H.count]
    · intro j hj
      dsimp only [res]
      rcases mem_insert.mp hj with rfl | hj
      · simp only [last, old]
        simp only [X, F, Function.update_self]
        exact ⟨h.1, h.2.1, h.2.2.2.2⟩
      · simp only [prior j hj, hX j hj, hF j hj]
        exact H.step j hj

variable {x : Fin d → EuclideanSpace ℝ (Fin d)} {τ : Fin d → ℕ} {G : Fin d → Finset (Fin d)}

/-- In particular no invertibility hypothesis on the projected family is needed. -/
theorem RowHistory.grams (h : RowHistory w v E t S W a x τ G) (ht : 0 ≤ t) :
    (t ^ S.card) ^ 2 ≤ (gramOn x S).det ∧
    ∀ k, (t ^ a k) ^ 2 ≤ (gramOn ((E k).toEuclideanLin ∘
      fun j => NormedSpace.normalize (res x τ S j)) (S.filter fun j => k ∈ G j)).det := by
  refine ⟨sq_pow_card_le_det_gramOn h.inj ht (fun j hj => (h.step j hj).1), fun k => ?_⟩
  rw [← h.count k]
  refine sq_pow_card_le_det_projected (X := x) _ (filter_subset _ _) h.inj ht ?_ ?_
  · intro j _ l hl
    obtain ⟨hl, lt⟩ := mem_filter.mp hl
    have hl' := (mem_filter.mp hl).1
    have hsub : sp x (prev τ S l) ≤ sp x (prev τ S j) := by
      rw [sp_range, sp_range]
      apply Submodule.span_mono
      apply Set.image_mono
      intro m hm
      exact mem_filter.mpr ⟨(mem_filter.mp hm).1, (mem_filter.mp hm).2.trans lt⟩
    have hx : x l ∈ sp x (prev τ S j) := Submodule.subset_span ⟨⟨l, mem_filter.mpr ⟨hl', lt⟩⟩, rfl⟩
    rw [NormedSpace.normalize, res, Submodule.starProjection_orthogonal_val]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hx (hsub (Submodule.starProjection_apply_mem _ _)))
  · intro j hj
    exact (h.step j (mem_filter.mp hj).1).2.2 k (mem_filter.mp hj).2

end PachSelection
