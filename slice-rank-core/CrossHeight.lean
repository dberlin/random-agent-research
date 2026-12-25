module
public import CornerProductsOpen
public import CrossDensity

@[expose] public section
noncomputable section
namespace SliceCore.Corner.Cross
open Classical Module Submodule MvPolynomial

variable {K X Y : Type} [Field K] [Fintype X] [Fintype Y]
    {z d h₁ h₂ g k : ℕ}

/-- Both orientations of a split cut use a product through `Fin k`. -/
private theorem split_flat {T W A L H : Type} [AddCommGroup W] [Module K W]
    [Fintype L] [Fintype H] (τ : W →ₗ[K] MvPolynomial A K)
    (C : T → Fin z → W) (U : Fin z → L → K) (V : T → H → K)
    (l : (A → K) → L → Fin k → K) (r : (A → K) → Fin k → H → K)
    (ev : ∀ t j u, eval u (τ (C t j)) =
      ∑ y, (∑ x, U j x * ∑ i, l u x i * r u i y) * V t y) : Flattened τ C z k := by
  let e := (Fintype.equivFin L).symm
  let f := (Fintype.equivFin H).symm
  refine ⟨1, Fintype.card L, Fintype.card H, fun _ => 0, fun j x => U j (e x),
    fun t _ y => V t (f y), fun u =>
      (Matrix.of fun x i => l u (e x) i) * (Matrix.of fun i y => r u i (f y)),
    by simp, fun u => (Matrix.rank_mul_le_left _ _).trans
      ((Matrix.rank_le_card_width _).trans_eq (Fintype.card_fin _)), ?_⟩
  intro t j u
  rw [ev]
  symm
  refine Fintype.sum_equiv f _ _ fun y => ?_
  congr 1
  exact Fintype.sum_equiv e _ _ fun x => by simp only [Matrix.mul_apply, Matrix.of_apply]

/-- A global generator has just one scalar coefficient. Its evaluated vector
is the single column of the flattening. -/
private theorem global_flat {T W A : Type} [AddCommGroup W] [Module K W]
    (τ : W →ₗ[K] MvPolynomial A K) (M : Fin z → W) (c : T → K) :
    Flattened τ (fun t j => c t • M j) z 1 := by
  refine ⟨1,z,1,fun _ => 0,fun j i => if i = j then 1 else 0,fun t _ _ => c t,
    fun u => Matrix.of fun i _ => eval u (τ (M i)),by simp,
    fun _ => (Matrix.rank_le_card_width _).trans_eq (Fintype.card_fin _),?_⟩
  intro t j u
  simp [Algebra.smul_def, mul_comm]

private theorem extend_detect (P : Fin d → X → Y → K) (a : Fin k → X) (b : Fin k → Y)
    (f : X → Y → K)
    (detect : ∀ M ∈ span K (Set.range P), (∀ i y, M (a i) y = 0) →
      (∀ x j, M x (b j) = 0) → M = 0)
    (support : ∀ x y, f x y ≠ 0 → x ∈ Set.range a ∨ y ∈ Set.range b)
    (kill : ∀ i, (∑ x, ∑ y, f x y * P i x y) = 0)
    {J : Type} (S : J → X → Y → K) (hs : span K (Set.range S) = span K (Set.range P))
    (w : X → Y → K) (hw : (∑ x, ∑ y, f x y * w x y) ≠ 0) :
    w ∉ span K (Set.range S) ∧ ∀ M ∈ span K (insert w (Set.range S)),
      (∀ i y, M (a i) y = 0) → (∀ i x, M x (b i) = 0) → M = 0 := by
  let F : (X → Y → K) →ₗ[K] K :=
    { toFun := fun M => ∑ x, ∑ y, f x y * M x y
      map_add' := by intros; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.mul_sum, mul_left_comm] }
  have ker : span K (Set.range S) ≤ LinearMap.ker F := by
    rw [hs]
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact kill i
  refine ⟨fun h => hw (ker h), ?_⟩
  intro M hM ha hb
  have hzero : F M = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    apply Finset.sum_eq_zero
    intro y _
    by_cases h : f x y = 0
    · exact mul_eq_zero_of_left h _
    rcases support x y h with ⟨i,rfl⟩ | ⟨j,rfl⟩
    · exact mul_eq_zero_of_right _ (ha i y)
    · exact mul_eq_zero_of_right _ (hb j x)
  apply detect M _ ha (fun x j => hb j x)
  obtain ⟨c,N,hN,e⟩ := mem_span_insert.mp hM
  have hn : F N = 0 := ker hN
  rw [e, map_add, map_smul, hn, add_zero, smul_eq_mul] at hzero
  rw [e, (mul_eq_zero.mp hzero).resolve_right hw, zero_smul, zero_add, ← hs]
  exact hN

private theorem eval_entries (u : Param X Y k → K) (M : X → Y → K) :
    eval u (test K X Y k M) =
      ∑ x, ∑ y, (∑ i : Fin k, u (.inl (i,x)) * u (.inr (i,y))) * M x y := by
  rw [eval_test, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]

private theorem row_flat {T : Type} (Q : X → Fin z → K) (s : T → Y → K) :
    Flattened (test K X Y k) (fun t j x y => Q x j * s t y) z k := by
  refine split_flat _ _ (fun j x => Q x j) s (fun u x i => u (.inl (i,x)))
    (fun u i y => u (.inr (i,y))) ?_
  intro t j u
  rw [eval_entries, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by rw [← mul_assoc, mul_comm _ (Q x j)]

private theorem col_flat {T : Type} (R : Y → Fin z → K) (t : T → X → K) :
    Flattened (test K X Y k) (fun v j x y => R y j * t v x) z k := by
  refine split_flat _ _ (fun j y => R y j) t (fun u y i => u (.inr (i,y)))
    (fun u i x => u (.inl (i,x))) ?_
  intro v j u
  rw [eval_entries]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [mul_comm (u (.inr _)) (u (.inl _))]
  rw [← mul_assoc, mul_comm _ (R y j)]

/-- One high axis: a detecting cross and a supported separating functional
charge each split generator `k` and each global generator one. -/
theorem height [Infinite K] (P : Fin d → X → Y → K) (Q : Fin h₁ → X → Fin z → K)
    (R : Fin h₂ → Y → Fin z → K) (G : Fin g → X → Y → Fin z → K)
    (a : Fin k → X) (b : Fin k → Y) (f : X → Y → K)
    (detect : ∀ M ∈ span K (Set.range P), (∀ i y, M (a i) y = 0) →
      (∀ x j, M x (b j) = 0) → M = 0)
    (support : ∀ x y, f x y ≠ 0 → x ∈ Set.range a ∨ y ∈ Set.range b)
    (kill : ∀ i, (∑ x, ∑ y, f x y * P i x y) = 0)
    (hop : ∃ q : MvPolynomial (Σ _ : Unit, Fin z) K, q ≠ 0 ∧
      ∀ v, eval v q ≠ 0 → ∃ w : X → Y → K, (∑ x, ∑ y, f x y * w x y) ≠ 0 ∧
      ∃ (u : Fin d → Fin z → K) (s : Fin h₁ → Y → K) (t : Fin h₂ → X → K) (c : Fin g → K),
      ∀ x y r, v ⟨(),r⟩ * w x y = (∑ l, P l x y * u l r) + (∑ l, Q l x r * s l y) +
        (∑ l, R l y r * t l x) + ∑ l, G l x y r * c l) :
    z ≤ (h₁+h₂)*k+g := by
  by_cases hz : z = 0
  · exact hz ▸ Nat.zero_le _
  obtain ⟨q,hq,ho⟩ := hop
  let T := {v : (Σ _ : Unit, Fin z) → K // eval v q ≠ 0}
  have rep (v : T) : ∃ (w : X → Y → K) (u : Fin d → Fin z → K)
      (s : Fin h₁ → Y → K) (t : Fin h₂ → X → K) (c : Fin g → K),
      (∑ x, ∑ y, f x y * w x y) ≠ 0 ∧
      ∀ x y r, v.val ⟨(),r⟩ * w x y = (∑ l, P l x y * u l r) + (∑ l, Q l x r * s l y) +
        (∑ l, R l y r * t l x) + ∑ l, G l x y r * c l := by
    obtain ⟨w,hw,u,s,t,c,he⟩ := ho v.val v.property
    exact ⟨w,u,s,t,c,hw,he⟩
  choose w u s t c hw he using rep
  let V := span K (Set.range P)
  let B := Module.finBasis K V
  let S := V.subtype ∘ B
  have hs : span K (Set.range S) = V := by
    rw [show S = V.subtype ∘ B from rfl, Set.range_comp, ← Submodule.map_span, B.span_eq,
      Submodule.map_top, V.range_subtype]
  have hd (v : T) : DenseExtra (test K X Y k) S (w v) := by
    obtain ⟨hn,hm⟩ := extend_detect P a b f detect support kill S hs (w v) (hw v)
    exact dense_extra (B.linearIndependent.map' V.subtype V.ker_subtype) hn a b hm
  let C : Fin (h₁+h₂) ⊕ Fin g → T → Fin z → X → Y → K :=
    Sum.elim (Fin.addCases (motive := fun _ => T → Fin z → X → Y → K)
      (fun l v j x y => Q l x j * s v l y) (fun l v j x y => R l y j * t v l x))
      (fun l v j => c v l • (fun x y => G l x y j))
  refine height_open (z := fun _ : Unit => z) (Nat.pos_of_ne_zero hz)
    (Equiv.funUnique Unit (Fin z)).symm q hq (test K X Y k) S w hd C ?_ z k ?_
  · intro v j
    suffices e : (∏ i : Unit, v.val ⟨i,j⟩) • w v - ∑ l, C l v j =
        ∑ l, u v l j • P l by
      rw [show (Equiv.funUnique Unit (Fin z)).symm j = fun _ => j from rfl, e, hs]
      exact V.sum_mem fun i _ => V.smul_mem _ (subset_span (Set.mem_range_self i))
    funext x y
    rw [Fintype.prod_unique, Fintype.sum_sum_type, Fin.sum_univ_add]
    simp only [C, Sum.elim_inl, Sum.elim_inr, Fin.addCases_left, Fin.addCases_right,
      Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul]
    change v.val ⟨(),j⟩ * w v x y - _ = _
    rw [he v x y j]
    simp only [mul_comm (u v _ j), mul_comm (c v _)]
    abel
  · rintro (l|l)
    · refine Fin.addCases ?_ ?_ l
      · intro i
        simp only [C, Sum.elim_inl, Fin.addCases_left]
        exact row_flat (Q i) (fun v => s v i)
      · intro i
        simp only [C, Sum.elim_inl, Fin.addCases_right]
        exact col_flat (R i) (fun v => t v i)
    · exact global_flat _ (fun j x y => G l x y j) (fun v => c v l)

#check height
#print axioms height
end SliceCore.Corner.Cross
