module

public import OrbitRowsTransport

@[expose] public section
noncomputable section
namespace SliceCore.Block.OrbitRows
open Classical Finset Module Joint.TwoList

variable {I K F : Type} [Field F] {X Y : I → Type} {t : ℕ}

/-- The new slots fix just the enlarged axis. -/
def padD (D : K → Finset I) (i : I) (t : ℕ) : K ⊕ Fin t → Finset I :=
  Sum.elim D (fun _ => {i})

/-- Quotient by the actual singleton span, then retain as many coordinates
as in the original alphabet. The singletons need not be independent. -/
private theorem kill {A B : Type} [Fintype A] [Fintype B]
    (size : Fintype.card B = Fintype.card A + t) (v : Fin t → B → F) :
    ∃ L : (B → F) →ₗ[F] (A → F), Function.Surjective L ∧ ∀ k, L (v k) = 0 := by
  let W := Submodule.span F (Set.range v)
  have small : finrank F W ≤ t := by
    simpa only [Set.finrank,W,Fintype.card_fin] using (finrank_range_le_card (R := F) v)
  have enough : Fintype.card A ≤ finrank F ((B → F) ⧸ W) := by
    have h := W.finrank_quotient_add_finrank
    rw [finrank_pi,size] at h
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card A ≤ Fintype.card (Fin (finrank F ((B → F) ⧸ W))) by simpa using enough)
  let b := (finBasis F ((B → F) ⧸ W)).equivFun
  let R := (LinearMap.funLeft F F e).comp b.toLinearMap
  refine ⟨R.comp W.mkQ,e.injective.surjective_comp_right.comp
    (b.surjective.comp W.mkQ_surjective),fun k => ?_⟩
  have h : W.mkQ (v k) = 0 := (Submodule.Quotient.mk_eq_zero W).mpr
    (Submodule.subset_span (Set.mem_range_self k))
  rw [LinearMap.comp_apply,h,map_zero]

private def onPoints (e : ∀ j, X j → Y j) (x : Point X) : Point Y := fun j => e j (x j)

private def fibre (e : ∀ j, X j → Y j) (i : I) (x : Point X) (a : Y i) :=
  Function.update (onPoints e x) i a

omit [Field F] in
private theorem pull_dep {S : Finset I} {f : Point Y → F} (hf : Dep S f)
    (e : ∀ j, X j → Y j) : Dep S (f ∘ onPoints e) :=
  fun _ _ h => hf _ _ fun j hj => congrArg (e j) (h j hj)

omit [Field F] in
private theorem fibre_const {S : Finset I} {f : Point Y → F} (hf : Dep S f)
    (e : ∀ j, X j → Y j) {i : I} (hi : i ∉ S) (x : Point X) (a : Y i) :
    f (fibre e i x a) = f (onPoints e x) :=
  hf _ _ fun j hj => Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj)) _ _

section Project
variable (e : ∀ j, X j → Y j) (i : I) (L : (Y i → F) →ₗ[F] (X i → F))

private def project (f : Point Y → F) (x : Point X) := L (f ∘ fibre e i x) (x i)

private theorem project_surj (r : ∀ j, Y j → X j) (left : ∀ j, Function.LeftInverse (r j) (e j))
    (surj : Function.Surjective L) : Function.Surjective (project e i L) := by
  intro f
  obtain ⟨R,hR⟩ := surj.hasRightInverse
  refine ⟨fun y => R (fun a => f (fibre r i y a)) (y i),?_⟩
  funext x
  have back (a : Y i) (b : X i) : fibre r i (fibre e i x a) b = Function.update x i b := by
    funext j
    by_cases h : j = i
    · subst j; simp [fibre]
    · simp only [fibre,Function.update_of_ne h,onPoints]; exact left j _
  have eq : (fun y => R (fun a => f (fibre r i y a)) (y i)) ∘ fibre e i x =
      R (fun a => f (Function.update x i a)) := by
    funext a
    simp only [Function.comp_apply,back]
    rw [show fibre e i x a i = a from Function.update_self _ _ _]
  rw [project,eq,hR,Function.update_eq_self]

/-- A quotient acts on the fixed factor or on the multiplier, never both. -/
private def part (S : Finset I) (f : Point Y → F) :=
  if i ∈ S then project e i L f else f ∘ onPoints e

private theorem part_dep {S : Finset I} {f : Point Y → F} (hf : Dep S f) :
    Dep S (part e i L S f) := by
  unfold part
  split
  · rename_i hi
    intro x y h
    have same : f ∘ fibre e i x = f ∘ fibre e i y := by
      funext a
      apply hf
      intro j hj
      by_cases he : j = i
      · subst j; simp [fibre]
      · simp [fibre,he,onPoints,h j hj]
    rw [project,project,same,h i hi]
  · exact pull_dep hf e

variable [Fintype I] [Fintype K]

private theorem project_eval {D : K → Finset I} {g u : K → Point Y → F}
    (hg : Supported D g) (hu : Supported (fun k => univ \ D k) u) :
    project e i L (eval g u) = eval (fun k => part e i L (D k) (g k))
      (fun k => part e i L (univ \ D k) (u k)) := by
  funext x
  have eq : eval g u ∘ fibre e i x =
      ∑ k, fun a => g k (fibre e i x a) * u k (fibre e i x a) := by
    funext a; simp [eval]
  rw [project,eq,map_sum,Finset.sum_apply,eval]
  apply sum_congr rfl
  intro k _
  by_cases hi : i ∈ D k
  · have same : (fun a => g k (fibre e i x a) * u k (fibre e i x a)) =
        u k (onPoints e x) • (g k ∘ fibre e i x) := by
      funext a
      rw [fibre_const (hu k) e (by simp [hi]),Pi.smul_apply,smul_eq_mul,mul_comm]; rfl
    rw [same,map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
    simp [part,hi,project]
  · have same : (fun a => g k (fibre e i x a) * u k (fibre e i x a)) =
        g k (onPoints e x) • (u k ∘ fibre e i x) := by
      funext a
      rw [fibre_const (hg k) e hi,Pi.smul_apply,smul_eq_mul]; rfl
    rw [same,map_smul,Pi.smul_apply,smul_eq_mul]
    simp [part,hi,project]
end Project

variable [Fintype I] [Fintype K] {D : K → Finset I}

private theorem pad_proper (i : I) (e : ∀ j, X j → Y j) (r : ∀ j, Y j → X j)
    (left : ∀ j, Function.LeftInverse (r j) (e j)) [Fintype (X i)] [Fintype (Y i)]
    (size : Fintype.card (Y i) = Fintype.card (X i) + t) (y₀ : Point Y)
    (proper : ∀ u : K → Point X → F, Supported D u → generated D u ≠ ⊤)
    (g : K ⊕ Fin t → Point Y → F) (hg : Supported (padD D i t) g) :
    generated (padD D i t) g ≠ ⊤ := by
  intro top
  let v (k : Fin t) (a : Y i) := g (.inr k) (Function.update y₀ i a)
  obtain ⟨L,surj,zero⟩ := kill size v
  have gone (k : Fin t) (x : Point X) : part e i L {i} (g (.inr k)) x = 0 := by
    have eq : g (.inr k) ∘ fibre e i x = v k := by
      funext a
      apply hg (.inr k)
      intro j hj
      obtain rfl := mem_singleton.mp (show j ∈ ({i} : Finset I) from hj)
      simp [fibre]
    simp [part,project,eq,zero]
  apply proper (fun k => part e i L (D k) (g (.inl k))) (fun k => part_dep e i L (hg (.inl k)))
  apply top_unique
  intro f _
  obtain ⟨w,rfl⟩ := project_surj e i L r left surj f
  obtain ⟨u,hu,rfl⟩ : w ∈ generated (padD D i t) g := by rw [top]; trivial
  refine ⟨fun k => part e i L (univ \ D k) (u (.inl k)),
    fun k => part_dep e i L (hu (.inl k)),?_⟩
  rw [project_eval e i L hg hu]
  funext x
  simp [eval,Fintype.sum_sum_type,padD,gone]

/-- For coordinate singletons, the generated space is exactly the preimage
under restriction. The correction on each extra slice is a free multiplier. -/
private theorem pad_kernel (i : I) (e : ∀ j, X j → Y j) (r : ∀ j, Y j → X j)
    (left : ∀ j, Function.LeftInverse (r j) (e j)) (s : Fin t ↪ Y i)
    (disjoint : ∀ a k, e i a ≠ s k)
    (cover : ∀ y : Point Y, onPoints e (onPoints r y) = y ∨ ∃ k, y i = s k)
    {g : K → Point X → F} {φ : Dual F (Point X → F)} (hg : Supported D g)
    (eq : generated D g = LinearMap.ker φ) :
    ∃ (G : K ⊕ Fin t → Point Y → F) (ψ : Dual F (Point Y → F)),
      Supported (padD D i t) G ∧ generated (padD D i t) G = LinearMap.ker ψ := by
  let G : K ⊕ Fin t → Point Y → F := Sum.elim (fun k => g k ∘ onPoints r)
    (fun k y => if y i = s k then 1 else 0)
  refine ⟨G,φ.comp (LinearMap.funLeft F F (onPoints e)),?_,?_⟩
  · rintro (k | k)
    · exact pull_dep (hg k) r
    · intro x y h
      simp [G,h i (show i ∈ ({i} : Finset I) by simp)]
  ext f
  change f ∈ generated (padD D i t) G ↔ f ∘ onPoints e ∈ LinearMap.ker φ
  rw [← eq]
  constructor
  · rintro ⟨u,hu,rfl⟩
    refine ⟨fun k => u (.inl k) ∘ onPoints e,fun k => pull_dep (hu (.inl k)) e,?_⟩
    funext x
    have back : onPoints r (onPoints e x) = x := funext fun j => left j _
    simp [eval,Fintype.sum_sum_type,G,back,show onPoints e x i = e i (x i) from rfl,disjoint]
  · rintro ⟨u,hu,rep⟩
    let d (y : Point Y) := f y - eval g u (onPoints r y)
    let U : K ⊕ Fin t → Point Y → F := Sum.elim (fun k => u k ∘ onPoints r)
      (fun k y => d (Function.update y i (s k)))
    refine ⟨U,?_,?_⟩
    · rintro (k | k)
      · exact pull_dep (hu k) r
      · intro x y h
        apply congrArg d
        funext j
        by_cases he : j = i
        · subst j; simp
        · simp [he,h j (by simp [padD,he])]
    · funext y
      rw [eval,Fintype.sum_sum_type]
      change f y = eval g u (onPoints r y) +
        ∑ k, (if y i = s k then 1 else 0) * d (Function.update y i (s k))
      by_cases extra : ∃ k, y i = s k
      · obtain ⟨k,hk⟩ := extra
        rw [sum_eq_single k]
        · rw [ite_eq_left hk,one_mul,← hk,Function.update_eq_self]
          simp [d]
        · intro l _ h
          rw [ite_eq_right (fun same => h (s.injective (same.symm.trans hk))),zero_mul]
        · simp
      · have hold := (cover y).resolve_right extra
        have old : f y = eval g u (onPoints r y) := by
          simpa only [Function.comp_apply,hold] using congrFun rep (onPoints r y)
        simp [show ∀ k, y i ≠ s k from fun k h => extra ⟨k,h⟩,old]

/-- Enlarge one input by `t`, paying exactly `t` singleton slots, without
changing either the distinguished codimension or universal non-spanning. -/
theorem pad [∀ j, Fintype (X j)] [∀ j, Nonempty (X j)] (i : I) (t : ℕ)
    {g : K → Point X → F} {φ : Dual F (Point X → F)} (hg : Supported D g)
    (eq : generated D g = LinearMap.ker φ)
    (proper : ∀ u : K → Point X → F, Supported D u → generated D u ≠ ⊤) :
    ∃ (Y : I → Type) (_ : ∀ j, Fintype (Y j)) (_ : ∀ j, Nonempty (Y j)),
      (∀ j, Fintype.card (Y j) = Fintype.card (X j) + if j = i then t else 0) ∧
      ∃ (G : K ⊕ Fin t → Point Y → F) (ψ : Dual F (Point Y → F)),
        Supported (padD D i t) G ∧ generated (padD D i t) G = LinearMap.ker ψ ∧
        ∀ u : K ⊕ Fin t → Point Y → F, Supported (padD D i t) u → generated (padD D i t) u ≠ ⊤ := by
  let Y (j : I) := X j ⊕ Fin (if j = i then t else 0)
  let x₀ : Point X := fun j => Classical.choice (inferInstance : Nonempty (X j))
  let e : ∀ j, X j → Y j := fun _ => Sum.inl
  let r : ∀ j, Y j → X j := fun j => Sum.elim id (fun _ => x₀ j)
  have left (j) : Function.LeftInverse (r j) (e j) := fun _ => rfl
  let a : Fin t ≃ Fin (if i = i then t else 0) := finCongr (by simp)
  let s : Fin t ↪ Y i := ⟨fun k => Sum.inr (a k),fun _ _ h => a.injective (Sum.inr.inj h)⟩
  have cover (y : Point Y) : onPoints e (onPoints r y) = y ∨ ∃ k, y i = s k := by
    by_cases extra : ∃ k, y i = s k
    · exact Or.inr extra
    left
    funext j
    change e j (r j (y j)) = y j
    cases h : y j with
    | inl => rfl
    | inr b =>
      by_cases same : j = i
      · subst j
        exact (extra ⟨a.symm b,h.trans (congrArg Sum.inr (a.apply_symm_apply b).symm)⟩).elim
      · have := b.isLt; simp [same] at this
  have size (j) : Fintype.card (Y j) = Fintype.card (X j) + if j = i then t else 0 := by
    simp [Y]
  obtain ⟨G,ψ,supp,ker⟩ := pad_kernel i e r left s (fun _ _ => Sum.inl_ne_inr) cover hg eq
  exact ⟨Y,inferInstance,inferInstance,size,G,ψ,supp,ker,
    pad_proper i e r left (by simpa using size i) (onPoints e x₀) proper⟩

#check pad
#print axioms pad
end SliceCore.Block.OrbitRows
