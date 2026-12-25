module
public import LinkedNextEmbed
@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList.Linked.Next
open Classical Finset
attribute [local instance] axisEq
variable {k : ℕ} {F : Type} [Field F]

/-- Flatten a form by testing products on `YC | XD`. -/
def flatten (φ : ((∀ i, Aux k i) → F) →ₗ[F] F) :
    (Aux k b × Aux k c → F) →ₗ[F] ((Aux k a × Aux k d → F) → F) where
  toFun w v := φ fun x => w (x b,x c) * v (x a,x d)
  map_add' w y := by
    funext v
    simp only [Pi.add_apply,add_mul]
    exact map_add φ (fun x => w (x b,x c) * v (x a,x d)) (fun x => y (x b,x c) * v (x a,x d))
  map_smul' u w := by
    funext v
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,RingHom.id_apply]
    exact map_smul φ u (fun x => w (x b,x c) * v (x a,x d))

/-- The auxiliary certificate gives rank *equal* to the entire `YC` dimension,
not just a collection of nonzero contractions. -/
theorem rank_of_pairing (hk : 2 ≤ k) (φ : ((∀ i, Aux k i) → F) →ₗ[F] F)
    (w v : Fin (t k*t k) → (∀ i, Aux k i) → F)
    (dw : ∀ j, Dep {c,b} (w j)) (dv : ∀ j, Dep (four \ {c,b}) (v j))
    (pair : ∀ i j, φ (fun x => w i x * v j x) = if i = j then 1 else 0) :
    Module.finrank F (LinearMap.range (flatten φ)) = (t k)^2 := by
  let : NeZero k := ⟨by omega⟩
  let : NeZero (2*k) := ⟨by omega⟩
  let : NeZero (t k*k) := ⟨by unfold t; positivity⟩
  let W (i) (p : Aux k b × Aux k c) := w i (tuple 0 p.1 p.2 0 () ())
  let V (j) (p : Aux k a × Aux k d) := v j (tuple p.1 0 0 p.2 () ())
  have read (i j) : flatten φ (W i) (V j) = if i = j then 1 else 0 := by
    rw [← pair]
    change φ (fun x => W i (x b,x c) * V j (x a,x d)) = _
    apply congrArg φ
    funext x
    apply congrArg₂ (· * ·)
    · apply dw
      intro l hl
      simp only [mem_insert,mem_singleton] at hl
      rcases hl with rfl|rfl <;> rfl
    · apply dv
      intro l hl
      simp only [four,mem_sdiff,mem_insert,mem_singleton] at hl
      rcases hl with ⟨h,no⟩
      rcases h with rfl|rfl|rfl|rfl
      · rfl
      · exact (no (.inl rfl)).elim
      · exact (no (.inr rfl)).elim
      · rfl
  let eval : ((Aux k a × Aux k d → F) → F) →ₗ[F] (Fin (t k*t k) → F) :=
    { toFun f j := f (V j)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have onto : Function.Surjective (eval.comp (flatten φ)) := by
    intro f
    refine ⟨∑ j, f j • W j,?_⟩
    rw [LinearMap.comp_apply,map_sum]
    funext i
    change (∑ j, flatten φ (f j • W j)) (V i) = f i
    simp [read,mul_ite]
  have size : Module.finrank F (Aux k b × Aux k c → F) = t k*t k := by
    rw [Module.finrank_pi,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    unfold t; ring
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := eval.comp (flatten φ)) (by rw [size,Module.finrank_pi,Fintype.card_fin])).mpr onto
  rw [LinearMap.finrank_range_of_inj (show Function.Injective (flatten φ) from
    fun _ _ eq => inj (congrArg eval eq)),size,sq]

/-- The pencil on the initial quotients gives a hyperplane whose annihilator
has the claimed flattening rank, with `4t-1` generators. -/
theorem pencil_rank (F : Type) [Field F] (hk : 2 ≤ k) :
    ∃ (cuts : Fin (4*t k-1) → Cut I) (g : Fin (4*t k-1) → (∀ i, Aux k i) → F)
      (φ : ((∀ i, Aux k i) → F) →ₗ[F] F),
      (∀ j, (cuts j).fixed ⊆ four) ∧ Fixed cuts g ∧
      (∀ u, Free cuts u → φ (eval g u) = 0) ∧
      (∀ f, Dep four f → φ f = 0 → PrimaryBuild.Gen cuts g f) ∧
      Module.finrank F (LinearMap.range (flatten φ)) = (t k)^2 := by
  let : NeZero k := ⟨by omega⟩
  let : NeZero (2*k) := ⟨by omega⟩
  let : NeZero (t k*k) := ⟨by unfold t; positivity⟩
  obtain ⟨cuts,early,aux⟩ := pencil (Z := Aux k) (a := a) (b := b) (c := c) (d := d)
    (by intro e; cases e) (by intro e; cases e) (by intro e; cases e)
    (by intro e; cases e) (by intro e; cases e) (by intro e; cases e) hk
    (Fintype.card_fin _) (Fintype.card_fin _) (Fintype.card_fin _) (Fintype.card_fin _)
  obtain ⟨g,φ,w,v,dg,kill,ker,dw,dv,pair⟩ := aux F
  exact ⟨cuts,g,φ,early,dg,kill,ker,rank_of_pairing hk φ w v dw dv pair⟩

#check pencil_rank
#print axioms pencil_rank
end SliceCore.Block.Joint.TwoList.Linked.Next
