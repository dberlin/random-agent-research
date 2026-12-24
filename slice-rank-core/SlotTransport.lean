module

public import TensorSlot

@[expose] public section
noncomputable section
namespace SliceCore.Block.TensorBasis
variable {m n p t : ℕ} {F : Type} [Field F]

private def products {I A B : Type} (e : I ≃ A × B) (v : A → F) :=
  Set.range fun u : B → F => fun i => v (e i).1 * u (e i).2

private theorem products_curried {I A B C : Type} (e : I ≃ A × B × C) (v : A → F) :
    products e v = Set.range fun u : B → C → F => fun i => v (e i).1 * u (e i).2.1 (e i).2.2 := by
  ext T
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨fun b c => u (b,c), rfl⟩
  · rintro ⟨u, rfl⟩
    exact ⟨fun b => u b.1 b.2, rfl⟩

/-- A product change is onto on the free factor: test its kernel with the
constant one on the fixed factor. If that axis is empty every table agrees. -/
private theorem image_products (x : Params m n p → F) (inj : Function.Injective (change x))
    {A B : Type} [Fintype A] [Fintype B] (e : Grid m n p ≃ A × B)
    (L : Matrix A A F) (R : Matrix B B F)
    (fac : ∀ i j, matrix x i j = L (e i).1 (e j).1 * R (e i).2 (e j).2) (v : A → F) :
    change x '' products e v = products e (L.mulVec v) := by
  have act (w : A → F) (u : B → F) :
      change x (fun i => w (e i).1 * u (e i).2) =
        fun i => L.mulVec w (e i).1 * R.mulVec u (e i).2 := by
    funext i
    change (∑ j, matrix x i j * (w (e j).1 * u (e j).2)) = _
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    simp only [fac, Equiv.apply_symm_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
    simp only [Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm]
  ext T
  constructor
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨R.mulVec u, (act v u).symm⟩
  · rintro ⟨u, rfl⟩
    cases isEmpty_or_nonempty A with
    | inl h => exact ⟨_, ⟨u, rfl⟩, funext fun i => isEmptyElim (e i).1⟩
    | inr h =>
      obtain ⟨a⟩ := h
      have sur : Function.Surjective R.mulVecLin := by
        apply LinearMap.injective_iff_surjective.mp
        intro f g he
        change R.mulVec f = R.mulVec g at he
        have H := act (fun _ => 1) f
        rw [he, ← act] at H
        funext b
        simpa using congrFun (inj H) (e.symm (a,b))
      obtain ⟨w, hw⟩ := sur u
      change R.mulVec w = u at hw
      exact ⟨_, ⟨w, rfl⟩, by rw [act, hw]⟩

private theorem image_slot (x : Params m n p → F) (inj : Function.Injective (change x))
    (s : Slot m n p F) : ∃ r : Slot m n p F, change x '' s.terms = r.terms := by
  let X : Matrix (Fin m) (Fin m) F := Matrix.of fun i j => x (.inl (i,j))
  let Y : Matrix (Fin n) (Fin n) F := Matrix.of fun i j => x (.inr (.inl (i,j)))
  let Z : Matrix (Fin p) (Fin p) F := Matrix.of fun i j => x (.inr (.inr (i,j)))
  let XY : Matrix (Fin m × Fin n) (Fin m × Fin n) F := Matrix.of fun i j => X i.1 j.1 * Y i.2 j.2
  let XZ : Matrix (Fin m × Fin p) (Fin m × Fin p) F := Matrix.of fun i j => X i.1 j.1 * Z i.2 j.2
  let YZ : Matrix (Fin n × Fin p) (Fin n × Fin p) F := Matrix.of fun i j => Y i.1 j.1 * Z i.2 j.2
  let ex : Grid m n p ≃ Fin m × Fin n × Fin p := Equiv.refl _
  let ey : Grid m n p ≃ Fin n × Fin m × Fin p :=
    ⟨fun i => (i.2.1,i.1,i.2.2), fun i => (i.2.1,i.1,i.2.2), fun _ => rfl, fun _ => rfl⟩
  let ez : Grid m n p ≃ Fin p × Fin m × Fin n :=
    ⟨fun i => (i.2.2,i.1,i.2.1), fun i => (i.2.1,i.2.2,i.1), fun _ => rfl, fun _ => rfl⟩
  have hx : ∀ i j, matrix x i j = X (ex i).1 (ex j).1 * YZ (ex i).2 (ex j).2 :=
    fun _ _ => mul_assoc _ _ _
  have hy : ∀ i j, matrix x i j = Y (ey i).1 (ey j).1 * XZ (ey i).2 (ey j).2 := by
    intro i j
    change X i.1 j.1 * Y i.2.1 j.2.1 * Z i.2.2 j.2.2 = Y i.2.1 j.2.1 * (X i.1 j.1 * Z i.2.2 j.2.2)
    ac_rfl
  have hz : ∀ i j, matrix x i j = Z (ez i).1 (ez j).1 * XY (ez i).2 (ez j).2 :=
    fun _ _ => mul_comm _ _
  cases s with
  | x v =>
    refine ⟨.x (X.mulVec v), ?_⟩
    simpa only [products_curried] using! image_products x inj ex X YZ hx v
  | y v =>
    refine ⟨.y (Y.mulVec v), ?_⟩
    simpa only [products_curried] using! image_products x inj ey Y XZ hy v
  | z v =>
    refine ⟨.z (Z.mulVec v), ?_⟩
    simpa only [products_curried] using! image_products x inj ez Z XY hz v
  | xy v =>
    refine ⟨.xy (Function.curry (XY.mulVec (Function.uncurry v))), ?_⟩
    exact image_products x inj (ez.trans (Equiv.prodComm _ _)) XY Z
      (fun i j => (hz i j).trans (mul_comm _ _)) (Function.uncurry v)
  | xz v =>
    refine ⟨.xz (Function.curry (XZ.mulVec (Function.uncurry v))), ?_⟩
    exact image_products x inj (ey.trans (Equiv.prodComm _ _)) XZ Y
      (fun i j => (hy i j).trans (mul_comm _ _)) (Function.uncurry v)
  | yz v =>
    refine ⟨.yz (Function.curry (YZ.mulVec (Function.uncurry v))), ?_⟩
    exact image_products x inj (ex.trans (Equiv.prodComm _ _)) YZ X
      (fun i j => (hx i j).trans (mul_comm _ _)) (Function.uncurry v)
  | full v =>
    refine ⟨.full (change x v), ?_⟩
    simp only [Slot.terms, ← Set.range_comp, Function.comp_def, map_smul]

theorem transport_slots (x : Params m n p → F) (inj : Function.Injective (change x))
    (s : Fin t → Slot m n p F) :
    ∃ r : Fin t → Slot m n p F, (generated s).map (change x) = generated r := by
  choose r hr using fun i => image_slot x inj (s i)
  refine ⟨r, ?_⟩
  simp only [generated, Submodule.map_iSup, Slot.space, Submodule.map_span, hr]

#check transport_slots
#print axioms transport_slots
end SliceCore.Block.TensorBasis
