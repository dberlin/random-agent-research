module

public import Upper
public import Envelope
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
noncomputable section
namespace SliceCore
open Classical Module MvPolynomial

variable {I V F : Type} [Field F] [Fintype I] [Fintype V]

/-- All affordable residuals over the ground field, before choosing a field extension. -/
theorem shared_ground (T : (I → V) → F) (s : I) (q : ℕ) :
    ∃ W : Submodule F (V → F), finrank F W ≤ bound q (Fintype.card I - 1) ∧
      ∀ {J : Type} [Fintype J] (slot : J → I) (f : J → V → F),
        Fintype.card J + finrank F (residual T s slot f) ≤ q → residual T s slot f ≤ W := by
  let W : Submodule F (V → F) := {
    carrier := {y | ∀ p : V → Poly q I V F, (∀ c, p ⬝ᵥ generic q T s c = 0) →
      p ⬝ᵥ constVec (Vars q I V) y = 0}
    zero_mem' := by
      intro p _
      simp [dotProduct, constVec]
    add_mem' := by
      intro x y hx hy p hp
      have e : constVec (Vars q I V) (x+y) = constVec _ x + constVec _ y := by
        ext; simp [constVec]
      rw [e, dotProduct_add, hx p hp, hy p hp, add_zero]
    smul_mem' := by
      intro a x hx p hp
      have e : constVec (Vars q I V) (a • x) = (C a : Poly q I V F) • constVec (Vars q I V) x := by
        ext; simp [constVec]
      rw [e, dotProduct_smul, hx p hp, smul_zero] }
  refine ⟨W, ?_, fun slot f h _ hy p hp => relation hp slot f h hy⟩
  rw [← words_card]
  exact row_bound (generic q T s) W fun p hp _ hy => hy p hp

theorem extension_dimension {E : Type} [Field E] (g : F →+* E) (W : Submodule F (V → F)) :
    finrank E (Block.extendSpace g W) ≤ finrank F W := by
  let b := Module.finBasis F W
  let u := fun i => fun v => g ((b i).val v)
  have sub : Block.extendSpace g W ≤ Submodule.span E (Set.range u) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y, rfl⟩
    refine (Submodule.mem_span_range_iff_exists_fun _).mpr ⟨fun i => g (b.repr y i), ?_⟩
    funext v
    have h := congrArg (fun x : W => g (x.val v)) (b.sum_repr y)
    simpa only [u, Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, map_sum, map_mul] using h
  exact (Submodule.finrank_mono sub).trans ((finrank_range_le_card u).trans (Fintype.card_fin _).le)

namespace Rect
variable {X : I → Type} [∀ i, Fintype (X i)]

def contraction (T : (∀ i, X i) → F) (s : I) (h : ∀ i, X i → F) (v : X s) : F :=
  ∑ x, if x s = v then T x * ∏ i ∈ Finset.univ.erase s, h i (x i) else 0

def contractedSpace (T : (∀ i, X i) → F) (s : I) (H : ∀ i, Submodule F (X i → F)) :=
  Submodule.span F {y | ∃ h : ∀ i, X i → F, (∀ i, i ≠ s → h i ∈ H i) ∧ contraction T s h = y}

private theorem equations {A : Type} [Fintype A] (H : Submodule F (A → F)) :
    ∃ f : Fin (finrank F ((A → F) ⧸ H)) → A → F, ∀ x, x ∈ H ↔ ∀ j, f j ⬝ᵥ x = 0 := by
  let b := Module.finBasis F ((A → F) ⧸ H)
  let L := fun j => (b.coord j).comp H.mkQ
  refine ⟨fun j v => L j (Pi.single v 1), fun x => ?_⟩
  have eq (j) : (fun v => L j (Pi.single v 1)) ⬝ᵥ x = b.repr (H.mkQ x) j := by
    have h := congrArg (L j) ((Pi.basisFun F A).sum_repr x)
    simpa [dotProduct, L, Basis.coord_apply, Pi.basisFun_apply, mul_comm] using h
  simp_rw [eq]
  rw [← Submodule.Quotient.mk_eq_zero H]
  change H.mkQ x = 0 ↔ _
  exact ⟨fun h j => by rw [h, map_zero]; rfl, fun h => b.repr.injective (by
    rw [map_zero]; exact Finsupp.ext h)⟩

variable [∀ i, Nonempty (X i)]

private def pack (x : ∀ i, X i) (i : I) := embed i (x i)

omit [Fintype I] [∀ i, Fintype (X i)] in
private theorem pack_inj : Function.Injective (pack (X := X)) := by
  intro x y h
  funext i
  simpa [pack, embed] using congrFun (congrFun h i) i

private def sparsePad (T : (∀ i, X i) → F) : (I → ∀ i, X i) → F :=
  Function.extend pack T 0

private def sparseLift (s : I) : (X s → F) →ₗ[F] ((∀ i, X i) → F) where
  toFun f w := f (w s) * if embed s (w s) = w then 1 else 0
  map_add' _ _ := by ext; simp only [Pi.add_apply, add_mul]
  map_smul' _ _ := by ext; simp

private theorem pad_contraction (T : (∀ i, X i) → F) (s : I) (h : I → (∀ i, X i) → F) :
    output (sparsePad T) s h = sparseLift s
      (contraction T s (fun i v => h i (embed i v))) := by
  funext w
  simp only [output, sparseLift, LinearMap.coe_mk, AddHom.coe_mk, contraction, Finset.sum_mul]
  symm
  apply Fintype.sum_of_injective pack pack_inj
  · intro z hz
    simp [sparsePad, Function.extend_apply' _ _ _ hz]
  · intro x
    rw [show sparsePad T (pack x) = T x from pack_inj.extend_apply _ _ _]
    have iff : pack x s = w ↔ x s = w s ∧ embed s (w s) = w := by
      constructor
      · rintro rfl; simp [pack, embed]
      · rintro ⟨e, he⟩; exact (congrArg (embed s) e).trans he
    rw [iff]
    by_cases e : x s = w s <;> simp [e, pack]

/-- Lemma 4 on unequal alphabets. The same ground space works for all scalar
extensions, in particular the rational function field of the shared probes. -/
theorem shared_parameters (T : (∀ i, X i) → F) (s : I) (q : ℕ) :
    ∃ W : Submodule F (X s → F), finrank F W ≤ bound q (Fintype.card I - 1) ∧
      ∀ (E : Type) [Field E] (g : F →+* E),
        finrank E (Block.extendSpace g W) ≤ bound q (Fintype.card I - 1) ∧
        ∀ H : ∀ i, Submodule F (X i → F),
          (∑ i : {i // i ≠ s}, finrank F ((X i → F) ⧸ H i)) +
            finrank F (contractedSpace T s H) ≤ q →
          Block.extendSpace g (contractedSpace T s H) ≤ Block.extendSpace g W := by
  obtain ⟨U, small, capture⟩ := shared_ground (sparsePad T) s q
  let L := LinearMap.funLeft F F (embed (V := X) s)
  have size := (Submodule.finrank_map_le L U).trans small
  refine ⟨_, size, fun E _ g => ⟨(extension_dimension g _).trans size, ?_⟩⟩
  intro H budget
  choose f hf using fun i => equations (H i)
  let J := (i : {i // i ≠ s}) × Fin (finrank F ((X i → F) ⧸ H i))
  let slot := fun j : J => j.1.val
  let a := fun j : J => sparseLift (X := X) (slot j) (f j.1 j.2)
  have meet (h : I → (∀ i, X i) → F) : Meets slot a h ↔
      ∀ i, i ≠ s → (fun v => h i (embed i v)) ∈ H i := by
    have eq (j : J) : a j ⬝ᵥ h (slot j) =
        f j.1 j.2 ⬝ᵥ (fun v => h (slot j) (embed (slot j) v)) := by
      symm
      apply Fintype.sum_of_injective (embed (V := X) (slot j))
        (fun _ _ e => by simpa [embed] using congrFun e (slot j))
      · intro w hw
        have ne : embed (slot j) (w (slot j)) ≠ w := fun e => hw ⟨_,e⟩
        simp [a, sparseLift, ne]
      · intro v
        simp [a, sparseLift, embed, slot]
    exact ⟨fun h' i hi => (hf i _).mpr fun j => (eq ⟨⟨i,hi⟩,j⟩).symm.trans (h' _),
      fun h' j => (eq j).trans ((hf _ _).mp (h' _ j.1.property) _)⟩
  have sub : residual (sparsePad T) s slot a ≤ (contractedSpace T s H).map (sparseLift s) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨h, hh, rfl⟩
    exact ⟨_, Submodule.subset_span ⟨_, (meet h).mp hh, rfl⟩, (pad_contraction T s h).symm⟩
  have card : Fintype.card J = ∑ i : {i // i ≠ s}, finrank F ((X i → F) ⧸ H i) := by
    simp [J, Fintype.card_sigma]
  have fit := capture slot a (by
    rw [card]
    exact (Nat.add_le_add_left ((Submodule.finrank_mono sub).trans
      (Submodule.finrank_map_le _ _)) _).trans budget)
  have inside : contractedSpace T s H ≤ U.map L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨h, hh, rfl⟩
    let u := fun i (w : ∀ i, X i) => h i (w i)
    have ok : Meets slot a u := (meet u).mpr (by simpa [u, embed] using hh)
    refine ⟨_, fit (Submodule.subset_span ⟨u,ok,rfl⟩), ?_⟩
    rw [pad_contraction]
    funext v
    simp [L, sparseLift, u, embed]
  apply Submodule.span_le.mpr
  rintro _ ⟨y, rfl⟩
  exact Submodule.subset_span ⟨⟨y.val, inside y.property⟩, rfl⟩

#check shared_parameters
#print axioms shared_parameters
end Rect
#print axioms shared_ground
#print axioms extension_dimension
end SliceCore
