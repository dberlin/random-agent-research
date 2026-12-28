module

public import PowerCoreWeighted

/-! Pack a family as one tensor, not as a family of tensors with an
extra free index. The list is a genuine axis with its own basis. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power.ListPack
open Classical Module Finset

universe u
variable {I F : Type*} [Field F] {P : Type u} {X : I → Type u}

/-- The list alphabet and the active alphabets. -/
abbrev Axes (P : Type u) (X : I → Type u) : Option I → Type u
  | none => P
  | some i => X i

instance [Fintype P] [∀ i, Fintype (X i)] (j : Option I) : Fintype (Axes P X j) :=
  match j with
  | none => ‹Fintype P›
  | some i => inferInstanceAs (Fintype (X i))

def pack (T : P → (∀ i, X i) → F) (x : ∀ j, Axes P X j) : F :=
  T (x none) (fun i => x (some i))

def basis (d : Basis P F (P → F)) (b : ∀ i, Basis (X i) F (X i → F)) :
    ∀ j, Basis (Axes P X j) F (Axes P X j → F)
  | none => d
  | some i => b i

def weights (v : P → ℝ) (w : ∀ i, X i → ℝ) : ∀ j, Axes P X j → ℝ
  | none => v
  | some i => w i

variable [Fintype I] [Fintype P] [∀ i, Fintype (X i)]
  {T : P → (∀ i, X i) → F} {w : ∀ i, X i → ℝ} {r δ : ℝ}
  {B : ∀ j, Basis (Axes P X j) F (Axes P X j → F)}
  {u : ∀ j, Axes P X j → ℝ}

private theorem coeff_sum {J : Type*} [Fintype J] {Y : J → Type*} [∀ j, Fintype (Y j)]
    [inst : Fintype (∀ j, Y j)]
    (b : ∀ j, Basis (Y j) F (Y j → F)) (U : (∀ j, Y j) → F) (e : ∀ j, Y j) :
    coeff b U e = ∑ x, U x * ∏ j, (b j).repr (Pi.basisFun F (Y j) (x j)) (e j) := by
  rw [Subsingleton.elim inst Pi.instFintype, coeff, productBasis, Basis.map_repr,
    LinearEquiv.trans_apply, Pi.basisFun_repr]
  rfl

private theorem repr_sum (d : Basis P F (P → F)) (v : P → F) (q : P) :
    d.repr v q = ∑ p, v p * d.repr (Pi.basisFun F P p) q := by
  have h := congrArg (fun f => d.equivFun f q) ((Pi.basisFun F P).sum_repr v)
  simpa only [Pi.basisFun_repr, map_sum, Finset.sum_apply, map_smul, Pi.smul_apply,
    smul_eq_mul, Basis.equivFun_apply] using h.symm

/-- The list transform acts on the vector of actual member coefficients. -/
theorem coeff_pack (T : P → (∀ i, X i) → F)
    (B : ∀ j, Basis (Axes P X j) F (Axes P X j → F)) (e : ∀ j, Axes P X j) :
    coeff B (pack T) e = (B none).repr
      (fun p => coeff (fun i => B (some i)) (T p) (fun i => e (some i))) (e none) := by
  rw [coeff_sum, ← (Equiv.piOptionEquivProd (β := Axes P X)).symm.sum_comp,
    Fintype.sum_prod_type, repr_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [coeff_sum, Finset.sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.prod_option, ← mul_assoc, mul_right_comm]
  rfl

theorem coeff_coordinate (T : P → (∀ i, X i) → F)
    (b : ∀ i, Basis (X i) F (X i → F)) (e : ∀ j, Axes P X j) :
    coeff (basis (Pi.basisFun F P) b) (pack T) e =
      coeff b (T (e none)) (fun i => e (some i)) := by
  rw [coeff_pack]
  exact Pi.basisFun_repr F P _ _

/-- The support projects to exactly the union of the member supports,
independently of the list basis. This includes an empty union. -/
theorem support_pack (T : P → (∀ i, X i) → F)
    (B : ∀ j, Basis (Axes P X j) F (Axes P X j → F)) (e : ∀ i, X i) :
    (∃ q : P, coeff B (pack T) ((Equiv.piOptionEquivProd (β := Axes P X)).symm (q,e)) ≠ 0) ↔
      ∃ p, coeff (fun i => B (some i)) (T p) e ≠ 0 := by
  let v : P → F := fun p => coeff (fun i => B (some i)) (T p) e
  simp_rw [coeff_pack]
  change (∃ q, (B none).repr v q ≠ 0) ↔ ∃ p, v p ≠ 0
  constructor
  · rintro ⟨q,hq⟩
    by_contra! h
    have hz : v = 0 := funext h
    exact hq (by rw [hz, map_zero, Finsupp.zero_apply])
  · rintro ⟨p,hp⟩
    by_contra! h
    have hz : v = 0 := (B none).repr.injective (by rw [map_zero]; exact Finsupp.ext h)
    exact hp (congrFun hz p)

/-- With a uniform upper bound on the list contribution, the same active
basis and weights cover every member at the remaining demand. -/
theorem partial_demand (hc : Covers B (pack T) u r) (hv : ∀ p, u none p ≤ δ) :
    0 ≤ (fun i => u (some i)) ∧ ∀ p, Covers (fun i => B (some i)) (T p)
      (fun i => u (some i)) (r-δ) := by
  have nn : 0 ≤ (fun i => u (some i)) := fun i => hc.1 (some i)
  refine ⟨nn, fun p => ⟨nn, fun e he => ?_⟩⟩
  obtain ⟨q,hq⟩ := (support_pack T B e).mpr ⟨p,he⟩
  have h := hc.2 _ hq
  rw [Fintype.sum_option] at h
  exact sub_le_iff_le_add'.mpr (h.trans (add_le_add (hv q) le_rfl))

/-- The separate nonnegativity conjunct is essential for an empty list. -/
theorem zero_list_iff (B : ∀ j, Basis (Axes P X j) F (Axes P X j → F))
    (T : P → (∀ i, X i) → F) (w : ∀ i, X i → ℝ) (r : ℝ) :
    Covers B (pack T) (weights 0 w) r ↔
      0 ≤ w ∧ ∀ p, Covers (fun i => B (some i)) (T p) w r := by
  constructor
  · intro hc
    have h := partial_demand (δ := 0) hc (fun _ => le_rfl)
    rw [sub_zero] at h
    exact h
  · rintro ⟨nn,hc⟩
    refine ⟨?_,fun e he => ?_⟩
    · intro j
      cases j with
      | none => exact le_rfl
      | some i => exact nn i
    · have hex : ∃ p, coeff (fun i => B (some i)) (T p) (fun i => e (some i)) ≠ 0 := by
        apply (support_pack T B _).mp
        refine ⟨e none,?_⟩
        let φ := Equiv.piOptionEquivProd (β := Axes P X)
        change coeff B (pack T) (φ.symm (φ e)) ≠ 0
        rw [φ.symm_apply_apply]
        exact he
      obtain ⟨p,hp⟩ := hex
      rw [Fintype.sum_option]
      exact (hc p).2 _ hp |>.trans_eq (zero_add _).symm

theorem zero_list_simultaneous_iff (B : ∀ j, Basis (Axes P X j) F (Axes P X j → F))
    (T : P → (∀ i, X i) → F) (w : ∀ i, X i → ℝ) :
    Simultaneous B (fun _ : Unit => pack T) (weights 0 w) ↔
      Simultaneous (fun i => B (some i)) T w := by
  constructor
  · intro hc
    obtain ⟨nn,h⟩ := (zero_list_iff B T w 1).mp (hc.covers ())
    exact ⟨nn,fun p => (h p).2⟩
  · intro hc
    have h := (zero_list_iff B T w 1).mpr ⟨hc.1,hc.covers⟩
    exact ⟨h.1,fun _ => h.2⟩

#check coeff_pack
#print axioms coeff_pack
#check coeff_coordinate
#print axioms coeff_coordinate
#check support_pack
#print axioms support_pack
#check partial_demand
#print axioms partial_demand
#check zero_list_iff
#print axioms zero_list_iff
#check zero_list_simultaneous_iff
#print axioms zero_list_simultaneous_iff
end SliceCore.TensorTransport.Power.ListPack
