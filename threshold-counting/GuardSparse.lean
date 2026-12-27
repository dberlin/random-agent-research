module

public import GuardJoint

@[expose] public section

/-! Sparse residuals for the guarded threshold reduction. A projection is
indexed by the actual bits needed for its selected offsets. All remaining
answers are tabulated separately, without taking a union of their scopes. -/

namespace ThresholdCounting.ProjectionGuard
open Finset Filter Topology
open scoped Classical
noncomputable section

variable {ι D Ω : Type}

/-- Boolean inputs are encoded by zero and one, not signs. -/
def bitVector (x : D → Bool) (j : D) : ℝ := if x j then 1 else 0

def restrictBits (S : Finset D) (x : D → Bool) : S → Bool := fun j => x j

variable [DecidableEq D]

def extendBits (S : Finset D) (a : S → Bool) (j : D) : Bool :=
  if h : j ∈ S then a ⟨j,h⟩ else false

variable [Fintype D]

def rowSupport (E : ι → D → ℝ) (i : ι) : Finset D := univ.filter fun j => E i j ≠ 0

def keySupport (E : ι → D → ℝ) (I : Finset ι) : Finset D := I.biUnion (rowSupport E)

abbrev SparseKey (E : ι → D → ℝ) (I : Finset ι) := ↥(keySupport E I) → Bool

def sparseOffsets (E : ι → D → ℝ) (θ : ι → ℝ) (x : D → Bool) (i : ι) : ℝ :=
  θ i - E i ⬝ᵥ bitVector x

variable {E L : ι → D → ℝ} {θ : ι → ℝ} {d : ℕ}

theorem keySupport_card_le (hd : ∀ i, (rowSupport E i).card ≤ d) (I : Finset ι) :
    (keySupport E I).card ≤ d * I.card := by
  rw [Nat.mul_comm]
  exact card_biUnion_le_card_mul I _ d fun i _ => hd i

theorem sparseKey_card (E : ι → D → ℝ) (I : Finset ι) :
    Fintype.card (SparseKey E I) = 2 ^ (keySupport E I).card := by
  simp [SparseKey]

theorem sparseKey_card_le (hd : ∀ i, (rowSupport E i).card ≤ d) (I : Finset ι) :
    Fintype.card (SparseKey E I) ≤ 2 ^ (d * I.card) := by
  rw [sparseKey_card]
  exact Nat.pow_le_pow_right (by decide) (keySupport_card_le hd I)

omit [DecidableEq D] in
theorem sparseOffsets_congr {i : ι} {x y : D → Bool}
    (h : ∀ j ∈ rowSupport E i, x j = y j) :
    sparseOffsets E θ x i = sparseOffsets E θ y i := by
  unfold sparseOffsets dotProduct
  congr 1
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : E i j = 0
  · simp [hj]
  · rw [bitVector, bitVector, h j (by simp [rowSupport, hj])]

/-- Zero-fill outside the key. Only selected entries of the recovered
vector may be used to solve the projection equations. -/
abbrev sparseKeys (L E : ι → D → ℝ) (θ : ι → ℝ) : Keys L (sparseOffsets E θ) where
  A I := SparseKey E I.val
  finite _ := inferInstance
  key I := restrictBits (keySupport E I.val)
  recover I a := sparseOffsets E θ (extendBits (keySupport E I.val) a)
  agree I x i hi := by
    refine sparseOffsets_congr fun j hj => ?_
    have hj' : j ∈ keySupport E I.val := mem_biUnion.mpr ⟨i,hi,hj⟩
    simp [extendBits, hj', restrictBits]

omit [DecidableEq D] in
/-- The guard reads the original, unperturbed comparisons, including ties. -/
theorem sparse_originalAnswer (weak : ι → Bool) (L E : ι → D → ℝ) (θ : ι → ℝ)
    (x : D → Bool) :
    originalAnswer weak L (sparseOffsets E θ x) (bitVector x) =
      originalAnswer weak (L + E) θ (bitVector x) := by
  funext i
  simp only [originalAnswer, sparseOffsets, Pi.add_apply, add_dotProduct,
    sub_le_iff_le_add, sub_lt_iff_lt_add]

variable [DecidableEq ι] {weak : ι → Bool} {e : ι → ℕ} {t : ℝ} {c : D → ℝ}

/-- One point and one vector of multipliers per key, shared by every patch. -/
abbrev SparseProjections (L E : ι → D → ℝ) (θ : ι → ℝ) (e : ι → ℕ)
    (weak : ι → Bool) (t : ℝ) (c : D → ℝ) :=
  ∀ I : IndependentSet L, ∀ a : SparseKey E I.val,
    Projection L (perturb e weak ((sparseKeys L E θ).recover I a) t) c I.val

variable (p : SparseProjections L E θ e weak t c)

/-- A table on the row's own support. The projected point is evaluated
using the fixed key; the row's offset uses the table argument instead. -/
def answerTable (I : IndependentSet L) (a : SparseKey E I.val) (i : ι)
    (u : rowSupport E i → Bool) : Bool :=
  decide (perturb e weak (sparseOffsets E θ (extendBits (rowSupport E i) u)) t i <
    L i ⬝ᵥ (p I a).point)

omit [DecidableEq ι] in
theorem answerTable_eq (I : IndependentSet L) (x : D → Bool) (i : ι) :
    answerTable p I (restrictBits (keySupport E I.val) x) i (restrictBits (rowSupport E i) x) =
      ((sparseKeys L E θ).atInput I x (p I ((sparseKeys L E θ).key I x))).answer i := by
  have h : sparseOffsets E θ (extendBits (rowSupport E i)
      (restrictBits (rowSupport E i) x)) i = sparseOffsets E θ x i :=
    sparseOffsets_congr fun j hj => by simp [extendBits, hj, restrictBits]
  apply Bool.decide_congr
  simp only [Keys.atInput, perturb, h]

/-- Selected rows become constants. No other table has more than one
residual row as its scope. -/
def patchTable (z : Term L) (a : SparseKey E z.1.val) (i : ι)
    (u : rowSupport E i → Bool) : Bool :=
  if h : i ∈ z.1.val then z.2 ⟨i,h⟩ else answerTable p z.1 a i u

def patchBits (z : Term L) (a : SparseKey E z.1.val) (x : D → Bool) (i : ι) : Bool :=
  patchTable p z a i (restrictBits (rowSupport E i) x)

theorem patchBits_eq (z : Term L) (x : D → Bool) :
    patchBits p z (restrictBits (keySupport E z.1.val) x) x =
      ((sparseKeys L E θ).atInput z.1 x (p z.1 ((sparseKeys L E θ).key z.1 x))).patch z.2 := by
  funext i
  simp only [patchBits, patchTable, Projection.patch, answerTable_eq]

theorem patch_local (z : Term L) {x y : D → Bool} {i : ι} (hi : i ∉ z.1.val)
    (hk : restrictBits (keySupport E z.1.val) x = restrictBits (keySupport E z.1.val) y)
    (hr : ∀ j ∈ rowSupport E i, x j = y j) :
    let K := sparseKeys L E θ
    (K.atInput z.1 x (p z.1 (K.key z.1 x))).patch z.2 i =
      (K.atInput z.1 y (p z.1 (K.key z.1 y))).answer i := by
  have he : restrictBits (rowSupport E i) x = restrictBits (rowSupport E i) y :=
    funext fun j => hr j j.property
  simp only [Projection.patch, dite_eq_right hi]
  rw [← answerTable_eq p z.1 x i, ← answerTable_eq p z.1 y i, hk, he]

/-- Joint answers before discarding the guard failures. -/
def patchTest (top : (ι → Bool) → Ω) (z : Term L) (a : SparseKey E z.1.val)
    (x : D → Bool) : (z.1.val → Bool) × Ω :=
  (restrictBits z.1.val (originalAnswer weak (L + E) θ (bitVector x)),
    top (patchBits p z a x))

def patchOK (z : Term L) (a : SparseKey E z.1.val) (v : (z.1.val → Bool) × Ω) : Bool :=
  decide (∀ i : z.1.val, v.1 i = (p z.1 a).orientation i)

/-- Each top score is a sum of weighted Boolean tables. -/
theorem patch_top_score [Fintype ι] (z : Term L) (a : SparseKey E z.1.val)
    (x : D → Bool) (β : ι → ℝ) :
    β ⬝ᵥ bitVector (patchBits p z a x) =
      ∑ i, if patchTable p z a i (restrictBits (rowSupport E i) x) then β i else 0 := by
  refine sum_congr rfl fun i _ => ?_
  unfold bitVector patchBits
  split <;> simp

section Product

/-- Coordinate laws, including point masses for an already pinned prefix. -/
def bitLaw (μ : D → Bool → ℝ) (x : D → Bool) : ℝ := ∏ j, μ j (x j)

def pinBits (μ : D → Bool → ℝ) (S : Finset D) (a : S → Bool) (j : D) (b : Bool) : ℝ :=
  if h : j ∈ S then (if b = a ⟨j,h⟩ then 1 else 0) else μ j b

def keyMass (μ : D → Bool → ℝ) (S : Finset D) (a : S → Bool) : ℝ := ∏ j : S, μ j (a j)

variable {μ : D → Bool → ℝ}

theorem bitLaw_total (total : ∀ j, ∑ b, μ j b = 1) : ∑ x, bitLaw μ x = 1 := by
  unfold bitLaw
  rw [← Fintype.prod_sum]
  exact prod_eq_one fun i _ => total i

omit [Fintype D] in
theorem pinBits_total (total : ∀ j, ∑ b, μ j b = 1) (S : Finset D) (a : S → Bool)
    (j : D) : ∑ b, pinBits μ S a j b = 1 := by
  by_cases h : j ∈ S
  · simp [pinBits, h]
  · simpa only [pinBits, dite_eq_right h] using total j

/-- Factorization also holds for assignments of mass zero. -/
theorem keyMass_mul_pin (μ : D → Bool → ℝ) (S : Finset D) (a : S → Bool) (x : D → Bool) :
    keyMass μ S a * bitLaw (pinBits μ S a) x =
      if restrictBits S x = a then bitLaw μ x else 0 := by
  split
  next h =>
    subst a
    have hk : keyMass μ S (restrictBits S x) = ∏ j, if j ∈ S then μ j (x j) else 1 := by
      rw [← prod_filter, show univ.filter (· ∈ S) = S by ext; simp]
      exact prod_coe_sort S (fun j => μ j (x j))
    rw [hk, bitLaw, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    by_cases hj : j ∈ S <;> simp [pinBits, hj, restrictBits]
  next h =>
    obtain ⟨j,hj⟩ := Function.ne_iff.mp h
    have hz : pinBits μ S a j (x j) = 0 := by
      change x j ≠ a j at hj
      simp [pinBits, j.property, hj]
    rw [bitLaw, prod_eq_zero (mem_univ j.val) hz, mul_zero]

omit [DecidableEq ι] in
theorem sparseMass_eq (total : ∀ j, ∑ b, μ j b = 1) (z : Term L) (a : SparseKey E z.1.val) :
    (sparseKeys L E θ).mass (bitLaw μ) z a = keyMass μ (keySupport E z.1.val) a := by
  let S := keySupport E z.1.val
  calc
    _ = ∑ x, keyMass μ S a * bitLaw (pinBits μ S a) x := by
      unfold Keys.mass
      refine sum_congr rfl fun x _ => ?_
      rw [keyMass_mul_pin]
      simp [sparseKeys, S]
    _ = _ := by rw [← mul_sum, bitLaw_total (pinBits_total total _ _), mul_one]

end Product

variable [DecidableEq Ω] (top : (ι → Bool) → Ω)

/-- The exact summand of `Keys.joint`, without the outer sign. -/
def sparseGuarded (z : Term L) (x : D → Bool) (o : Ω) : ℝ :=
  let K := sparseKeys L E θ
  let q := K.atInput z.1 x (p z.1 (K.key z.1 x))
  q.guard (originalAnswer weak L (sparseOffsets E θ x) (bitVector x)) *
    (if top (q.patch z.2) = o then 1 else 0)

theorem sparseGuarded_eq (z : Term L) (x : D → Bool) (o : Ω) :
    let a := (sparseKeys L E θ).key z.1 x
    let v := patchTest p top z a x
    sparseGuarded p top z x o = if patchOK p z a v ∧ v.2 = o then 1 else 0 := by
  simp only [sparseGuarded, sparse_originalAnswer, patchTest, patchBits_eq, patchOK,
    Projection.guard, Keys.atInput, Projection.orientation, restrictBits, decide_eq_true_eq,
    Subtype.forall, ite_and]
  rw [ite_mul, one_mul, zero_mul]
  exact if_congr Iff.rfl rfl rfl

/-- Conditioning on a positive key is exactly pinning those coordinates.
The guard-success mass is retained, not divided by its own probability. -/
theorem sparseConditional_eq {μ : D → Bool → ℝ} (total : ∀ j, ∑ b, μ j b = 1)
    (z : Term L) (a : SparseKey E z.1.val) (ha : 0 < keyMass μ (keySupport E z.1.val) a) :
    (sparseKeys L E θ).conditional (bitLaw μ) (sparseGuarded p top) z a =
      SignedLaw.guarded (bitLaw (pinBits μ (keySupport E z.1.val) a))
        (patchTest p top z a) (patchOK p z a) Prod.snd := by
  funext o
  unfold Keys.conditional
  rw [sparseMass_eq (θ := θ) total z a, div_eq_iff ha.ne', mul_comm,
    SignedLaw.guarded, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_ite, keyMass_mul_pin, mul_zero, sparseGuarded_eq]
  by_cases h : restrictBits (keySupport E z.1.val) x = a
  · subst a
    simp [sparseKeys]
  · simp [sparseKeys, h]

variable [Fintype ι] [Fintype Ω]

omit [DecidableEq D] [Fintype D] in
/-- The paper's term count, before splitting into keys. -/
theorem term_card (L : ι → D → ℝ) :
    Fintype.card (Term L) = ∑ I : IndependentSet L, 2 ^ I.val.card := by
  simp [Term, Fintype.card_sigma]

theorem sparseCall_card_le (L : ι → D → ℝ) (hd : ∀ i, (rowSupport E i).card ≤ d) :
    Fintype.card (Σ z : Term L, SparseKey E z.1.val) ≤
      2 ^ (d * Module.finrank ℝ (Submodule.span ℝ (Set.range L))) * Fintype.card (Term L) := by
  rw [Fintype.card_sigma, Nat.mul_comm, ← card_univ, ← smul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun z _ => (sparseKey_card_le hd _).trans ?_
  let S := Submodule.span ℝ (Set.range L)
  have ind : LinearIndependent ℝ (fun i : z.1.val =>
      (⟨L i, Submodule.subset_span (Set.mem_range_self i.val)⟩ : S)) :=
    z.1.property.codRestrict S _
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _
    (by simpa only [Fintype.card_coe] using ind.fintype_card_le_finrank))

/-- Estimates of the joint selected bottom and patched top tests on pinned
product laws suffice. Only the number of terms multiplies the error. -/
theorem sparseJoint (L E : ι → D → ℝ) (θ : ι → ℝ) (weak : ι → Bool) (c : D → ℝ)
    (inj : Function.Injective e) (μ : D → Bool → ℝ) (hw : ∀ j b, 0 ≤ μ j b)
    (total : ∀ j, ∑ b, μ j b = 1) (top : (ι → Bool) → Ω) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ p : SparseProjections L E θ e weak t c,
      ∀ (δ : ℝ) (v : ∀ z : Term L, SparseKey E z.1.val → (z.1.val → Bool) × Ω → ℝ),
        (∀ z a, 0 < keyMass μ (keySupport E z.1.val) a →
          ∀ event : (z.1.val → Bool) × Ω → Bool,
            |(∑ u, if event u then v z a u else 0) -
              ∑ x, if event (patchTest p top z a x) then
                bitLaw (pinBits μ (keySupport E z.1.val) a) x else 0| ≤ δ) →
        Fintype.card (Term L) * δ < 1 →
        let est := SignedLaw.estimate
          (fun (z : Term L) (a : SparseKey E z.1.val) => keyMass μ (keySupport E z.1.val) a)
          (fun z a => decide ((p z.1 a).weight z.2 = -1))
          (fun z a => SignedLaw.guarded (v z a) id (patchOK p z a) Prod.snd)
        (∀ o, 0 ≤ est o) ∧ (∑ o, est o = 1) ∧ SignedLaw.Close est
          (fun o => ∑ x, if top (originalAnswer weak (L + E) θ (bitVector x)) = o then
            bitLaw μ x else 0) (Fintype.card (Term L) * δ) := by
  let K := sparseKeys L E θ
  filter_upwards [K.joint weak c bitVector inj (bitLaw μ)
    (fun x => prod_nonneg fun j _ => hw j (x j)) (bitLaw_total total) top] with t ht
  obtain ⟨p,hp⟩ := ht
  refine ⟨p, fun δ v err small => ?_⟩
  let u (z : Term L) (a : SparseKey E z.1.val) :=
    SignedLaw.guarded (v z a) id (patchOK p z a) Prod.snd
  have h := hp δ u (by
    intro z a ha
    change 0 < (sparseKeys L E θ).mass (bitLaw μ) z a at ha
    rw [sparseMass_eq (θ := θ) (E := E) total z a] at ha
    change SignedLaw.Close (u z a)
      ((sparseKeys L E θ).conditional (bitLaw μ) (sparseGuarded p top) z a) δ
    rw [sparseConditional_eq p top total z a ha]
    exact SignedLaw.guarded_error _ _ id _ _ _ (err z a ha)) small
  have hm : K.mass (bitLaw μ) = fun z a => keyMass μ (keySupport E z.1.val) a :=
    funext fun z => funext fun a => sparseMass_eq total z a
  simp only [hm, sparse_originalAnswer] at h
  exact h

end
end ThresholdCounting.ProjectionGuard
