module

public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint
open Classical Module Submodule

variable {F X Y Z L G : Type*} [Field F]

/-- A crossing generator on the low coordinates `X` and initial high box `Y`.
`R` and `S` are its fixed and free low coordinates. Its multiplier sees only
`S` and the free high setting `setting y`. The fixed factor may depend on all
of `y`, so we need no product hypothesis on the high box. -/
structure Crossing (F X Y : Type*) where
  R : Type
  S : Type
  B : Type
  [finR : Fintype R]
  [finS : Fintype S]
  [finB : Fintype B]
  join : R × S ≃ X
  setting : Y → B
  weight : Y → R → F

attribute [instance] Crossing.finR Crossing.finS Crossing.finB

namespace Crossing
variable (c : Crossing F X Y)

/-- The actual flattening with the free low coordinates as rows. -/
def joint (T : Matrix X Z F) : Matrix c.S (c.R × Z) F :=
  Matrix.of fun s p => T (c.join (p.1, s)) p.2

def term (m : c.B → c.S → F) (y : Y) (x : X) : F :=
  c.weight y (c.join.symm x).1 * m (c.setting y) (c.join.symm x).2

variable [Fintype Y]

/-- Contract the fixed low coordinates and collect equal free high settings. -/
private def response : (Y → X → F) →ₗ[F] (c.B → c.S → F) where
  toFun f b := ∑ y, ∑ r, (if c.setting y = b then c.weight y r else 0) •
    (fun s => f y (c.join (r, s)))
  map_add' f g := by
    funext b s
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_add, Finset.sum_add_distrib]
  map_smul' a f := by
    funext b s
    simp only [RingHom.id_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, mul_left_comm a]

private theorem response_mem (T : Matrix X Z F) (f : Y → X → F)
    (hf : ∀ y, f y ∈ span F (Set.range T.col)) (b : c.B) :
    c.response f b ∈ span F (Set.range (c.joint T).col) := by
  let V := span F (Set.range (c.joint T).col)
  refine V.sum_mem fun y _ => V.sum_mem fun r _ => V.smul_mem _ ?_
  have sub : span F (Set.range T.col) ≤
      V.comap (LinearMap.funLeft F F (fun s => c.join (r, s))) := by
    apply span_le.mpr
    rintro _ ⟨z, rfl⟩
    exact subset_span (Set.mem_range_self (f := (c.joint T).col) (r, z))
  exact sub (hf y)

private theorem pairing [Fintype X] (f : Y → X → F) (m : c.B → c.S → F) :
    (∑ y, ∑ x, f y x * c.term m y x) = ∑ b, ∑ s, c.response f b s * m b s := by
  have expand (y : Y) : (∑ x, f y x * c.term m y x) =
      ∑ b, ∑ s, ∑ r, (if c.setting y = b then c.weight y r else 0) *
        f y (c.join (r, s)) * m b s := by
    rw [← c.join.sum_comp (fun x => f y x * c.term m y x), Fintype.sum_prod_type,
      Finset.sum_comm]
    simp only [term, Equiv.symm_apply_apply]
    rw [Finset.sum_eq_single (c.setting y)]
    · simp only [ite_true]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ac_rfl
    · intro b _ ne
      simp [Ne.symm ne]
    · simp
  simp_rw [expand]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  simp only [response, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_mul]

end Crossing

variable [Fintype L] [Fintype G] [Fintype X] [Fintype Y]

/-- All high translates of the local columns and the physical crossing terms. -/
def generated (A : Matrix X L F) (C : G → Crossing F X Y) (d : Y → L → F)
    (m : ∀ g, (C g).B → (C g).S → F) (y : Y) (x : X) : F :=
  (∑ l, A x l * d y l) + ∑ g, (C g).term (m g) y x

/-- Injectivity of test evaluation on arrays supported on the pivot positions. -/
def Separates (P : Y → X → Prop) (A : Matrix X L F) (C : G → Crossing F X Y) : Prop :=
  ∀ f : Y → X → F, (∀ y x, ¬P y x → f y x = 0) →
    (∀ d m, (∑ y, ∑ x, f y x * generated A C d m y x) = 0) → f = 0

/-- Interpolation on the pivot positions suffices; values elsewhere are irrelevant. -/
theorem separates_of_interpolation (P : Y → X → Prop) (A : Matrix X L F)
    (C : G → Crossing F X Y) (interp : ∀ t : Y → X → F, ∃ d m,
      ∀ y x, P y x → generated A C d m y x = t y x) : Separates P A C := by
  intro f support kill
  funext y x
  let t : Y → X → F := fun i j => if i = y then if j = x then 1 else 0 else 0
  obtain ⟨d, m, h⟩ := interp t
  have eq (i : Y) (j : X) : f i j * generated A C d m i j = f i j * t i j := by
    by_cases p : P i j
    · rw [h i j p]
    · rw [support i j p, zero_mul, zero_mul]
  have zero := kill d m
  simp_rw [eq] at zero
  simpa [t, mul_ite] using zero

private theorem generated_kill (A : Matrix X L F) (C : G → Crossing F X Y)
    (f : Y → X → F) (ha : ∀ y, A.transpose.mulVecLin (f y) = 0)
    (hc : ∀ g, (C g).response f = 0) (d : Y → L → F) (m : ∀ g, (C g).B → (C g).S → F) :
    (∑ y, ∑ x, f y x * generated A C d m y x) = 0 := by
  have localZero (y : Y) : (∑ x, f y x * ∑ l, A x l * d y l) = 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro l _
    have hz : (∑ x, A x l * f y x) = 0 := congrFun (ha y) l
    simp_rw [mul_left_comm (f y _) (A _ _), ← mul_assoc, ← Finset.sum_mul, hz, zero_mul]
  simp only [generated, mul_add, Finset.sum_add_distrib, localZero, zero_add]
  simp only [Finset.mul_sum]
  conv_lhs =>
    enter [2, y]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun g _ => ?_
  rw [(C g).pairing, hc g]
  simp

variable [Fintype Z]

/-- Theorem 23, before omission: take *all* high translates of the column
span of `T`. Local terms cost nothing. Each crossing term is charged its own
free high cardinality times the rank of its actual free-low flattening. -/
theorem test_charge (T : Matrix X Z F) (P : Y → X → Prop) (A : Matrix X L F)
    (C : G → Crossing F X Y) (separate : Separates P A C)
    (normal : ∀ z y x, ¬P y x → T x z = 0)
    (kill : ∀ z, A.transpose.mulVecLin (T.col z) = 0) :
    Fintype.card Y * T.rank ≤ ∑ g, Fintype.card (C g).B * ((C g).joint T).rank := by
  let W := span F (Set.range T.col)
  let V (g : G) := span F (Set.range ((C g).joint T).col)
  let readTest : (Y → W) →ₗ[F] (Y → X → F) := LinearMap.pi fun y =>
    W.subtype.comp (LinearMap.proj y)
  let D : (Y → W) →ₗ[F] (∀ g, (C g).B → V g) := LinearMap.pi fun g =>
    LinearMap.pi fun b => LinearMap.codRestrict (V g)
      ((LinearMap.proj b).comp ((C g).response.comp readTest))
      (fun a => (C g).response_mem T (readTest a) (fun y => (a y).property) b)
  have inj : Function.Injective D := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    have zero : readTest a = 0 := by
      apply separate
      · intro y x hx
        have sub : W ≤ LinearMap.ker (LinearMap.proj x : (X → F) →ₗ[F] F) := by
          apply span_le.mpr
          rintro _ ⟨z, rfl⟩
          exact normal z y x hx
        exact sub (a y).property
      · apply generated_kill
        · have sub : W ≤ LinearMap.ker A.transpose.mulVecLin := by
            apply span_le.mpr
            rintro _ ⟨z, rfl⟩
            exact kill z
          exact fun y => sub (a y).property
        · intro g
          funext b
          exact congrArg Subtype.val (congrFun (congrFun ha g) b)
    exact funext fun y => Subtype.ext (congrFun zero y)
  have dim := LinearMap.finrank_le_finrank_of_injective inj
  simp only [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul] at dim
  simpa only [Matrix.rank_eq_finrank_span_cols] using dim

/-- Removing columns loses at most their span dimension, even if the removed
family is dependent. -/
private theorem omit_rank (T : Matrix X Z F) (E : Set Z) :
    T.rank - (T.submatrix id (Subtype.val : E → Z)).rank ≤
      (T.submatrix id (Subtype.val : ↥Eᶜ → Z)).rank := by
  let U := span F (Set.range (T.submatrix id (Subtype.val : ↥Eᶜ → Z)).col)
  let V := span F (Set.range (T.submatrix id (Subtype.val : E → Z)).col)
  have sub : span F (Set.range T.col) ≤ U ⊔ V := by
    apply span_le.mpr
    rintro _ ⟨z, rfl⟩
    by_cases hz : z ∈ E
    · exact le_sup_right (a := U) (b := V) (subset_span ⟨⟨z, hz⟩, rfl⟩)
    · exact le_sup_left (a := U) (b := V) (subset_span ⟨⟨z, hz⟩, rfl⟩)
  rw [Nat.sub_le_iff_le_add, Matrix.rank_eq_finrank_span_cols,
    Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
  exact (Submodule.finrank_mono sub).trans ((Nat.le_add_right _ _).trans
    (U.finrank_sup_add_finrank_inf_eq V).le)

/-- Nonuniform prices, with an arbitrary omitted set charged by its rank.
In particular a missing tuple costs nothing if there is no such tuple. -/
theorem omission_charge (T : Matrix X Z F) (E : Set Z)
    (P : Y → X → Prop) (A : Matrix X L F) (C : G → Crossing F X Y)
    (separate : Separates P A C) (normal : ∀ z ∉ E, ∀ y x, ¬P y x → T x z = 0)
    (kill : ∀ z ∉ E, A.transpose.mulVecLin (T.col z) = 0) :
    Fintype.card Y * (T.rank - (T.submatrix id (Subtype.val : E → Z)).rank) ≤
      ∑ g, Fintype.card (C g).B * ((C g).joint T).rank := by
  let K := T.submatrix id (Subtype.val : ↥Eᶜ → Z)
  refine (Nat.mul_le_mul_left _ (omit_rank T E)).trans ?_
  refine (test_charge K P A C separate (fun z => normal z.val z.property)
    (fun z => kill z.val z.property)).trans ?_
  refine Finset.sum_le_sum fun g _ => Nat.mul_le_mul_left _ ?_
  exact ((C g).joint T).rank_submatrix_le id (Prod.map id (Subtype.val : ↥Eᶜ → Z))

/-- The high-slice charge, including all exceptional slices in both `T.rank`
and every price. `p` is the common bound on free high settings (`H^(h-1)` on
the high cube). No nonempty low alphabet or slice family is needed. -/
theorem high_charge (T : Matrix X Z F) (E : Set Z) {loss : ℕ} (omitOne : Fintype.card ↥E ≤ loss)
    (P : Y → X → Prop) (A : Matrix X L F) (C : G → Crossing F X Y)
    (separate : Separates P A C) (normal : ∀ z ∉ E, ∀ y x, ¬P y x → T x z = 0)
    (kill : ∀ z ∉ E, A.transpose.mulVecLin (T.col z) = 0)
    {H p q U : ℕ} (pos : 0 < p) (size : Fintype.card Y = H * p)
    (count : Fintype.card G ≤ q) (free : ∀ g, Fintype.card (C g).B ≤ p)
    (price : ∀ g, ((C g).joint T).rank ≤ U) : H * (T.rank - loss) ≤ q * U := by
  have lost : (T.submatrix id (Subtype.val : E → Z)).rank ≤ loss :=
    (Matrix.rank_le_card_width _).trans omitOne
  have bound := omission_charge T E P A C separate normal kill
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ = Fintype.card Y * (T.rank - loss) := by rw [size, mul_comm H p, mul_assoc]
    _ ≤ _ := (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left lost _)).trans bound
    _ ≤ ∑ _g : G, p * U := Finset.sum_le_sum fun g _ => Nat.mul_le_mul (free g) (price g)
    _ = Fintype.card G * (p * U) := by simp
    _ ≤ q * (p * U) := Nat.mul_le_mul_right _ count
    _ = p * (q * U) := mul_left_comm _ _ _

/-- Interpolation is only needed on the surviving column supports. The
setting of each crossing multiplier omits at least one high coordinate. -/
theorem cube_charge {H h q U : ℕ} (pos : 0 < H)
    (T : Matrix X Z F) (A : Matrix X L F) (C : G → Crossing F X (Fin (h+1) → Fin H))
    (E : Set Z) {loss : ℕ} (omitOne : Fintype.card ↥E ≤ loss)
    (interp : ∀ t : (Fin (h+1) → Fin H) → X → F, ∃ d m,
      ∀ y x, (∃ z ∉ E, T x z ≠ 0) → generated A C d m y x = t y x)
    (annihilate : ∀ (l : L) (d : Z → F), (∑ z, ∑ x, T x z * (A x l * d z)) = 0)
    (cross : ∀ g, ∃ i : Fin (h+1), ∀ y a,
      (C g).setting (Function.update y i a) = (C g).setting y)
    (count : Fintype.card G ≤ q) (price : ∀ g, ((C g).joint T).rank ≤ U) :
    H * (T.rank - loss) ≤ q * U := by
  let P := fun x => ∃ z ∉ E, T x z ≠ 0
  choose axis fixed using cross
  let C' (g : G) : Crossing F X (Fin (h+1) → Fin H) :=
    { R := (C g).R, S := (C g).S, B := Fin h → Fin H
      join := (C g).join, weight := (C g).weight
      setting := fun y => (axis g).removeNth y }
  have sep : Separates (fun _ => P) A C' := by
    apply separates_of_interpolation
    intro t
    obtain ⟨d, m, hm⟩ := interp t
    let a : Fin H := ⟨0, pos⟩
    let m' (g : G) (b : Fin h → Fin H) :=
      m g ((C g).setting ((axis g).insertNth (α := fun _ => Fin H) a b))
    refine ⟨d, m', fun y x hp => Eq.trans ?_ (hm y x hp)⟩
    unfold generated
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [Crossing.term, C', m', Fin.insertNth_removeNth, fixed]
  refine high_charge T E omitOne (fun _ => P) A C' sep ?_ ?_
    (p := H ^ h) (Nat.pow_pos pos) ?_ count ?_ price
  · exact fun z hz _ x hp => not_ne_iff.mp fun ne => hp ⟨z,hz,ne⟩
  · intro z _
    funext l
    have eq := annihilate l (fun w => if w = z then 1 else 0)
    rw [Finset.sum_eq_single z] at eq
    · change (∑ x, A x l * T x z) = 0
      simpa only [ite_true, mul_one, mul_comm (T _ z)] using eq
    · intro w _ ne
      simp [ne]
    · simp
  · simp [pow_succ']
  · intro g
    simp [C']

/-- Downward closure moves every nonexceptional support entry to every
initial test tuple. The designated entry may be outside the upper box. -/
theorem pivot_charge {D : Type*} [Preorder D] {H h q U : ℕ} (pos : 0 < H)
    (T : Matrix X Z F) (A : Matrix X L F) (C : G → Crossing F X (Fin (h+1) → Fin H))
    (lo : (Fin (h+1) → Fin H) → D) (hi : Z ↪ D) (below : ∀ y z, lo y ≤ hi z)
    (P : D → X → Prop) (lower : ∀ x, IsLowerSet {a | P a x})
    (bad : Set (D × X)) (single : bad.Subsingleton)
    (support : ∀ z x, T x z ≠ 0 → P (hi z) x ∨ (hi z, x) ∈ bad)
    (interp : ∀ t : (Fin (h+1) → Fin H) → X → F, ∃ d m,
      ∀ y x, P (lo y) x → generated A C d m y x = t y x)
    (annihilate : ∀ (l : L) (d : Z → F), (∑ z, ∑ x, T x z * (A x l * d z)) = 0)
    (cross : ∀ g, ∃ i : Fin (h+1), ∀ y a,
      (C g).setting (Function.update y i a) = (C g).setting y)
    (count : Fintype.card G ≤ q) (price : ∀ g, ((C g).joint T).rank ≤ U) :
    H * (T.rank - 1) ≤ q * U := by
  let E := {z | hi z ∈ Prod.fst '' bad}
  refine cube_charge pos T A C E (Fintype.card_le_one_iff_subsingleton.mpr ?_) ?_
    annihilate cross count price
  · exact ⟨fun i j => Subtype.ext (hi.injective (single.image Prod.fst i.property j.property))⟩
  intro t
  obtain ⟨d,m,hm⟩ := interp t
  refine ⟨d,m,?_⟩
  rintro y x ⟨z,hz,ne⟩
  rcases support z x ne with pivot | exc
  · exact hm y x (lower x (below y z) pivot)
  · exact False.elim (hz ⟨(hi z,x),exc,rfl⟩)

#check cube_charge
#print axioms cube_charge
#check separates_of_interpolation
#print axioms separates_of_interpolation
#check test_charge
#print axioms test_charge
#check omission_charge
#print axioms omission_charge
#check high_charge
#print axioms high_charge
#check pivot_charge
#print axioms pivot_charge
end SliceCore.Block.Joint
