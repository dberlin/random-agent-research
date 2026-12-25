module

public import ThreeWidth

@[expose] public section
noncomputable section
namespace SliceCore.Block.AxisMaps
open Classical Finset

variable {I V F : Type} [Field F] {X Y : I → Type}

/-- The actual product of the alphabets on a block, including the empty product. -/
abbrev Grid (X : I → Type) (D : Finset I) := (i : ↥D) → X i.val

def part (D : Finset I) (x : ∀ i, X i) : Grid X D := fun i => x i.val

/-- Apply the matrices on precisely the axes of `D`. -/
def act [∀ i, Fintype (X i)] {B : Subfield F} (M : ∀ i, Matrix (Y i) (X i) B)
    (D : Finset I) : (Grid X D → F) →ₗ[F] (Grid Y D → F) where
  toFun f y := ∑ x : Grid X D, f x * ∏ i : ↥D, (M i (y i) (x i) : F)
  map_add' f g := by funext y; simp only [Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' c f := by
    funext y
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum, mul_assoc]

/-- Each individual axis map is linear over the ambient field. -/
def axis [∀ i, Fintype (X i)] {B : Subfield F} (M : ∀ i, Matrix (Y i) (X i) B)
    (i : I) : (X i → F) →ₗ[F] (Y i → F) where
  toFun f y := ∑ x, f x * (M i y x : F)
  map_add' f g := by funext y; simp only [Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' c f := by
    funext y
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum, mul_assoc]

theorem axis_single [∀ i, Fintype (X i)] {B : Subfield F} (M : ∀ i, Matrix (Y i) (X i) B)
    (i : I) (x : X i) (y : Y i) : axis M i (Pi.single x 1) y = (M i y x : F) := by
  simp [axis, Pi.single_apply]

/-- The block action is the tensor product of these same individual maps. -/
theorem act_pure [∀ i, Fintype (X i)] {B : Subfield F} (M : ∀ i, Matrix (Y i) (X i) B)
    (D : Finset I) (f : ∀ i : ↥D, X i → F) (y : Grid Y D) :
    act M D (fun x => ∏ i, f i (x i)) y = ∏ i : ↥D, axis M i (f i) (y i) := by
  change _ = ∏ i : ↥D, ∑ x, f i x * (M i (y i) x : F)
  rw [Fintype.prod_sum]
  simp only [prod_mul_distrib]
  rfl

variable (π : ∀ i, V → X i)

def pull (D : Finset I) (f : Grid X D → F) : Table I V F :=
  fun z => f (fun i => π i (z i))

omit [Field F] in
theorem pull_on (D : Finset I) (f : Grid X D → F) : On D (pull π D f) :=
  fun _ _ e => congrArg f (funext fun i => congrArg (π i) (e i i.property))

private def delta (D : Finset I) (x : ∀ i, X i) : Table I V F :=
  fun z => if ∀ i ∈ D, π i (z i) = x i then 1 else 0

private theorem delta_on (D : Finset I) (x : ∀ i, X i) : On D (delta (F := F) π D x) := by
  intro z w h
  have e : (∀ i ∈ D, π i (z i) = x i) ↔ ∀ i ∈ D, π i (w i) = x i :=
    forall_congr' fun i => forall_congr' fun hi => by rw [h i hi]
  simp only [delta, e]

private def fill (a : ∀ i, X i) (D : Finset I) (z : Grid X D) (i : I) :=
  if h : i ∈ D then z ⟨i,h⟩ else a i

private theorem expand [∀ i, Fintype (X i)] (a : ∀ i, X i) (D : Finset I) (f : Grid X D → F) :
    pull π D f = ∑ z : Grid X D, f z • delta π D (fill a D z) := by
  funext w
  let x : Grid X D := fun i => π i (w i)
  have e (z : Grid X D) : (∀ i ∈ D, π i (w i) = fill a D z i) ↔ x = z := by
    constructor
    · intro h
      funext i
      simpa only [fill, dite_eq_left i.property] using h i i.property
    · rintro rfl i hi
      simp only [fill, dite_eq_left hi, x]
  change f x = _
  simp [delta, e]

variable [Fintype I] (P : Sketch (univ : Finset I) V F)

private def kernel (D : Finset I) (x : ∀ i, X i) (y : I → V) : F :=
  P.act D (delta π D x) y

private theorem congr_kernel {D : Finset I} {x x' : ∀ i, X i} {y y' : I → V}
    (hx : ∀ i ∈ D, x i = x' i) (hy : ∀ i ∈ D, y i = y' i) :
    kernel π P D x y = kernel π P D x' y' := by
  have e : delta (F := F) π D x = delta π D x' := by
    funext z
    have h : (∀ i ∈ D, π i (z i) = x i) ↔ ∀ i ∈ D, π i (z i) = x' i :=
      forall_congr' fun i => forall_congr' fun hi => by rw [hx i hi]
    unfold delta
    by_cases he : ∀ i ∈ D, π i (z i) = x i
    · rw [ite_eq_left he, ite_eq_left (h.mp he)]
    · rw [ite_eq_right he, ite_eq_right (mt h.mpr he)]
  unfold kernel
  rw [e]
  exact P.localize (subset_univ _) (delta_on π D x') y y' hy

private theorem split_kernel (D : Finset I) (x : ∀ i, X i) (y : I → V) :
    kernel π P univ x y = kernel π P (univ \ D) x y * kernel π P D x y := by
  have eq : delta (F := F) π univ x = delta π (univ \ D) x * delta π D x := by
    funext z
    have h : (∀ i ∈ univ, π i (z i) = x i) ↔
        (∀ i ∈ univ \ D, π i (z i) = x i) ∧ (∀ i ∈ D, π i (z i) = x i) := by
      refine ⟨fun e => ⟨fun i _ => e i (mem_univ _), fun i _ => e i (mem_univ _)⟩, ?_⟩
      rintro ⟨e,g⟩ i hi
      exact if hd : i ∈ D then g i hd else e i (mem_sdiff.mpr ⟨hi,hd⟩)
    simp only [delta, Pi.mul_apply, h]
    split_ifs <;> simp_all
  unfold kernel
  rw [eq, P.split (subset_univ D) (delta_on π _ x) (delta_on π _ x)]
  rfl

private def mix {Z : I → Type} (D : Finset I) (x a : ∀ i, Z i) (i : I) :=
  if i ∈ D then x i else a i

private theorem splice (D : Finset I) (x a : ∀ i, X i) (y b : I → V) :
    kernel π P univ (mix D x a) (mix D y b) =
      kernel π P (univ \ D) a b * kernel π P D x y := by
  rw [split_kernel π P D]
  exact congrArg₂ (· * ·)
    (congr_kernel π P (fun i hi => ite_eq_right (mem_sdiff.mp hi).2)
      (fun i hi => ite_eq_right (mem_sdiff.mp hi).2))
    (congr_kernel π P (fun i hi => ite_eq_left hi) (fun i hi => ite_eq_left hi))

/-- The full sketch need only split across complementary blocks. At a nonzero
entry each complementary factor is nonzero; normalizing there removes the
possibly different scale chosen by the sketch on each block. -/
private theorem factor (B : Subfield F)
    (preserve : ∀ U : Table I V F, (∀ x, U x ∈ B) → ∀ x, P.act univ U x ∈ B)
    (a : ∀ i, X i) (b : I → V) (nz : kernel π P univ a b ≠ 0) :
    ∃ M : ∀ i, Matrix V (X i) B, ∀ D x y,
      kernel π P D x y = kernel π P D a b * ∏ i ∈ D, (M i (y i) (x i) : F) := by
  have inside (x : ∀ i, X i) (y : I → V) : kernel π P univ x y ∈ B := by
    apply preserve
    intro z
    unfold delta
    split <;> simp
  let M (i : I) : Matrix V (X i) B := Matrix.of fun v w =>
    ⟨kernel π P univ (Function.update a i w) (Function.update b i v) / kernel π P univ a b,
      B.div_mem (inside _ _) (inside a b)⟩
  have nonzero (D : Finset I) : kernel π P (univ \ D) a b ≠ 0 ∧ kernel π P D a b ≠ 0 :=
    mul_ne_zero_iff.mp (by rw [← split_kernel]; exact nz)
  have single (i : I) (x : ∀ i, X i) (y : I → V) :
      kernel π P {i} x y = kernel π P {i} a b * (M i (y i) (x i) : F) := by
    apply mul_left_cancel₀ (nonzero {i}).1
    rw [← splice, ← mul_assoc, ← split_kernel]
    have upd {Z : I → Type} (z w : ∀ i, Z i) : mix {i} z w = Function.update w i (z i) := by
      funext j
      by_cases e : j = i
      · subst j; simp [mix]
      · simp [mix, e]
    rw [upd x a, upd y b]
    exact (mul_div_cancel₀ _ nz).symm
  refine ⟨M, fun D x y => ?_⟩
  apply mul_left_cancel₀ (nonzero D).1
  rw [← splice, ← mul_assoc, ← split_kernel]
  induction D using Finset.induction_on with
  | empty =>
    have emp {Z : I → Type} (z w : ∀ i, Z i) : mix ∅ z w = w := by funext j; simp [mix]
    rw [emp x a, emp y b, prod_empty, mul_one]
  | @insert i D hi ih =>
    let u := mix D x a
    let v := mix D y b
    have c : kernel π P (univ \ {i}) (mix (insert i D) x a) (mix (insert i D) y b) =
        kernel π P (univ \ {i}) u v := by
      apply congr_kernel <;> intro j hj <;>
        simp [u, v, mix, show j ≠ i from fun e => (mem_sdiff.mp hj).2 (mem_singleton.mpr e)]
    have d : kernel π P {i} (mix (insert i D) x a) (mix (insert i D) y b) =
        kernel π P {i} x y := by
      apply congr_kernel <;> simp [mix]
    have e : kernel π P {i} a b = kernel π P {i} u v := by
      apply congr_kernel <;> simp [u, v, mix, hi]
    rw [split_kernel π P {i}, c, d, single, e, ← mul_assoc, ← split_kernel,
      show kernel π P univ u v = _ from ih, prod_insert hi, mul_assoc, mul_comm _ (M i (y i) (x i) : F)]

/-- Recover matrices over `B` on the actual input alphabets, even when the
original sketch only preserves `B` on the entire product. Each block has
its own nonzero scalar, which can be absorbed into a free multiplier. -/
theorem recover [∀ i, Fintype (X i)] (B : Subfield F)
    (preserve : ∀ U : Table I V F, (∀ x, U x ∈ B) → ∀ x, P.act univ U x ∈ B)
    (base : ∀ i, X i) (f₀ : Grid X univ → F) (ne : P.act univ (pull π univ f₀) ≠ 0) :
    ∃ (M : ∀ i, Matrix V (X i) B) (c : Finset I → F), (∀ D, c D ≠ 0) ∧
      ∀ D (f : Grid X D → F) y,
        P.act D (pull π D f) y = c D * act (Y := fun _ => V) M D f (part D y) := by
  have anchor : ∃ a b, kernel π P univ a b ≠ 0 := by
    by_contra! h
    apply ne
    rw [expand π base, map_sum]
    funext y
    simp only [Finset.sum_apply, Pi.zero_apply]
    apply sum_eq_zero
    intro z _
    rw [map_smul, Pi.smul_apply, show P.act univ (delta π univ (fill base univ z)) y = 0 from
      h _ _, smul_zero]
  obtain ⟨a,b,nz⟩ := anchor
  obtain ⟨M,hM⟩ := factor π P B preserve a b nz
  refine ⟨M, fun D => kernel π P D a b, fun D => ?_, ?_⟩
  · exact (mul_ne_zero_iff.mp (by rw [← split_kernel π P D]; exact nz :
      kernel π P (univ \ D) a b * kernel π P D a b ≠ 0)).2
  intro D f y
  rw [expand π a, map_sum]
  simp only [Finset.sum_apply]
  change _ = _ * ∑ z : Grid X D, f z * ∏ i : ↥D, (M i (y i) (z i) : F)
  rw [mul_sum]
  apply sum_congr rfl
  intro z _
  rw [map_smul, Pi.smul_apply, smul_eq_mul]
  change f z * kernel π P D (fill a D z) y = _
  rw [hM, mul_left_comm, ← prod_coe_sort D (fun i => (M i (y i) (fill a D z i) : F))]
  simp only [fill, dite_eq_left (Subtype.property _)]

#check axis_single
#print axioms axis_single
#check act_pure
#print axioms act_pure
#check recover
#print axioms recover
end SliceCore.Block.AxisMaps
