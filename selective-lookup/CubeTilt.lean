module

public import Restrict
public import SelectiveLookup

/-!
# Cubes of address assignments and the tilt bound

* Part A: the correlation of a circuit is at most the average of its
  conditional correlations over a partition of the assignments into cubes
  (`corr_le_expect_cubeCorr`), also with auxiliary randomness and an
  exceptional set (`corr_le_bad_add`).
* Part B: on a cube the conditional correlation is a sum over the free rows
  against the product of the row laws (`cubeCorr_eq_rows`), and the row law in
  terms of the exposure counts (`rowLaw_eq_of_agrees`).
* Part C: the upper estimate for a pooled row law that is pointwise close to
  uniform (`tilt_bound`), from `partitionCorrelation_le_budget`.
-/

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped Classical BigOperators

noncomputable section

variable {b B d : ℕ}

/-! ## Part A -/

theorem abs_tableSign (c : Bool) : |tableSign c| = 1 := by cases c <;> simp [tableSign]

theorem abs_lookupTerm (C : Circuit b B d) (Y : Word b → Bool) (X : Addr b B) :
    |tableSign (C.eval (Y, X)) * ∏ i, tableSign (Y (X i))| = 1 := by
  rw [abs_mul, abs_prod]
  simp [abs_tableSign]

theorem sameOff_refl (F : Finset (Fin B × Fin b)) (X : Addr b B) : SameOff F X X :=
  fun _ _ _ => rfl

theorem mem_cubeOf {F : Finset (Fin B × Fin b)} {X X' : Addr b B} :
    X' ∈ cubeOf F X ↔ SameOff F X X' := by
  simp [cubeOf]

theorem self_mem_cubeOf (F : Finset (Fin B × Fin b)) (X : Addr b B) : X ∈ cubeOf F X :=
  mem_cubeOf.mpr (sameOff_refl F X)

theorem cubeOf_nonempty (F : Finset (Fin B × Fin b)) (X : Addr b B) : (cubeOf F X).Nonempty :=
  ⟨X, self_mem_cubeOf F X⟩

/-- **A1.** -/
theorem cubeCorr_nonneg (C : Circuit b B d) (F : Finset (Fin B × Fin b)) (X : Addr b B) :
    0 ≤ cubeCorr C F X :=
  expect_nonneg fun _ _ => abs_nonneg _

/-- **A1.** -/
theorem cubeCorr_le_one (C : Circuit b B d) (F : Finset (Fin B × Fin b)) (X : Addr b B) :
    cubeCorr C F X ≤ 1 := by
  unfold cubeCorr
  refine expect_le univ_nonempty fun Y _ => ?_
  refine (abs_expect_le _ _).trans (expect_le (cubeOf_nonempty F X) fun X' _ => ?_)
  exact (abs_lookupTerm C Y X').le

/-- A uniform average is the average of the averages over the classes of a
partition. -/
theorem expect_classes {α : Type*} [Fintype α] (c : α → Finset α) (hself : ∀ x, x ∈ c x)
    (hcl : ∀ x y, y ∈ c x → c y = c x) (f : α → ℝ) :
    (𝔼 x, f x) = 𝔼 x, 𝔼 y ∈ c x, f y := by
  have hsym : ∀ x y, y ∈ c x → x ∈ c y := fun x y h => by
    rw [hcl x y h]
    exact hself x
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  congr 1
  calc
    ∑ x, f x = ∑ y, ∑ x, if y ∈ c x then f y / ((c x).card : ℝ) else 0 := by
      refine sum_congr rfl fun y _ => ?_
      have h (x : α) : (if y ∈ c x then f y / ((c x).card : ℝ) else 0) =
          if x ∈ c y then f y / ((c y).card : ℝ) else 0 := by
        by_cases hy : y ∈ c x
        · rw [hcl x y hy]
          simp only [hy, hself x, ↓reduceIte]
        · have hx : x ∉ c y := fun hx => hy (hsym y x hx)
          simp only [hy, hx, ↓reduceIte]
      simp only [h]
      rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
      have hne : ((c y).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr ⟨y, hself y⟩).ne'
      field_simp
    _ = ∑ x, ∑ y, if y ∈ c x then f y / ((c x).card : ℝ) else 0 := sum_comm
    _ = ∑ x, 𝔼 y ∈ c x, f y := by
      refine sum_congr rfl fun x _ => ?_
      rw [sum_ite_mem, univ_inter, expect_eq_sum_div_card, sum_div]

theorem cubeOf_class {free : Addr b B → Finset (Fin B × Fin b)} (hfree : FreeConsistent free)
    (X X' : Addr b B) (h : X' ∈ cubeOf (free X) X) :
    cubeOf (free X') X' = cubeOf (free X) X := by
  rw [mem_cubeOf] at h
  rw [hfree X X' h]
  ext Z
  simp only [mem_cubeOf]
  exact ⟨fun hz i j hij => (hz i j hij).trans (h i j hij),
    fun hz i j hij => (hz i j hij).trans (h i j hij).symm⟩

/-- **A2.** The correlation is at most the average conditional correlation
over the cubes of a consistent rule. -/
theorem corr_le_expect_cubeCorr (C : Circuit b B d)
    (free : Addr b B → Finset (Fin B × Fin b)) (hfree : FreeConsistent free) :
    C.corr ≤ Finset.expect Finset.univ fun X : Addr b B => cubeCorr C (free X) X := by
  have key (Y : Word b → Bool) :
      (𝔼 X : Addr b B, tableSign (C.eval (Y, X)) * ∏ i, tableSign (Y (X i))) =
        𝔼 X : Addr b B, 𝔼 X' ∈ cubeOf (free X) X,
          tableSign (C.eval (Y, X')) * ∏ i, tableSign (Y (X' i)) :=
    expect_classes (fun X => cubeOf (free X) X) (fun X => self_mem_cubeOf _ X)
      (cubeOf_class hfree) _
  have h : (𝔼 x : LookupInput b B, tableSign (C.eval x) * ∏ i, tableSign (x.1 (x.2 i))) =
      𝔼 X : Addr b B, 𝔼 Y : Word b → Bool, 𝔼 X' ∈ cubeOf (free X) X,
        tableSign (C.eval (Y, X')) * ∏ i, tableSign (Y (X' i)) := by
    rw [← univ_product_univ, expect_product]
    exact (expect_congr rfl fun Y _ => key Y).trans (expect_comm _ _ _)
  unfold Circuit.corr cubeCorr
  rw [h]
  exact (abs_expect_le _ _).trans (expect_le_expect fun X _ => abs_expect_le _ _)

/-- **A3.** With auxiliary randomness `Ω` and an exceptional set `Bad`. -/
theorem corr_le_bad_add (C : Circuit b B d) {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (free : Ω → Addr b B → Finset (Fin B × Fin b)) (hfree : ∀ ω, FreeConsistent (free ω))
    (Bad : Finset (Ω × Addr b B)) {τ : ℝ} (hτ : 0 ≤ τ)
    (hgood : ∀ ω X, (ω, X) ∉ Bad → cubeCorr C (free ω X) X ≤ τ) :
    C.corr ≤ (Bad.card : ℝ) / (Fintype.card Ω * Fintype.card (Addr b B)) + τ := by
  have hpt (z : Ω × Addr b B) :
      cubeCorr C (free z.1 z.2) z.2 ≤ (if z ∈ Bad then 1 else 0) + τ := by
    by_cases hz : z ∈ Bad
    · simp only [hz, ↓reduceIte]
      linarith [cubeCorr_le_one C (free z.1 z.2) z.2]
    · simp only [hz, ↓reduceIte, zero_add]
      exact hgood z.1 z.2 hz
  have h2 : C.corr ≤ 𝔼 ω : Ω, 𝔼 X : Addr b B, cubeCorr C (free ω X) X :=
    le_expect univ_nonempty fun ω _ => corr_le_expect_cubeCorr C (free ω) (hfree ω)
  have h3 : (𝔼 ω : Ω, 𝔼 X : Addr b B, cubeCorr C (free ω X) X) =
      𝔼 z : Ω × Addr b B, cubeCorr C (free z.1 z.2) z.2 := by
    rw [← univ_product_univ, expect_product]
  have hΩ : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hA : (Fintype.card (Addr b B) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h4 : (𝔼 z : Ω × Addr b B, ((if z ∈ Bad then (1 : ℝ) else 0) + τ)) =
      (Bad.card : ℝ) / (Fintype.card Ω * Fintype.card (Addr b B)) + τ := by
    rw [Fintype.expect_eq_sum_div_card, sum_add_distrib, sum_boole, sum_const, card_univ,
      Fintype.card_prod, nsmul_eq_mul, filter_mem_eq_inter, univ_inter]
    push_cast
    field_simp
  calc
    C.corr ≤ _ := h2
    _ = _ := h3
    _ ≤ 𝔼 z : Ω × Addr b B, ((if z ∈ Bad then (1 : ℝ) else 0) + τ) :=
      expect_le_expect fun z _ => hpt z
    _ = _ := h4

/-! ## Part B -/

/-- **B1.** -/
theorem rowLaw_nonneg (F : Finset (Fin B × Fin b)) (X : Addr b B) (i : Fin B) (a : Word b) :
    0 ≤ rowLaw F X i a := by
  unfold rowLaw
  split_ifs <;> positivity

/-- The words agreeing with `c` outside `S`. -/
theorem card_agreeOff (S : Finset (Fin b)) (c : Word b) :
    (univ.filter fun a : Word b => ∀ j, j ∉ S → a j = c j).card = 2 ^ S.card := by
  have h : (univ.filter fun a : Word b => ∀ j, j ∉ S → a j = c j) =
      Fintype.piFinset (fun j => if j ∈ S then (univ : Finset Bool) else {c j}) := by
    ext a
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' fun j => ?_
    by_cases h : j ∈ S <;> simp [h]
  have h' (j : Fin b) : (if j ∈ S then (univ : Finset Bool) else {c j}).card =
      if j ∈ S then 2 else 1 := by
    by_cases h : j ∈ S <;> simp [h]
  rw [h, Fintype.card_piFinset]
  simp only [h']
  rw [prod_ite, prod_const_one, mul_one, prod_const, filter_mem_eq_inter, univ_inter]

/-- **B1.** -/
theorem rowLaw_sum (F : Finset (Fin B × Fin b)) (X : Addr b B) (i : Fin B) :
    ∑ a, rowLaw F X i a = 1 := by
  unfold rowLaw
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have h := card_agreeOff (univ.filter fun j => (i, j) ∈ F) (X i)
  simp only [mem_filter, mem_univ, true_and] at h
  rw [h]
  push_cast
  exact mul_inv_cancel₀ (by positivity)

/-- **B3.** The row law in terms of the exposure count of the row. -/
theorem rowLaw_eq_of_agrees (F : Finset (Fin B × Fin b)) (X : Addr b B) (π : PA b B)
    (i : Fin B) (hF : ∀ j, (i, j) ∈ F ↔ π i j = none) (hX : PA.Agrees π X) (a : Word b) :
    rowLaw F X i a = if π.RowAgrees i a then ((2 : ℝ) ^ (b - π.rowCount i))⁻¹ else 0 := by
  have hcond : (∀ j, (i, j) ∉ F → a j = X i j) ↔ π.RowAgrees i a := by
    constructor
    · intro h j v hv
      have hj : (i, j) ∉ F := by
        rw [hF, hv]
        simp
      rw [h j hj, hX i j v hv]
    · intro h j hj
      rw [hF] at hj
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hj
      rw [h j v hv, hX i j v hv]
  have hcard : (univ.filter fun j => (i, j) ∈ F).card = b - π.rowCount i := by
    have h : (univ.filter fun j => (i, j) ∈ F) = (univ.filter fun j => (π i j).isSome)ᶜ := by
      ext j
      simp [hF]
    unfold PA.rowCount
    rw [h, card_compl, Fintype.card_fin]
  unfold rowLaw
  simp only [hcond, hcard]

/-- A product law that is constant on a set and vanishes off it. -/
theorem sum_drawMass_of_support {I A : Type*} [Fintype I] [Fintype A] (p : I → A → ℝ)
    (S : Finset (I → A)) (c : ℝ) (h1 : ∀ x ∈ S, drawMass p x = c)
    (h0 : ∀ x, x ∉ S → drawMass p x = 0) (u v : (I → A) → ℝ) :
    (∑ x : I → A, (drawMass p x * u x) * v x) = c * ∑ x ∈ S, u x * v x := by
  rw [mul_sum]
  refine (sum_subset (subset_univ S) fun x _ hx => ?_).symm.trans (sum_congr rfl fun x hx => ?_)
  · rw [h0 x hx]
    ring
  · rw [h1 x hx]
    ring

theorem card_mul_of_drawMass_support {I A : Type*} [Fintype I] [Fintype A] (p : I → A → ℝ)
    (hs : ∀ i, ∑ a, p i a = 1) (S : Finset (I → A)) (c : ℝ) (h1 : ∀ x ∈ S, drawMass p x = c)
    (h0 : ∀ x, x ∉ S → drawMass p x = 0) : (S.card : ℝ) * c = 1 := by
  have h := sum_drawMass_of_support p S c h1 h0 (fun _ => 1) (fun _ => 1)
  simp only [mul_one, sum_const, nsmul_eq_mul] at h
  rw [drawMass_sum p hs] at h
  linarith

/-- The table-averaged absolute correlation of a table-dependent prediction
`t` against the parity of the looked-up bits, for independent rows with laws
`p`. This is the left side of `partitionCorrelation_le_budget` and of
`tilt_bound` with `t g x = predict (owner g x) x`, with the same instances. -/
def rowCorr {I A : Type*} [Fintype I] [Fintype A] (p : I → A → ℝ)
    (t : (A → Bool) → (I → A) → Bool) : ℝ :=
  𝔼 g, |∑ x : I → A, (drawMass p x * tableSign (t g x)) * ∏ i, tableSign (g (x i))|

/-- **B2.** The conditional correlation on a cube as a sum over the free rows
against the product of the row laws, in the form used by `tilt_bound`. -/
theorem cubeCorr_eq_rowCorr (C : Circuit b B d) (F : Finset (Fin B × Fin b)) (X : Addr b B) :
    cubeCorr C F X = rowCorr (fun i : {i // i ∈ freeRows F} => rowLaw F X i.1)
      (fun g x => C.eval (g, cubeProj F X x)) := by
  obtain ⟨S, hS⟩ : ∃ S : Finset ({i // i ∈ freeRows F} → Word b), ∀ x, x ∈ S ↔
      ∀ (i : {i // i ∈ freeRows F}) (j : Fin b), (i.1, j) ∉ F → x i j = X i.1 j :=
    ⟨univ.filter fun x => ∀ (i : {i // i ∈ freeRows F}) (j : Fin b),
      (i.1, j) ∉ F → x i j = X i.1 j, fun x => by simp⟩
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = ∏ i : {i // i ∈ freeRows F},
      ((2 : ℝ) ^ (univ.filter fun j => (i.1, j) ∈ F).card)⁻¹ := ⟨_, rfl⟩
  have hmass1 : ∀ x ∈ S,
      drawMass (fun i : {i // i ∈ freeRows F} => rowLaw F X i.1) x = c := by
    intro x hx
    simp only [drawMass]
    rw [hcdef]
    refine prod_congr rfl fun i _ => ?_
    unfold rowLaw
    exact ite_eq_left_of_eq_true _ _ (eq_true ((hS x).mp hx i))
  have hmass0 : ∀ x, x ∉ S →
      drawMass (fun i : {i // i ∈ freeRows F} => rowLaw F X i.1) x = 0 := by
    intro x hx
    rw [hS] at hx
    push Not at hx
    obtain ⟨i, j, hij, hne⟩ := hx
    simp only [drawMass]
    refine prod_eq_zero (mem_univ i) ?_
    unfold rowLaw
    exact ite_eq_right_of_eq_false _ _ (eq_false fun h => hne (h j hij))
  have hproj (x : {i // i ∈ freeRows F} → Word b) : cubeProj F X x ∈ cubeOf F X := by
    rw [mem_cubeOf]
    intro i j hij
    simp [cubeProj, hij]
  have hres : ∀ X' ∈ cubeOf F X, (fun i : {i // i ∈ freeRows F} => X' i.1) ∈ S := by
    intro X' h
    rw [mem_cubeOf] at h
    rw [hS]
    exact fun i j hij => h i.1 j hij
  have hleft : ∀ x ∈ S, (fun i : {i // i ∈ freeRows F} => cubeProj F X x i.1) = x := by
    intro x hx
    rw [hS] at hx
    funext i j
    by_cases hij : (i.1, j) ∈ F
    · simp [cubeProj, hij]
    · simp [cubeProj, hij, hx i j hij]
  have hright : ∀ X' ∈ cubeOf F X,
      cubeProj F X (fun i : {i // i ∈ freeRows F} => X' i.1) = X' := by
    intro X' h
    rw [mem_cubeOf] at h
    funext i j
    by_cases hij : (i, j) ∈ F
    · have hi : i ∈ freeRows F := mem_image.mpr ⟨(i, j), hij, rfl⟩
      simp [cubeProj, hi, hij]
    · simp [cubeProj, hij, h i j hij]
  have hrow : ∀ x ∈ S, ∀ i : {i // i ∈ freeRows F}, cubeProj F X x i.1 = x i :=
    fun x hx i => congrFun (hleft x hx) i
  have hpin (x : {i // i ∈ freeRows F} → Word b) (i : Fin B) (hi : i ∉ freeRows F) :
      cubeProj F X x i = X i := by
    funext j
    simp [cubeProj, hi]
  have hcard : c = ((cubeOf F X).card : ℝ)⁻¹ := by
    have h1 : S.card = (cubeOf F X).card :=
      card_nbij' (fun x => cubeProj F X x) (fun X' i => X' i.1) (fun x _ => hproj x) hres
        hleft hright
    have h2 := card_mul_of_drawMass_support
      (fun i : {i // i ∈ freeRows F} => rowLaw F X i.1) (fun i => rowLaw_sum F X i.1) S c
      hmass1 hmass0
    rw [h1] at h2
    exact eq_inv_of_mul_eq_one_right h2
  unfold cubeCorr rowCorr
  refine expect_congr (by ext; simp) fun g _ => ?_
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = ∏ i ∈ (freeRows F)ᶜ, tableSign (g (X i)) := ⟨_, rfl⟩
  have hσ : |σ| = 1 := by
    rw [hσdef, abs_prod]
    simp [abs_tableSign]
  have hL : (𝔼 X' ∈ cubeOf F X, tableSign (C.eval (g, X')) * ∏ i, tableSign (g (X' i))) =
      ((cubeOf F X).card : ℝ)⁻¹ * (σ * ∑ x ∈ S, tableSign (C.eval (g, cubeProj F X x)) *
        ∏ i : {i // i ∈ freeRows F}, tableSign (g (x i))) := by
    rw [expect_eq_sum_div_card, div_eq_inv_mul]
    congr 1
    rw [mul_sum]
    refine (sum_nbij' (fun x => cubeProj F X x) (fun X' i => X' i.1) (fun x _ => hproj x) hres
      hleft hright ?_).symm
    intro x hx
    have hprod : ∏ i, tableSign (g (cubeProj F X x i)) =
        (∏ i : {i // i ∈ freeRows F}, tableSign (g (x i))) * σ := by
      rw [← prod_mul_prod_compl (freeRows F), hσdef]
      congr 1
      · rw [← prod_coe_sort]
        exact prod_congr rfl fun i _ => by rw [hrow x hx i]
      · exact prod_congr rfl fun i hi => by rw [hpin x i (mem_compl.mp hi)]
    rw [hprod]
    ring
  rw [hL, sum_drawMass_of_support _ S c hmass1 hmass0
    (fun x => tableSign (C.eval (g, cubeProj F X x)))
    (fun x => ∏ i : {i // i ∈ freeRows F}, tableSign (g (x i))),
    ← hcard, mul_left_comm, abs_mul, hσ, one_mul]

/-- **B2**, written out. The sums are over the same sets as in
`cubeCorr_eq_rowCorr`; only the decidability instances inside the `Fintype`
instances of the function types may differ. -/
theorem cubeCorr_eq_rows (C : Circuit b B d) (F : Finset (Fin B × Fin b)) (X : Addr b B) :
    cubeCorr C F X = Finset.expect Finset.univ fun g : Word b → Bool =>
      |∑ x : {i // i ∈ freeRows F} → Word b,
        (drawMass (fun i : {i // i ∈ freeRows F} => rowLaw F X i.1) x *
          tableSign (C.eval (g, cubeProj F X x))) *
        ∏ i : {i // i ∈ freeRows F}, tableSign (g (x i))| := by
  rw [cubeCorr_eq_rowCorr]
  unfold rowCorr
  exact expect_congr (by ext; simp) fun g _ =>
    congrArg abs (sum_congr (by ext; simp) fun x _ => rfl)

/-! ## Part C -/

theorem log_cosh_le (L : ℝ) :
    Real.log (Real.cosh L) ≤ L - Real.log 2 + Real.exp (-2 * L) := by
  have h1 : Real.cosh L = Real.exp L * (1 + Real.exp (-2 * L)) / 2 := by
    rw [Real.cosh_eq, mul_add, mul_one, ← Real.exp_add]
    ring_nf
  rw [h1, Real.log_div (by positivity) (by norm_num),
    Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
  have := Real.log_le_sub_one_of_pos (show 0 < 1 + Real.exp (-2 * L) by positivity)
  linarith

/-- **Part C.** The tilt bound for a pooled row law pointwise close to uniform. -/
theorem tilt_bound {I A P : Type*} [Fintype I] [Fintype A] [Fintype P] [Nonempty I] [Nonempty A]
    (p : I → A → ℝ) (hp : ∀ i a, 0 ≤ p i a)
    (domain : P → Set (I → A)) (predict : P → (I → A) → Bool)
    (selected : (A → Bool) → Finset P) (owner : (A → Bool) → (I → A) → P)
    (hmem : ∀ g x, owner g x ∈ selected g)
    (hpart : ∀ g j, j ∈ selected g → ∀ x, x ∈ domain j ↔ owner g x = j)
    {K : ℕ} (hK : ∀ g, (selected g).card ≤ K)
    {lam m δ D : ℝ} (hlam : 0 < lam) (hm0 : 0 < m) (hm1 : m ≤ 1) (hδ : 0 ≤ δ) (hD0 : 0 ≤ D)
    (hpool : ∀ a, ∑ i, p i a ≤ (1 + δ) * Fintype.card I / Fintype.card A)
    (hD : D ≤ Fintype.card A * (Real.log 2 - Real.exp (-2 * lam) - lam * (1 + δ - m)))
    (hθ : 4 ≤ lam * m * Fintype.card A / Fintype.card I)
    (hP : (Fintype.card P : ℝ) ≤ Real.exp D) :
    (𝔼 g, |∑ x : I → A, (drawMass p x * tableSign (predict (owner g x) x)) *
      ∏ i, tableSign (g (x i))|) ≤
      (K : ℝ) * m ^ Fintype.card I *
        Real.exp (2 * (Fintype.card I : ℝ) ^ 2 * Real.log 2 / (lam * m * Fintype.card A) *
          (1 + 2 / (lam * m))) := by
  have hk0' : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hM0' : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  set k : ℝ := (Fintype.card I : ℝ) with hk
  set M : ℝ := (Fintype.card A : ℝ) with hM
  have hc0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c : ℝ := Real.log 2 with hc
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = lam * m * M / k := ⟨_, rfl⟩
  have hθ4 : 4 ≤ θ := hθdef ▸ hθ
  have hθ0 : 0 < θ := by linarith
  -- the even exponent
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌊θ / 2⌋₊ := ⟨_, rfl⟩
  have hn1 : (n : ℝ) ≤ θ / 2 := hn ▸ Nat.floor_le (by positivity)
  have hn2 : θ / 2 < n + 1 := hn ▸ Nat.lt_floor_add_one _
  have hnpos : 0 < n := by
    have : (0 : ℝ) < n := by linarith
    exact_mod_cast this
  have hq : 0 < 2 * n := by omega
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ((2 * n : ℕ) : ℝ) := ⟨_, rfl⟩
  have hQ' : Q = 2 * (n : ℝ) := by rw [hQ]; push_cast; ring
  have hQθ : Q ≤ θ := by linarith
  have hQlow : θ - 2 ≤ Q := by linarith
  -- the tilt
  have hv0 (a : A) : 0 ≤ θ * ∑ i, p i a / m :=
    mul_nonneg hθ0.le (sum_nonneg fun i _ => div_nonneg (hp i a) hm0.le)
  have hvle (a : A) : θ * ∑ i, p i a / m ≤ lam * (1 + δ) := by
    rw [← sum_div]
    have h1 : (∑ i, p i a) / m ≤ (1 + δ) * k / M / m :=
      div_le_div_of_nonneg_right (hpool a) hm0.le
    calc
      θ * ((∑ i, p i a) / m) ≤ θ * ((1 + δ) * k / M / m) :=
        mul_le_mul_of_nonneg_left h1 hθ0.le
      _ = lam * (1 + δ) := by
        rw [hθdef]
        field_simp
  have hLC (a : A) : Real.log (Real.cosh (θ * ∑ i, p i a / m)) ≤
      lam * (1 + δ) - c + Real.exp (-2 * lam) := by
    have hL0 : 0 ≤ lam * (1 + δ) := by positivity
    have h1 : Real.cosh (θ * ∑ i, p i a / m) ≤ Real.cosh (lam * (1 + δ)) :=
      Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg (hv0 a), abs_of_nonneg hL0]; exact hvle a)
    have h2 := Real.log_le_log (Real.cosh_pos _) h1
    have h3 := log_cosh_le (lam * (1 + δ))
    have h4 : Real.exp (-2 * (lam * (1 + δ))) ≤ Real.exp (-2 * lam) :=
      Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hlam.le hδ])
    linarith
  have hD' : (∑ a, Real.log (Real.cosh (θ * ∑ i, p i a / m))) ≤ θ * k - D := by
    calc
      _ ≤ ∑ _a : A, (lam * (1 + δ) - c + Real.exp (-2 * lam)) := sum_le_sum fun a _ => hLC a
      _ = M * (lam * (1 + δ) - c + Real.exp (-2 * lam)) := by
        rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ θ * k - D := by
        have h : θ * k = lam * m * M := by
          rw [hθdef]
          field_simp
        rw [h]
        linarith
  have main := partitionCorrelation_le_budget p hp domain predict selected owner hmem hpart hK
    hq (even_two_mul n) (fun _ => m) (fun _ => hm0) (fun a => θ * ∑ i, p i a / m)
    (hQ ▸ hQθ) (fun _ => rfl) hD'
  beta_reduce at main
  refine main.trans ?_
  rw [mul_assoc (K : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← hQ]
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 2 * k ^ 2 * c / (lam * m * M) * (1 + 2 / (lam * m)) :=
    ⟨_, rfl⟩
  rw [← hE]
  -- the exponent
  have hE' : E = 2 * k * c / θ + 4 * M * c / θ ^ 2 := by
    rw [hE, hθdef]
    field_simp
    ring
  have hDM : D ≤ M * c := by
    have h1 : 0 ≤ M * Real.exp (-2 * lam) := by positivity
    have h2 : 0 ≤ M * (lam * (1 + δ - m)) :=
      mul_nonneg hM0'.le (mul_nonneg hlam.le (by linarith))
    linarith
  have hexp : D + k * c + -Q * D / θ ≤ Q * E := by
    obtain ⟨u, hu⟩ : ∃ u : ℝ, u = Q / θ := ⟨_, rfl⟩
    have hu1 : 1 / 2 ≤ u := by
      rw [hu, le_div_iff₀ hθ0]
      linarith
    have hu2 : 1 - u ≤ 2 / θ := by
      rw [hu, le_div_iff₀ hθ0]
      have : (1 - Q / θ) * θ = θ - Q := by field_simp
      rw [this]
      linarith
    obtain ⟨w, hw⟩ : ∃ w : ℝ, w = 4 * M * c / θ := ⟨_, rfl⟩
    have hw0 : 0 ≤ w := by rw [hw]; positivity
    have e1 : -Q * D / θ = -(u * D) := by rw [hu]; ring
    have e2 : Q * E = u * (2 * k * c) + u * w := by rw [hE', hu, hw]; ring
    have a1 : k * c ≤ u * (2 * k * c) := by
      have : 0 ≤ 2 * k * c := by positivity
      have h : 1 / 2 * (2 * k * c) ≤ u * (2 * k * c) := mul_le_mul_of_nonneg_right hu1 this
      linarith
    have a2 : D * (1 - u) ≤ D * (2 / θ) := mul_le_mul_of_nonneg_left hu2 hD0
    have a3 : D * (2 / θ) ≤ M * c * (2 / θ) := mul_le_mul_of_nonneg_right hDM (by positivity)
    have a4 : M * c * (2 / θ) = 1 / 2 * w := by rw [hw]; ring
    have a5 : 1 / 2 * w ≤ u * w := mul_le_mul_of_nonneg_right hu1 hw0
    rw [e1, e2]
    linarith
  -- the root
  have hZ0 : 0 ≤ m ^ Fintype.card I * Real.exp E := by positivity
  have hA0 : 0 ≤ (m ^ Fintype.card I) ^ (2 * n) := by positivity
  have hX : (Fintype.card P : ℝ) * ((∏ _i : I, m ^ (2 * n)) * 2 ^ Fintype.card I *
      Real.exp (-Q * D / θ)) ≤ (m ^ Fintype.card I * Real.exp E) ^ (2 * n) := by
    have e1 : (∏ _i : I, m ^ (2 * n)) = (m ^ Fintype.card I) ^ (2 * n) := by
      rw [prod_const, card_univ, ← pow_mul, ← pow_mul, mul_comm]
    have e2 : (2 : ℝ) ^ Fintype.card I = Real.exp (k * c) := by
      rw [hk, hc, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have e3 : (m ^ Fintype.card I * Real.exp E) ^ (2 * n) =
        (m ^ Fintype.card I) ^ (2 * n) * Real.exp (Q * E) := by
      rw [mul_pow, hQ, Real.exp_nat_mul]
    rw [e1, e2, e3]
    calc
      _ ≤ Real.exp D * ((m ^ Fintype.card I) ^ (2 * n) * Real.exp (k * c) *
          Real.exp (-Q * D / θ)) := mul_le_mul_of_nonneg_right hP (by positivity)
      _ = (m ^ Fintype.card I) ^ (2 * n) * Real.exp (D + k * c + -Q * D / θ) := by
        rw [Real.exp_add, Real.exp_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hA0
  have hX0 : 0 ≤ (Fintype.card P : ℝ) * ((∏ _i : I, m ^ (2 * n)) * 2 ^ Fintype.card I *
      Real.exp (-Q * D / θ)) := by positivity
  calc
    _ ≤ ((m ^ Fintype.card I * Real.exp E) ^ (2 * n)) ^ (1 / Q) :=
      Real.rpow_le_rpow hX0 hX (by rw [hQ]; positivity)
    _ = _ := by
      rw [one_div, hQ]
      exact Real.pow_rpow_inv_natCast hZ0 (by omega)

/-- `tilt_bound` for `rowCorr`. -/
theorem tilt_bound_rowCorr {I A P : Type*} [Fintype I] [Fintype A] [Fintype P] [Nonempty I]
    [Nonempty A] (p : I → A → ℝ) (hp : ∀ i a, 0 ≤ p i a)
    (domain : P → Set (I → A)) (predict : P → (I → A) → Bool)
    (selected : (A → Bool) → Finset P) (owner : (A → Bool) → (I → A) → P)
    (hmem : ∀ g x, owner g x ∈ selected g)
    (hpart : ∀ g j, j ∈ selected g → ∀ x, x ∈ domain j ↔ owner g x = j)
    {K : ℕ} (hK : ∀ g, (selected g).card ≤ K)
    {lam m δ D : ℝ} (hlam : 0 < lam) (hm0 : 0 < m) (hm1 : m ≤ 1) (hδ : 0 ≤ δ) (hD0 : 0 ≤ D)
    (hpool : ∀ a, ∑ i, p i a ≤ (1 + δ) * Fintype.card I / Fintype.card A)
    (hD : D ≤ Fintype.card A * (Real.log 2 - Real.exp (-2 * lam) - lam * (1 + δ - m)))
    (hθ : 4 ≤ lam * m * Fintype.card A / Fintype.card I)
    (hP : (Fintype.card P : ℝ) ≤ Real.exp D) :
    rowCorr p (fun g x => predict (owner g x) x) ≤
      (K : ℝ) * m ^ Fintype.card I *
        Real.exp (2 * (Fintype.card I : ℝ) ^ 2 * Real.log 2 / (lam * m * Fintype.card A) *
          (1 + 2 / (lam * m))) :=
  tilt_bound p hp domain predict selected owner hmem hpart hK hlam hm0 hm1 hδ hD0 hpool hD hθ hP

end

end SelectiveLookup
