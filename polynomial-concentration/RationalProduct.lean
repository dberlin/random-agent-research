module

public import RationalFair
public import RationalMoment
public import SignedPairing

@[expose] public section
noncomputable section
namespace RationalProduct
open Finset Function JumpCharge RationalWalsh RationalDraw SignedPairing

variable {I E : Type*} [DecidableEq I] [Fintype I] {X : I → Type*} [∀ i, Fintype (X i)]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p : Law X}
  {d : ℕ} {C : ℝ}

/-- Fractional Fourier bound on any finite product. `a S` is the orthogonal
component, specified by the usual support, centering and reconstruction laws.
The numerator is `q • g`; the common-zero extension is zero. -/
theorem fractional_product {g : (∀ i, X i) → E} {a : Finset I → (∀ i, X i) → E}
    (ha : ∀ S, p.Component S (a S)) (hs : ∀ x, ∑ S, a S x = g x)
    {q : (∀ i, X i) → ℝ} (hq : Degree d q) (hp : ∀ x, 0 ≤ q x)
    (hg : Degree d (fun x => q x • g x)) (hz : ∀ x, q x = 0 → g x = 0)
    (hb : ∀ x, ‖g x‖ ^ 2 ≤ C) :
    (∑ S, Real.sqrt S.card * p.mean (fun x => ‖a S x‖ ^ 2)) ≤ 4 * Real.sqrt 3 * (C * d) := by
  have he (x y : ∀ i, X i) : (∑ T, Real.sqrt T.card *
      ‖RationalWalsh.coeff (fun z => g (draw x y z)) T‖ ^ 2) ≤ 2 * Real.sqrt 3 * (C * d) := by
    let v (i : I) (b : Bool) := if b then y i else x i
    exact fair (hq.comp v) (fun _ => hp _) (g := fun z => g (draw x y z)) (hg.comp v)
      (fun _ => hz _) (fun _ => hb _)
  have hd := (Law.comparison ha hs).trans
    (p.mean_mono fun x => (p.mean_mono (he x)).trans_eq (p.mean_const _))
  rw [p.mean_const] at hd
  linarith only [hd]

variable {r : ℝ}

def ternary (I : Type*) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) : Law (fun _ : I => Option Bool) where
  w _ := weight r
  nonneg _ s := by cases s <;> simp only [weight]; exact hr; linarith
  total _ := by simp only [Fintype.sum_option, Fintype.sum_bool, weight]; ring

private theorem piece (r : ℝ) (S : Finset I) (f : Test I) (i : I) :
    proj r S f = step r S i (part r (univ.erase i) S f) := by
  unfold proj part
  conv_lhs => rw [← insert_erase (mem_univ i), noncommProd_insert_of_notMem _ _ _ _
    (notMem_erase _ _)]
  rfl

private theorem component (hr : 0 ≤ r) (hr' : r ≤ 1) (S : Finset I) (f : Test I) :
    (ternary I hr hr').Component S (proj r S f) := by
  constructor
  · have inv (i : I) (hi : i ∉ S) (x : State I) (s : Option Bool) :
        proj r S f (update x i s) = proj r S f x := by
      rw [piece r S f i]
      simp only [step, ite_eq_right hi, avg, update_idem]
    have aux (H : Finset I) : ∀ x y : State I, (∀ j ∈ S, x j = y j) →
        (∀ j ∉ H, x j = y j) → proj r S f x = proj r S f y := by
      induction H using Finset.induction_on with
      | empty =>
        intro x y _ h
        rw [show x = y from funext fun i => h i (notMem_empty _)]
      | insert i H _ ih =>
        intro x y hs ht
        have he : proj r S f x = proj r S f (update x i (y i)) := by
          by_cases hi : i ∈ S
          · rw [← hs i hi, update_eq_self]
          · exact (inv i hi _ _).symm
        rw [he]
        apply ih
        · intro j hj
          by_cases h : j = i
          · subst j; rw [update_self]
          · rw [update_of_ne h, hs j hj]
        · intro j hj
          by_cases h : j = i
          · subst j; rw [update_self]
          · rw [update_of_ne h, ht j (by simp [h, hj])]
    exact fun x y h => aux univ x y h (by simp)
  · intro i hi x
    rw [piece r S f i]
    change (∑ s, weight r s * step r S i (part r (univ.erase i) S f) (update x i s)) = 0
    have h : (∑ s, weight r s) = 1 := (ternary I hr hr').total i
    simp only [step, ite_eq_left hi, Pi.sub_apply, avg, update_idem, mul_sub, sum_sub_distrib,
      ← sum_mul, h, one_mul, sub_self]

private theorem simple {g : Test I} {q : Test I} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hq : Degree d q) (hp : ∀ x, 0 ≤ q x) (hg : Degree d (fun x => q x * g x))
    (hz : ∀ x, q x = 0 → g x = 0) (hb : ∀ x, g x ^ 2 ≤ C) :
    fractional r g ≤ 4 * Real.sqrt 3 * (C * d) := by
  have hs (x) : ∑ S, proj r S g x = g x := by
    rw [← Finset.sum_apply (M := fun _ : State I => ℝ), reconstruction]
  have he := fractional_product (fun S => component hr hr' S g) hs hq hp hg hz
    (C := C) (fun x => by simpa using hb x)
  simp only [Real.norm_eq_abs, sq_abs] at he
  simp only [sq] at he
  exact he

theorem scalar {g : Test I} {q : Test I} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hq : Degree d q) (hp : ∀ x, 0 ≤ q x) (hg : Degree d (fun x => q x * g x))
    (hz : ∀ x, q x = 0 → g x = 0) (hb : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    fractional r g ≤ 16 * d := by
  have he := simple hr hr' hq hp hg hz (C := 1) fun x => by nlinarith [(hb x).1, (hb x).2]
  have hs : Real.sqrt 3 ≤ 4 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  exact he.trans (by nlinarith [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) d)])

variable {J : Type*} [Fintype J]

omit [Fintype J] in
private theorem coord {A : Type*} (s : Finset A) (f : A → EuclideanSpace ℝ J) (j : J) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j :=
  map_sum (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : J => ℝ) j) f s

private def bundle (b : J → Test I) (x : State I) : EuclideanSpace ℝ J :=
  WithLp.toLp 2 (fun j => b j x)

omit [DecidableEq I] [Fintype I] in
private theorem bundle_degree {b : J → Test I} (h : ∀ j, Degree d (b j)) : Degree d (bundle b) := by
  classical
  have he : bundle b = (fun x => ∑ j, b j x • (EuclideanSpace.single j 1 : EuclideanSpace ℝ J)) := by
    funext x
    ext j
    rw [coord]; simp [bundle]
  rw [he]
  apply Degree.sum
  intro j _
  exact (h j).mulVec (Degree.const 0 _)

/-- The array uses a *single* common denominator. The estimate has no factor
for the number of coordinates of the vector. -/
theorem vector {b : J → Test I} {q : Test I} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hq : Degree d q) (hp : ∀ x, 0 ≤ q x) (hg : ∀ j, Degree d (fun x => q x * b j x))
    (hz : ∀ x, q x = 0 → ∀ j, b j x = 0) (hb : ∀ x, (∑ j, b j x ^ 2) ≤ C) :
    (∑ j, fractional r (b j)) ≤ 4 * Real.sqrt 3 * (C * d) := by
  let a := fun S => bundle (fun j => proj r S (b j))
  have ha (S : Finset I) : (ternary I hr hr').Component S (a S) := by
    constructor
    · intro x y he
      ext j
      exact (component hr hr' S (b j)).support x y he
    · intro i hi x
      ext j
      rw [coord]
      exact (component hr hr' S (b j)).centered i hi x
  have hs (x) : (∑ S, a S x) = bundle b x := by
    ext j
    rw [coord]
    change (∑ S, proj r S (b j) x) = b j x
    rw [← Finset.sum_apply (M := fun _ : State I => ℝ), reconstruction]
  have hnum : Degree d (fun x => q x • bundle b x) :=
    bundle_degree (b := fun j x => q x * b j x) hg
  have he := fractional_product ha hs hq hp hnum (fun x hx => by ext j; exact hz x hx j)
    (C := C) (fun x => by rw [EuclideanSpace.real_norm_sq_eq]; exact hb x)
  have hm (S) : (ternary I hr hr').mean (fun x => ‖a S x‖ ^ 2) =
      ∑ j, energy r (proj r S (b j)) := by
    simp only [EuclideanSpace.real_norm_sq_eq]
    simp only [Law.mean, mul_sum, sq]
    rw [sum_comm]; rfl
  simp only [hm, mul_sum] at he
  unfold fractional
  rw [sum_comm]; exact he

end RationalProduct

#print axioms RationalWalsh.fair
#print axioms RationalDraw.Law.coefficient_moment
#print axioms RationalProduct.fractional_product
#print axioms RationalProduct.vector
