module

public import Theorem7Statement
public import Thm7_Tilt

/-!
# Theorem 7: reduction of the sketch term to cubes

For a fixed total `w`, the quantity `|E[1[u(X)+v(Y)=w] C F]|` is at most the
average over cubes of address assignments of the conditional quantity, with
auxiliary randomness and an exceptional set (`term_le_bad_add`). On a cube
it is a table-selected label class against the product of the row laws
(`sketchCubeCorr_eq_fiberCorr`), so the tilt bounds of `Thm7_Tilt` apply
(`sketch_le_of_family_l1`, `sketch_le_of_family_trim`).
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped Classical BigOperators

noncomputable section

namespace Thm7

variable {b B d : ℕ} {G : Type*} [AddCommGroup G]

/-- The sketch summand. -/
def sk (u : Addr b B → G) (v : (Word b → Bool) → G) (w : G) (C : Circuit b B d)
    (Y : Word b → Bool) (X : Addr b B) : ℝ :=
  (if u X + v Y = w then 1 else 0) * (tableSign (C.eval (Y, X)) * ∏ i, tableSign (Y (X i)))

theorem abs_sk_le (u : Addr b B → G) (v : (Word b → Bool) → G) (w : G) (C : Circuit b B d)
    (Y : Word b → Bool) (X : Addr b B) : |sk u v w C Y X| ≤ 1 := by
  unfold sk
  rw [abs_mul, abs_lookupTerm]
  split_ifs <;> simp

/-- The conditional sketch quantity on a cube, averaged over the table. -/
def sketchCubeCorr (u : Addr b B → G) (v : (Word b → Bool) → G) (w : G) (C : Circuit b B d)
    (F : Finset (Fin B × Fin b)) (X : Addr b B) : ℝ :=
  𝔼 Y : Word b → Bool, |𝔼 X' ∈ cubeOf F X, sk u v w C Y X'|

theorem sketchCubeCorr_le_one (u : Addr b B → G) (v : (Word b → Bool) → G) (w : G)
    (C : Circuit b B d) (F : Finset (Fin B × Fin b)) (X : Addr b B) :
    sketchCubeCorr u v w C F X ≤ 1 := by
  unfold sketchCubeCorr
  refine expect_le univ_nonempty fun Y _ => ?_
  refine (abs_expect_le _ _).trans (expect_le (cubeOf_nonempty F X) fun X' _ => ?_)
  exact abs_sk_le u v w C Y X'

theorem term_eq (u : Addr b B → G) (v : (Word b → Bool) → G) (C : Circuit b B d) (w : G) :
    term u v C w = |𝔼 X : Addr b B, 𝔼 Y : Word b → Bool, sk u v w C Y X| := by
  unfold term sk
  congr 1
  rw [← univ_product_univ, expect_product, expect_comm]

/-- **The sketch term is at most the average conditional quantity over the
cubes of a consistent rule**, with auxiliary randomness and a bad set. -/
theorem term_le_bad_add (u : Addr b B → G) (v : (Word b → Bool) → G) (w : G)
    (C : Circuit b B d) {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (free : Ω → Addr b B → Finset (Fin B × Fin b)) (hfree : ∀ ω, FreeConsistent (free ω))
    (Bad : Finset (Ω × Addr b B)) {τ : ℝ} (hτ : 0 ≤ τ)
    (hgood : ∀ ω X, (ω, X) ∉ Bad → sketchCubeCorr u v w C (free ω X) X ≤ τ) :
    term u v C w ≤ (Bad.card : ℝ) / (Fintype.card Ω * Fintype.card (Addr b B)) + τ := by
  have hpt (z : Ω × Addr b B) :
      sketchCubeCorr u v w C (free z.1 z.2) z.2 ≤ (if z ∈ Bad then 1 else 0) + τ := by
    by_cases hz : z ∈ Bad
    · simp only [hz, ↓reduceIte]
      linarith [sketchCubeCorr_le_one u v w C (free z.1 z.2) z.2]
    · simp only [hz, ↓reduceIte, zero_add]
      exact hgood z.1 z.2 hz
  have hone (ω : Ω) : term u v C w ≤ 𝔼 X : Addr b B, sketchCubeCorr u v w C (free ω X) X := by
    have key (Y : Word b → Bool) :
        (𝔼 X : Addr b B, sk u v w C Y X) =
          𝔼 X : Addr b B, 𝔼 X' ∈ cubeOf (free ω X) X, sk u v w C Y X' :=
      expect_classes (fun X => cubeOf (free ω X) X) (fun X => self_mem_cubeOf _ X)
        (cubeOf_class (hfree ω)) _
    rw [term_eq, expect_comm]
    simp only [key]
    rw [expect_comm]
    exact (abs_expect_le _ _).trans (expect_le_expect fun X _ => abs_expect_le _ _)
  have h2 : term u v C w ≤ 𝔼 ω : Ω, 𝔼 X : Addr b B, sketchCubeCorr u v w C (free ω X) X :=
    le_expect univ_nonempty fun ω _ => hone ω
  have h3 : (𝔼 ω : Ω, 𝔼 X : Addr b B, sketchCubeCorr u v w C (free ω X) X) =
      𝔼 z : Ω × Addr b B, sketchCubeCorr u v w C (free z.1 z.2) z.2 := by
    rw [← univ_product_univ, expect_product]
  have h4 : (𝔼 z : Ω × Addr b B, ((if z ∈ Bad then (1 : ℝ) else 0) + τ)) =
      (Bad.card : ℝ) / (Fintype.card Ω * Fintype.card (Addr b B)) + τ := by
    rw [Fintype.expect_eq_sum_div_card, sum_add_distrib, sum_boole, sum_const, card_univ,
      Fintype.card_prod, nsmul_eq_mul, filter_mem_eq_inter, univ_inter]
    push_cast
    field_simp
  calc
    term u v C w ≤ _ := h2
    _ = _ := h3
    _ ≤ 𝔼 z : Ω × Addr b B, ((if z ∈ Bad then (1 : ℝ) else 0) + τ) :=
      expect_le_expect fun z _ => hpt z
    _ = _ := h4

/-- **The conditional sketch quantity on a cube** as a table-selected label class
against the product of the row laws of the free rows. -/
theorem sketchCubeCorr_eq_fiberCorr (u : Addr b B → G) (v : (Word b → Bool) → G) (w : G)
    (C : Circuit b B d) (F : Finset (Fin B × Fin b)) (X : Addr b B) :
    sketchCubeCorr u v w C F X =
      fiberCorr (fun x : {i // i ∈ freeRows F} → Word b => u (cubeProj F X x))
        (fun g => w - v g) (fun i : {i // i ∈ freeRows F} => rowLaw F X i.1)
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
  unfold sketchCubeCorr fiberCorr
  refine expect_congr (by ext; simp) fun g _ => ?_
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = ∏ i ∈ (freeRows F)ᶜ, tableSign (g (X i)) := ⟨_, rfl⟩
  have hσ : |σ| = 1 := by
    rw [hσdef, abs_prod]
    simp [abs_tableSign]
  set uf : ({i // i ∈ freeRows F} → Word b) → ℝ := fun x =>
    if u (cubeProj F X x) = w - v g then tableSign (C.eval (g, cubeProj F X x)) else 0 with huf
  set vf : ({i // i ∈ freeRows F} → Word b) → ℝ := fun x =>
    ∏ i : {i // i ∈ freeRows F}, tableSign (g (x i)) with hvf
  have hL : (𝔼 X' ∈ cubeOf F X, sk u v w C g X') =
      ((cubeOf F X).card : ℝ)⁻¹ * (σ * ∑ x ∈ S, uf x * vf x) := by
    rw [expect_eq_sum_div_card, div_eq_inv_mul]
    congr 1
    rw [mul_sum]
    refine (sum_nbij' (fun x => cubeProj F X x) (fun X' i => X' i.1) (fun x _ => hproj x) hres
      hleft hright ?_).symm
    intro x hx
    have hprod : ∏ i, tableSign (g (cubeProj F X x i)) = vf x * σ := by
      rw [← prod_mul_prod_compl (freeRows F), hσdef, hvf]
      congr 1
      · rw [← prod_coe_sort]
        exact prod_congr rfl fun i _ => by rw [hrow x hx i]
      · exact prod_congr rfl fun i hi => by rw [hpin x i (mem_compl.mp hi)]
    unfold sk
    rw [hprod, huf]
    have hiff : (u (cubeProj F X x) + v g = w) ↔ (u (cubeProj F X x) = w - v g) :=
      eq_sub_iff_add_eq.symm
    by_cases h : u (cubeProj F X x) = w - v g
    · simp only [eq_true (hiff.mpr h), eq_true h, ite_true]
      ring
    · have h' : ¬ (u (cubeProj F X x) + v g = w) := fun h'' => h (hiff.mp h'')
      simp only [eq_false h, eq_false h', ite_false]
      ring
  rw [hL, sum_drawMass_of_support _ S c hmass1 hmass0 uf vf, ← hcard, mul_left_comm, abs_mul,
    hσ, one_mul]

/-- **The sketch quantity on a cube from a family of descriptions.** If a finite
family `P` contains every pair (fiber, output masked to the fiber), and a tilt
bound `K * Z` holds for every table-selected partition into at most `K` cells
drawn from a list of at most `exp D` (domain, prediction) pairs, then the
conditional sketch quantity is at most `2 ^ hubTotal * Z`. -/
theorem sketch_le_of_family (u : Addr b B → G) (v : (Word b → Bool) → G) (w : G)
    (C : Circuit b B d) (F : Finset (Fin B × Fin b)) (X : Addr b B)
    (Hub : ℕ → Finset ℕ)
    (P : Finset (Finset (Addr b B) × (Addr b B → Bool)))
    (hPmem : ∀ (Y : Word b → Bool), ∀ x ∈ cubeOf F X,
      (fiber C Hub (cubeOf F X) Y x,
        fun x' => decide (x' ∈ fiber C Hub (cubeOf F X) Y x) && C.eval (Y, x')) ∈ P)
    {D Z : ℝ} (hP : (P.card : ℝ) ≤ Real.exp D)
    (htilt : ∀ (Q : Type) [Fintype Q] (domain : Q → Set ({i // i ∈ freeRows F} → Word b))
      (predict : Q → ({i // i ∈ freeRows F} → Word b) → Bool)
      (selected : (Word b → Bool) → Finset Q)
      (owner : (Word b → Bool) → ({i // i ∈ freeRows F} → Word b) → Q)
      (_hmem : ∀ g x, owner g x ∈ selected g)
      (_hpart : ∀ g j, j ∈ selected g → ∀ x, x ∈ domain j ↔ owner g x = j)
      (K : ℕ) (_hK : ∀ g, (selected g).card ≤ K) (_hQ : (Fintype.card Q : ℝ) ≤ Real.exp D),
      fiberCorr (fun x : {i // i ∈ freeRows F} → Word b => u (cubeProj F X x))
        (fun g => w - v g) (fun i : {i // i ∈ freeRows F} => rowLaw F X i.1)
        (fun g x => predict (owner g x) x) ≤ K * Z) :
    sketchCubeCorr u v w C F X ≤ 2 ^ hubTotal C Hub * Z := by
  have hproj := CubeBound.cubeProj_mem F X
  obtain ⟨owner, howner⟩ : ∃ owner : (Word b → Bool) → ({i // i ∈ freeRows F} → Word b) →
      {p // p ∈ P}, ∀ g x, (owner g x).1 = (fiber C Hub (cubeOf F X) g (cubeProj F X x),
        fun x' => decide (x' ∈ fiber C Hub (cubeOf F X) g (cubeProj F X x)) && C.eval (g, x')) :=
    ⟨fun g x => ⟨_, hPmem g _ (hproj x)⟩, fun g x => rfl⟩
  have hself (g : Word b → Bool) (x : {i // i ∈ freeRows F} → Word b) :
      cubeProj F X x ∈ fiber C Hub (cubeOf F X) g (cubeProj F X x) :=
    CubeBound.self_mem_fiber C Hub _ g (hproj x)
  have hfst (g : Word b → Bool) (x : {i // i ∈ freeRows F} → Word b) :
      (owner g x).1.1 = fiber C Hub (cubeOf F X) g (cubeProj F X x) := by rw [howner]
  have hdet (g : Word b → Bool) (x x' : {i // i ∈ freeRows F} → Word b)
      (h : fiber C Hub (cubeOf F X) g (cubeProj F X x) =
        fiber C Hub (cubeOf F X) g (cubeProj F X x')) : owner g x = owner g x' :=
    Subtype.ext (by rw [howner, howner, h])
  have hev : ∀ g x, C.eval (g, cubeProj F X x) = (owner g x).1.2 (cubeProj F X x) := by
    intro g x
    rw [howner]
    simp only [hself g x, decide_true, Bool.true_and]
  have hmem : ∀ g x, owner g x ∈ univ.image (owner g) := fun g x =>
    mem_image_of_mem _ (mem_univ x)
  have hpart : ∀ g (j : {p // p ∈ P}), j ∈ univ.image (owner g) →
      ∀ x, x ∈ {x | cubeProj F X x ∈ j.1.1} ↔ owner g x = j := by
    intro g j hj x
    obtain ⟨x0, -, rfl⟩ := mem_image.1 hj
    change cubeProj F X x ∈ (owner g x0).1.1 ↔ _
    rw [hfst g x0]
    constructor
    · intro h
      exact hdet g x x0 (CubeBound.fiber_class C Hub _ g h)
    · intro h
      rw [← hfst g x0, ← h, hfst g x]
      exact hself g x
  have hK : ∀ g, (univ.image (owner g)).card ≤ 2 ^ hubTotal C Hub := fun g =>
    CubeBound.card_image_fiber_le C Hub (cubeOf F X) g (fun x => cubeProj F X x) (owner g) (hdet g)
  have hP' : (Fintype.card {p // p ∈ P} : ℝ) ≤ Real.exp D := by
    rw [Fintype.card_coe]
    exact hP
  have key := htilt {p // p ∈ P}
    (fun j => {x : {i // i ∈ freeRows F} → Word b | cubeProj F X x ∈ j.1.1})
    (fun j x => j.1.2 (cubeProj F X x)) (fun g => univ.image (owner g)) owner hmem hpart
    (2 ^ hubTotal C Hub) hK hP'
  rw [sketchCubeCorr_eq_fiberCorr]
  simp only [hev]
  push_cast at key
  exact key

/-- **The sketch quantity on a cube, `L¹` form** (the analogue of
`cube_corr_le_l1`). -/
theorem sketch_cube_le_l1 (u : Addr b B → G) (v : (Word b → Bool) → G) (w : G)
    (C : Circuit b B d) (hC : C.WF) (q : ℕ) (hq : C.GroupOrderLe q)
    (π : PA b B) (X : Addr b B) (hX : π.Agrees X) (R : Finset (Fin B)) (Hub : ℕ → Finset ℕ)
    (hne : (freeRows (freeBits π R)).Nonempty)
    {lam m D : ℝ} (hlam : 0 < lam) (hm0 : 0 < m) (hm1 : m ≤ 1) (hD0 : 0 ≤ D)
    {β Γ : ℝ} (hβ : 0 < β)
    (hL1 : ∑ a : Word b, |∑ i ∈ freeRows (freeBits π R), rowLaw (freeBits π R) X i a
        - ((freeRows (freeBits π R)).card : ℝ) / 2 ^ b| ≤ Γ * (freeRows (freeBits π R)).card)
    (hD : D ≤ 2 ^ b * (Real.log 2 - (Real.exp (-2 * lam * (1 - β)) + Γ / β) - lam * (1 - m)))
    (hθ : 4 ≤ lam * m * 2 ^ b / (freeRows (freeBits π R)).card)
    (hP : (2 : ℝ) ^ (liveGates C π R).card * (max 4 q : ℕ) ^ knownTotal C (liveGates C π R) Hub *
        2 ^ hubTotal C Hub * (Real.exp C.outputCost * (q + 2 ^ (freeBits π R).card + 1)) ≤
          Real.exp D) :
    sketchCubeCorr u v w C (freeBits π R) X ≤
      2 ^ hubTotal C Hub * (m ^ (freeRows (freeBits π R)).card *
        Real.exp (2 * ((freeRows (freeBits π R)).card : ℝ) ^ 2 * Real.log 2 / (lam * m * 2 ^ b) *
          (1 + 2 / (lam * m)))) := by
  obtain ⟨P, hPcard, hPmem⟩ := CubeBound.cube_count_live C hC q hq π X hX R Hub
  have hPD : (P.card : ℝ) ≤ Real.exp D := by
    refine le_trans ?_ hP
    have h1 : (P.card : ℝ) ≤ ((2 ^ (liveGates C π R).card *
        (max 4 q) ^ knownTotal C (liveGates C π R) Hub * 2 ^ hubTotal C Hub *
          outOpts C (cubeOf (freeBits π R) X) : ℕ) : ℝ) := by exact_mod_cast hPcard
    refine h1.trans ?_
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (CubeBound.outOpts_le C hC q hq _ X) (by positivity)
  set F := freeBits π R with hF
  have : Nonempty {i // i ∈ freeRows F} := hne.to_subtype
  have hcI : Fintype.card {i // i ∈ freeRows F} = (freeRows F).card := Fintype.card_coe _
  have hcA : (Fintype.card (Word b) : ℝ) = 2 ^ b := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    norm_num
  have hrow (a : Word b) : ∑ i : {i // i ∈ freeRows F}, rowLaw F X i.1 a =
      ∑ i ∈ freeRows F, rowLaw F X i a := sum_coe_sort (freeRows F) (fun i => rowLaw F X i a)
  refine sketch_le_of_family u v w C F X Hub P hPmem hPD ?_
  intro Q _ domain predict selected owner hmem hpart K hK hQ
  have hL1' : ∑ a : Word b, |∑ i : {i // i ∈ freeRows F}, rowLaw F X i.1 a -
      (Fintype.card {i // i ∈ freeRows F} : ℝ) / Fintype.card (Word b)| ≤
      Γ * Fintype.card {i // i ∈ freeRows F} := by
    rw [hcI, hcA]
    simp only [hrow]
    exact hL1
  have hD' : D ≤ Fintype.card (Word b) *
      (Real.log 2 - (Real.exp (-2 * lam * (1 - β)) + Γ / β) - lam * (1 - m)) := by
    rw [hcA]
    exact hD
  have hθ' : 4 ≤ lam * m * Fintype.card (Word b) / Fintype.card {i // i ∈ freeRows F} := by
    rw [hcI, hcA]
    exact hθ
  have key := fiber_tilt_l1 (fun x : {i // i ∈ freeRows F} → Word b => u (cubeProj F X x))
    (fun g => w - v g) (fun i : {i // i ∈ freeRows F} => rowLaw F X i.1)
    (fun i a => rowLaw_nonneg F X i.1 a) domain predict selected owner hmem hpart hK
    hlam hm0 hm1 hD0 (fun i => rowLaw_sum F X i.1) hβ hL1' hD' hθ' hQ
  rw [hcI, hcA] at key
  rw [mul_assoc] at key
  exact key

end Thm7

end

end SelectiveLookup
