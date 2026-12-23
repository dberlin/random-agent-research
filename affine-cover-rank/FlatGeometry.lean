import Gluing

/-! Intrinsic Walsh spectra on arbitrary affine slices, in binary coordinates. -/
namespace AffineCoverRank.Flats
open Finset Module
noncomputable section

abbrev Space (n : ℕ) := Submodule (ZMod 2) (Cube n)
variable {n m : ℕ}
abbrev dim (U : Space n) := finrank (ZMod 2) U

lemma dim_le (U : Space n) : dim U ≤ n := by
  simpa [finrank_pi] using U.finrank_le

lemma dim_mod (U V : Space n) : dim U + dim V = dim (U ⊓ V) + dim (U ⊔ V) := by
  rw [add_comm (dim (U ⊓ V))]; exact (Submodule.finrank_sup_add_finrank_inf_eq U V).symm

lemma dim_card (U : Space n) [Fintype U] : Fintype.card U = 2 ^ dim U := by
  rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]

lemma dot_zero (u : Cube n) : dot u 0 = 0 := by simp [dot]
lemma dot_smul (a : ZMod 2) (u x : Cube n) : dot (a • u) x = a * dot u x := by
  simp [dot, mul_sum, mul_assoc]
lemma dot_eq_zero {u : Cube n} (h : ∀ x, dot u x = 0) : u = 0 := by
  funext i; simpa [dot, Pi.single_apply] using h (Pi.single i 1)
lemma sub_cube (x y : Cube n) : x - y = x + y := by
  rw [sub_eq_iff_eq_add, add_assoc, add_self_cube, add_zero]
lemma chi_ne (u x : Cube n) : chi u x ≠ 0 :=
  left_ne_zero_of_mul (by rw [chi_mul_self]; norm_num : chi u x * chi u x ≠ 0)

def tr (A : Cube m →ₗ[ZMod 2] Cube n) : Cube n →ₗ[ZMod 2] Cube m where
  toFun u i := dot u (A (Pi.single i 1))
  map_add' _ _ := funext fun _ => dot_add_left _ _ _
  map_smul' _ _ := funext fun _ => dot_smul _ _ _

lemma dot_tr (A : Cube m →ₗ[ZMod 2] Cube n) (u : Cube n) (x : Cube m) :
    dot (tr A u) x = dot u (A x) := by
  have e : ∑ i, x i • (Pi.single i 1 : Cube m) = x := by
    funext i; simp [Pi.single_apply]
  conv_rhs => rw [← e, map_sum]
  simp only [dot, tr, LinearMap.coe_mk, AddHom.coe_mk, map_smul, sum_mul]
  rw [sum_comm]
  simp [mul_sum, mul_left_comm, mul_comm]

lemma tr_surj (A : Cube m →ₗ[ZMod 2] Cube n) (h : Function.Injective A) :
    Function.Surjective (tr A) := by
  obtain ⟨B, hb⟩ := A.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h)
  intro v
  refine ⟨tr B v, sub_eq_zero.mp (dot_eq_zero fun x => ?_)⟩
  rw [sub_cube, dot_add_left, dot_tr, dot_tr, ← LinearMap.comp_apply, hb,
    LinearMap.id_apply, CharTwo.add_self_eq_zero]

/-- Fixed linear coordinates on each direction space. -/
def coordinates (U : Space n) : Cube (dim U) ≃ₗ[ZMod 2] U :=
  LinearEquiv.ofFinrankEq _ _ (by simp)

def inc (U : Space n) : Cube (dim U) →ₗ[ZMod 2] Cube n :=
  U.subtype.comp (coordinates U).toLinearMap
lemma inc_inj (U : Space n) : Function.Injective (inc U) :=
  U.subtype_injective.comp (coordinates U).injective
lemma inc_range (U : Space n) : LinearMap.range (inc U) = U := by
  rw [inc, LinearMap.range_comp, LinearMap.range_eq_top.mpr (coordinates U).surjective,
    Submodule.map_top, Submodule.range_subtype]
lemma inc_mem (U : Space n) (x : Cube (dim U)) : inc U x ∈ U := (coordinates U x).property

def perp (U : Space n) : Space n := LinearMap.ker (tr (inc U))
lemma mem_perp {U : Space n} {x : Cube n} : x ∈ perp U ↔ ∀ y ∈ U, dot x y = 0 := by
  rw [perp, LinearMap.mem_ker]
  constructor
  · intro hx y hy
    rw [← inc_range U] at hy
    obtain ⟨v,rfl⟩ := hy
    rw [← dot_tr, hx]; simp [dot]
  · exact fun h => dot_eq_zero fun v => by rw [dot_tr]; exact h _ (inc_mem _ _)

lemma dim_perp (U : Space n) : dim U + dim (perp U) = n := by
  have h := (tr (inc U)).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (tr_surj _ (inc_inj U))] at h
  simpa [finrank_pi, perp] using h

lemma perp_perp (U : Space n) : perp (perp U) = U := by
  have h : U ≤ perp (perp U) := fun x hx => mem_perp.mpr fun y hy => by
    rw [dot_comm]; exact mem_perp.mp hy _ hx
  rcases h.eq_or_lt with e | e
  · exact e.symm
  have he : dim U < dim (perp (perp U)) := Submodule.finrank_lt_finrank_of_lt e
  have := dim_perp U; have := dim_perp (perp U); omega

lemma perp_anti {U V : Space n} (h : U ≤ V) : perp V ≤ perp U :=
  fun _ hx => mem_perp.mpr fun y hy => mem_perp.mp hx y (h hy)
lemma perp_sup (U V : Space n) : perp (U ⊔ V) = perp U ⊓ perp V := by
  apply le_antisymm (le_inf (perp_anti le_sup_left) (perp_anti le_sup_right))
  intro x hx
  apply mem_perp.mpr
  intro y hy
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hy
  rw [dot_add_right, mem_perp.mp hx.1 _ hu, mem_perp.mp hx.2 _ hv, add_zero]
lemma perp_inf (U V : Space n) : perp (U ⊓ V) = perp U ⊔ perp V := by
  conv_rhs => rw [← perp_perp (perp U ⊔ perp V), perp_sup, perp_perp, perp_perp]
lemma perp_bot : perp (⊥ : Space n) = ⊤ := by
  ext; simp [mem_perp, dot_zero]

lemma perp_map (A : Cube m →ₗ[ZMod 2] Cube n) (W : Space n) :
    perp (W.map (tr A)) = (perp W).comap A := by
  ext x
  simp only [Submodule.mem_comap, mem_perp, Submodule.mem_map]
  constructor
  · intro h u hu; rw [dot_comm, ← dot_tr, dot_comm]; exact h _ ⟨u,hu,rfl⟩
  · rintro h _ ⟨u,hu,rfl⟩; rw [dot_comm, dot_tr, dot_comm]; exact h _ hu

lemma perp_sum_top {U V : Space n} (h : U ⊓ V = ⊥) : perp U ⊔ perp V = ⊤ := by
  rw [← perp_inf, h, perp_bot]

lemma sp_affine (f : Cube n → ℝ) (A : Cube m →ₗ[ZMod 2] Cube n) (b : Cube n) :
    sp (fun x => f (A x + b)) ≤ sp f := by
  suffices wsupp (fun x => f (A x + b)) ⊆ (wsupp f).image (tr A) from
    (card_le_card this).trans card_image_le
  intro u hu
  by_contra hn
  apply (mem_filter.mp hu).2
  have e (x : Cube m) : f (A x + b) = (2 ^ n : ℝ)⁻¹ * ∑ v, walsh f v * chi v (A x + b) := by
    rw [walsh_inversion]; field_simp
  rw [walsh]
  simp_rw [e, chi_add_right, show ∀ v x, chi v (A x) = chi (tr A v) x from fun v x =>
    congrArg sgn (dot_tr A v x).symm, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_eq_zero fun v _ => ?_
  by_cases hv : walsh f v = 0
  · simp [hv]
  have ne : tr A v ≠ u := fun h => hn (mem_image.mpr ⟨v, mem_filter.mpr ⟨mem_univ _,hv⟩,h⟩)
  calc
    _ = (2 ^ n : ℝ)⁻¹ * walsh f v * chi v b * ∑ x, chi (tr A v + u) x := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by rw [chi_add_left]; ring
    _ = 0 := by simp [sum_chi, add_eq_zero_iff_eq', ne]

/-- An intrinsic restriction admits a sparse ambient representative. -/
lemma extend (f : Cube n → ℝ) (A : Cube m →ₗ[ZMod 2] Cube n) (ha : Function.Injective A)
    (b : Cube n) : ∃ g : Cube n → ℝ, sp g ≤ sp (fun x => f (A x + b)) ∧
    ∀ y, y + b ∈ LinearMap.range A → g y = f y := by
  obtain ⟨B,hb⟩ := A.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr ha)
  refine ⟨_, sp_affine (fun x => f (A x + b)) B (B b), fun y hy => ?_⟩
  obtain ⟨x,hx⟩ := hy
  rw [← map_add, ← hx, ← LinearMap.comp_apply B A, hb, LinearMap.id_apply, hx, add_assoc,
    add_self_cube, add_zero]

/-- Character indicator of the affine flat `b + Wᗮ`. -/
def mask (W : Space n) (b : Cube n) (x : Cube n) : ℝ := by
  classical
  exact if x + b ∈ perp W then 1 else 0
lemma mask_at (W : Space n) (b : Cube n) : mask W b b = 1 := by
  simp [mask, add_self_cube]
lemma mask_sp (W : Space n) (b : Cube n) : sp (mask W b) ≤ 2 ^ dim W := by
  classical
  let g : Cube (dim W) → ℝ := fun x => if x = tr (inc W) b then 1 else 0
  have he : mask W b = fun x => g (tr (inc W) x + 0) := by
    funext x
    simp [mask, g, perp, LinearMap.mem_ker, add_eq_zero_iff_eq']
  rw [he]
  refine (sp_affine _ _ _).trans ?_
  simpa [ZMod.card, sp] using (card_le_univ (wsupp g))

end
end AffineCoverRank.Flats
