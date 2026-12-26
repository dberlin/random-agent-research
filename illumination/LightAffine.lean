module

public import LightStrips
public import LightExchange

@[expose] public section
namespace Illumination
open Matrix Finset

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-- Full column rank supplies a nonsingular row selection, also over tall matrices. -/
theorem exists_row_selection (a : ι → Fin d → ℝ)
    (hi : Function.Injective (Matrix.of a).mulVec) :
    ∃ f : Fin d → ι, (Matrix.of fun i => a (f i)).det ≠ 0 := by
  classical
  obtain ⟨κ,g,hg,he,hli⟩ := exists_linearIndependent' ℝ a
  let : Finite κ := Finite.of_injective g hg
  let := Fintype.ofFinite κ
  have hr : (Matrix.of a).rank = d := by
    have h : Function.Injective (Matrix.of a).mulVecLin := hi
    rw [Matrix.rank, LinearMap.finrank_range_of_inj h]
    simp
  have hk : Fintype.card κ = d := by
    have hh : (Matrix.of (a ∘ g)).rank = Fintype.card κ := LinearIndependent.rank_matrix hli
    rw [← hh, rank_eq_finrank_span_row]
    rw [rank_eq_finrank_span_row] at hr
    exact he.symm ▸ hr
  let e := (Fintype.equivFinOfCardEq hk).symm
  refine ⟨g ∘ e, ?_⟩
  apply IsUnit.ne_zero
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_row_iff_isUnit]
  exact hli.comp e e.injective

private theorem two_remaining [Nonempty ι] (f : Fin d → ι) (hf : Function.Injective f)
    (hn : Fintype.card ι ≤ d + 2) :
    ∃ r s, ∀ t, (∃ i, f i = t) ∨ t = r ∨ t = s := by
  classical
  let S := (univ.image f)ᶜ
  have hS : S.card ≤ 2 := by
    unfold S
    rw [card_compl, card_image_of_injective _ hf, card_univ, Fintype.card_fin]
    omega
  obtain ⟨r,hr⟩ : ∃ r, (S.erase r).card ≤ 1 := by
    rcases S.eq_empty_or_nonempty with h | ⟨r,h⟩
    · exact ⟨Classical.arbitrary ι, by simp [h]⟩
    · exact ⟨r, by rw [card_erase_of_mem h]; omega⟩
  obtain ⟨s,hs⟩ := card_le_one_iff_subset_singleton.mp hr
  refine ⟨r,s,fun t => ?_⟩
  by_cases ht : t ∈ univ.image f
  · obtain ⟨i, _, hit⟩ := mem_image.mp ht
    exact Or.inl ⟨i, hit⟩
  by_cases htr : t = r
  · exact Or.inr (Or.inl htr)
  exact Or.inr (Or.inr (mem_singleton.mp (hs (mem_erase.mpr ⟨htr, mem_compl.mpr ht⟩))))

/-- Intersection of closed slabs with their two levels normalized to ±1. -/
def slabBody (a : ι → Fin d → ℝ) (c : ι → ℝ) : Set (Fin d → ℝ) :=
  {x | ∀ r, |affineRow (a r) (c r) x| ≤ 1}

/-- At most `d+2` affine slabs. Every slab measures the actual range on the
intersection. No bound on a coefficient, minor or offset is assumed. -/
theorem tight_slab_illumination [Nonempty ι] (a : ι → Fin d → ℝ) (c : ι → ℝ)
    (hn : Fintype.card ι ≤ d + 2) (hi : Function.Injective (Matrix.of a).mulVec)
    (hlo : ∀ r, ∃ x ∈ slabBody a c, affineRow (a r) (c r) x = -1)
    (hhi : ∀ r, ∃ x ∈ slabBody a c, affineRow (a r) (c r) x = 1) :
    ∃ V : (Fin d → Bool) → Fin d → ℝ, ∀ x ∈ slabBody a c, ∃ σ, ∃ t : ℝ,
      0 < t ∧ x - t • V σ ∈ interior (slabBody a c) := by
  classical
  obtain ⟨g,hg⟩ := exists_row_selection a hi
  obtain ⟨f,_,hm⟩ := exists_max_image univ
    (fun f : Fin d → ι => |(Matrix.of fun i => a (f i)).det|) ⟨g,mem_univ _⟩
  let M := Matrix.of fun i => a (f i)
  have hne : M.det ≠ 0 := abs_pos.mp ((abs_pos.mpr hg).trans_le (hm g (mem_univ _)))
  have hu := isUnit_iff_ne_zero.mpr hne
  have hf : Function.Injective f := by
    intro i j hij
    by_contra h
    exact hne (Matrix.det_zero_of_row_eq h (congrArg a hij))
  obtain ⟨r,s,hrest⟩ := two_remaining f hf hn
  let b := fun t => a t ᵥ* M⁻¹
  let u := c ∘ f
  let β := fun t => c t - b t ⬝ᵥ u
  let F := fun x => M *ᵥ x - u
  have he (t x) : affineRow (b t) (β t) (F x) = affineRow (a t) (c t) x := by
    change b t ⬝ᵥ (M *ᵥ x - u) - (c t - b t ⬝ᵥ u) = a t ⬝ᵥ x - c t
    unfold b
    rw [dotProduct_sub, ← dotProduct_mulVec (a t) M⁻¹ (M *ᵥ x),
      mulVec_mulVec, M.nonsing_inv_mul hu, one_mulVec]
    ring
  let K := twoStripBox (b r) (b s) (β r) (β s)
  have hK (x) : x ∈ slabBody a c ↔ F x ∈ K := by
    change (∀ t, |affineRow (a t) (c t) x| ≤ 1) ↔ (∀ i, |F x i| ≤ 1) ∧
      |affineRow (b r) (β r) (F x)| ≤ 1 ∧ |affineRow (b s) (β s) (F x)| ≤ 1
    rw [he, he]
    constructor
    · exact fun h => ⟨fun i => h (f i),h r,h s⟩
    · intro h t
      rcases hrest t with ⟨i,rfl⟩ | rfl | rfl
      · exact h.1 i
      · exact h.2.1
      · exact h.2.2
  have contact (t) (z : ℝ) (h : ∃ x ∈ slabBody a c, affineRow (a t) (c t) x = z) :
      ∃ y ∈ K, affineRow (b t) (β t) y = z := by
    obtain ⟨x,hx,hz⟩ := h
    exact ⟨F x, (hK x).mp hx,(he t x).trans hz⟩
  obtain ⟨hcoeff,hmin⟩ := max_det_exchange a f hne (fun g => hm g (mem_univ _))
  obtain ⟨V,hV⟩ := two_strip_illumination (b r) (b s) (β r) (β s)
    (hcoeff r) (hcoeff s) (hmin r s) (contact r _ (hlo r)) (contact r _ (hhi r))
    (contact s _ (hlo s)) (contact s _ (hhi s))
  have hc : Continuous F := by
    unfold F
    apply Continuous.sub _ continuous_const
    apply continuous_pi
    intro i
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  refine ⟨fun σ => M⁻¹ *ᵥ V σ, fun x hx => ?_⟩
  obtain ⟨σ,t,ht,hy⟩ := hV (F x) ((hK x).mp hx)
  have hy' : F (x - t • (M⁻¹ *ᵥ V σ)) ∈ interior K := by
    unfold F
    rw [mulVec_sub, mulVec_smul, mulVec_mulVec, M.mul_nonsing_inv hu, one_mulVec, sub_right_comm]
    exact hy
  refine ⟨σ,t,ht, mem_interior_iff_mem_nhds.mpr ?_⟩
  exact Filter.mem_of_superset (hc.continuousAt.preimage_mem_nhds
    (mem_interior_iff_mem_nhds.mp hy')) fun y h => (hK y).mpr h

open Filter Topology

/-- A compact full-dimensional intersection of half-spaces whose outward
normals lie on at most `d + 2` lines. The presentation may contain redundant
inequalities, repeated orientations, and lines with just one orientation.
The two supporting levels on every line are constructed from `K`. -/
theorem facet_line_illumination {J : Type*} [Nonempty ι]
    (K : Set (Fin d → ℝ)) (a : ι → Fin d → ℝ) (n : J → Fin d → ℝ) (c₀ : J → ℝ)
    (hn : Fintype.card ι ≤ d + 2) (ha : ∀ i, a i ≠ 0)
    (hlines : ∀ j, ∃ i, ∃ t : ℝ, n j = t • a i)
    (hc : IsCompact K) (ho : (interior K).Nonempty)
    (hk : ∀ x, x ∈ K ↔ ∀ j, n j ⬝ᵥ x ≤ c₀ j) :
    ∃ V : (Fin d → Bool) → Fin d → ℝ, ∀ x ∈ K, ∃ σ, ∃ t : ℝ,
      0 < t ∧ x - t • V σ ∈ interior K := by
  classical
  obtain ⟨z,hz⟩ := ho
  have hne : K.Nonempty := ⟨z, interior_subset hz⟩
  have hcont (i) : Continuous (fun x => a i ⬝ᵥ x) := by unfold dotProduct; fun_prop
  choose x hx hmin using fun i => hc.exists_isMinOn hne (hcont i).continuousOn
  choose y hy hmax using fun i => hc.exists_isMaxOn hne (hcont i).continuousOn
  let L := fun i => a i ⬝ᵥ x i
  let U := fun i => a i ⬝ᵥ y i
  have lower (i) {w} (hw : w ∈ K) : L i ≤ a i ⬝ᵥ w := hmin i hw
  have upper (i) {w} (hw : w ∈ K) : a i ⬝ᵥ w ≤ U i := hmax i hw
  have hw (i) : 0 < U i - L i := by
    have hf : Continuous (fun t : ℝ => z + t • a i) := by fun_prop
    have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), z + t • a i ∈ K := by
      apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
      apply hf.continuousAt.preimage_mem_nhds
      simpa using mem_interior_iff_mem_nhds.mp hz
    have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    obtain ⟨t,ht,htz⟩ := (hpos.and hnear).exists
    have hup := upper i htz
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at hup
    have hi : 0 < a i ⬝ᵥ a i := by
      refine lt_of_le_of_ne ?_ (Ne.symm (mt dotProduct_self_eq_zero.mp (ha i)))
      exact sum_nonneg fun j _ => mul_self_nonneg _
    linarith only [hup, lower i (interior_subset hz), mul_pos ht hi]
  let b := fun i => (2 / (U i - L i)) • a i
  let c := fun i => (U i + L i) / (U i - L i)
  have he (i w) : affineRow (b i) (c i) w =
      (2 * (a i ⬝ᵥ w) - (U i + L i)) / (U i - L i) := by
    change ((2 / (U i - L i)) • a i) ⬝ᵥ w - c i = _
    rw [smul_dotProduct, smul_eq_mul]
    unfold c
    ring
  have hbody : K = slabBody b c := by
    ext w
    change w ∈ K ↔ ∀ i, |affineRow (b i) (c i) w| ≤ 1
    have hi (i) : |affineRow (b i) (c i) w| ≤ 1 ↔ L i ≤ a i ⬝ᵥ w ∧ a i ⬝ᵥ w ≤ U i := by
      rw [he, abs_le, le_div_iff₀ (hw i), div_le_iff₀ (hw i)]
      constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith only [h₁,h₂]
    constructor
    · exact fun h i => (hi i).mpr ⟨lower i h, upper i h⟩
    · intro h
      apply (hk w).mpr
      intro j
      obtain ⟨i,t,ht⟩ := hlines j
      obtain ⟨h₁,h₂⟩ := (hi i).mp (h i)
      rw [ht, smul_dotProduct, smul_eq_mul]
      rcases le_total 0 t with hpos | hneg
      · have hmax' := (hk _).mp (hy i) j
        rw [ht, smul_dotProduct, smul_eq_mul] at hmax'
        exact (mul_le_mul_of_nonneg_left h₂ hpos).trans hmax'
      · have hmin' := (hk _).mp (hx i) j
        rw [ht, smul_dotProduct, smul_eq_mul] at hmin'
        exact (mul_le_mul_of_nonpos_left h₁ hneg).trans hmin'
  have hinj : Function.Injective (Matrix.of b).mulVec := by
    have step {v w} (e : (Matrix.of b) *ᵥ v = (Matrix.of b) *ᵥ w) (j : Fin d) : v j ≤ w j := by
      obtain ⟨q,hq,hm⟩ := hc.exists_isMaxOn hne (continuous_apply j).continuousOn
      have hshift : q + (v-w) ∈ K := by
        rw [hbody] at hq ⊢
        intro i
        change |b i ⬝ᵥ (q + (v-w)) - c i| ≤ 1
        have eq : b i ⬝ᵥ v = b i ⬝ᵥ w := congrFun e i
        rw [dotProduct_add, dotProduct_sub, eq, sub_self, add_zero]
        exact hq i
      have hh : q j + (v j - w j) ≤ q j := hm hshift
      linarith only [hh]
    exact fun _ _ e => funext fun j => le_antisymm (step e j) (step e.symm j)
  rw [hbody]
  refine tight_slab_illumination b c hn hinj (fun i => ⟨x i, hbody ▸ hx i, ?_⟩)
    (fun i => ⟨y i, hbody ▸ hy i, ?_⟩)
  · rw [he, div_eq_iff (hw i).ne']
    unfold L
    ring
  · rw [he, div_eq_iff (hw i).ne']
    unfold U
    ring

end Illumination
