module

public import LocalWitness

@[expose] public section

namespace SphericalCovering

open Module Finset Real
open scoped RealInnerProductSpace

variable {E ι I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {v : ι → E} {n : ℕ} {r : ℝ} {B : I → Basis (Fin n) ℝ E}

private theorem opposite (hs : SupportedFan v B) (x : E) :
    ∃ y : E, (∀ i, ⟪y, v i⟫ ≤ 1) ∧ (∃ f : Fin n → ι, Function.Injective f ∧
      ∀ j, ⟪y, v (f j)⟫ = 1) ∧ ⟪y, x⟫ ≤ 0 ∧ (0 ≤ ⟪y, x⟫ → x = 0) := by
  obtain ⟨c, hc⟩ := hs.fan.complete (-x)
  obtain ⟨y, hy, h⟩ := hs.supporting c
  choose f hf using hs.sites c
  have he : -⟪y, x⟫ = ∑ i, (B c).equivFun (-x) i := by
    calc
      -⟪y, x⟫ = ⟪y, ∑ i, (B c).equivFun (-x) i • B c i⟫ := by
        rw [Basis.sum_equivFun, inner_neg_right]
      _ = _ := by simp only [inner_sum, real_inner_smul_right, h, mul_one]
  have hp := sum_nonneg (s := univ) (fun i _ => hc i)
  refine ⟨y, hy, ⟨f, ?_, fun j => by rw [hf j, h]⟩, by linarith, ?_⟩
  · intro i j hij
    exact (B c).injective (by rw [← hf i, ← hf j, hij])
  intro hx
  have hz : ∑ i, (B c).equivFun (-x) i = 0 := by linarith
  have hzero := (sum_eq_zero_iff_of_nonneg (fun i _ => hc i)).mp hz
  have hcoord : (B c).equivFun (-x) = 0 := funext fun i => hzero i (mem_univ _)
  exact neg_eq_zero.mp ((B c).equivFun.injective (hcoord.trans (map_zero _).symm))

variable [Fintype ι]

private theorem face_sum (hm : Fintype.card ι = n + 1) {y : E} {f : Fin n → ι}
    (hf : Function.Injective f) (hy : ∀ j, ⟪y, v (f j)⟫ = 1)
    (i : ι) (hi : i ∉ Set.range f) :
    ⟪y, ∑ j, v j⟫ = ⟪y, v i⟫ + n ∧ ∀ j, j ≠ i → ⟪y, v j⟫ = 1 := by
  classical
  have hsub : univ.image f ⊆ univ.erase i := by
    intro j hj
    obtain ⟨k, _, rfl⟩ := mem_image.mp hj
    exact mem_erase.mpr ⟨fun he => hi ⟨k, he⟩, mem_univ _⟩
  have hcard : (univ.erase i).card = n := by simp [card_erase_of_mem, hm]
  have heq := eq_of_subset_of_card_le hsub (by rw [hcard, card_image_of_injective _ hf]; simp)
  have h (j) (hj : j ∈ univ.erase i) : ⟪y, v j⟫ = 1 := by
    rw [← heq] at hj
    obtain ⟨k, _, rfl⟩ := mem_image.mp hj
    exact hy k
  refine ⟨?_, fun j hj => h j (mem_erase.mpr ⟨hj, mem_univ _⟩)⟩
  rw [inner_sum, ← add_sum_erase _ _ (mem_univ i), sum_eq_card_nsmul h, hcard]
  simp

/-- A cone containing the antipode of a site omits that label, even for a
covering with repeated centres. -/
theorem SupportedFan.card_lower [Nonempty ι] (hs : SupportedFan v B) :
    n + 1 ≤ Fintype.card ι := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨y, _, ⟨f, hf, h⟩, hi, _⟩ := opposite hs (v i)
  have hsub : univ.image f ⊆ univ.erase i := by
    intro j hj
    obtain ⟨k, _, rfl⟩ := mem_image.mp hj
    exact mem_erase.mpr ⟨fun he => by rw [← he, h] at hi; norm_num at hi, mem_univ _⟩
  have hcard := card_le_card hsub
  rw [card_image_of_injective _ hf, card_erase_of_mem (mem_univ i), card_univ, card_univ,
    Fintype.card_fin] at hcard
  have : 0 < Fintype.card ι := Fintype.card_pos
  omega

/-- At the simplex threshold every supporting plane of a minimum covering
has the maximum possible normal length, and its omitted site is antipodal. -/
theorem SupportedFan.simplex [Nonempty ι] (hs : SupportedFan v B) (hc : UnitCapCover v r)
    (hr : r ≤ π) (hn : 0 < n) (hcos : (n : ℝ)⁻¹ ≤ cos r) (hm : Fintype.card ι = n + 1) :
    ∃ e : Fin (n+1) ≃ ι, SimplexGram (v ∘ e) := by
  classical
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have bound (y : E) (hy : ∀ j, ⟪y, v j⟫ ≤ 1) : ‖y‖ ≤ n := by
    obtain ⟨i, hi⟩ := hc.support hr y
    have h := (mul_le_mul_of_nonneg_right hcos (norm_nonneg y)).trans (hi.trans (hy i))
    simpa using (inv_mul_le_iff₀ hn').mp h
  have hsum : ∑ j, v j = 0 := by
    obtain ⟨y, hy, ⟨f, hf, h⟩, _, hz⟩ := opposite hs (∑ j, v j)
    have hns : ¬ Function.Surjective f := by
      intro hsurj
      have he := Fintype.card_le_of_surjective f hsurj
      rw [hm, Fintype.card_fin] at he
      omega
    obtain ⟨i, hi⟩ : ∃ i, i ∉ Set.range f := not_forall.mp hns
    apply hz
    rw [(face_sum hm hf h i hi).1]
    have habs := abs_real_inner_le_norm y (v i)
    rw [hc.1 i, mul_one] at habs
    linarith [(abs_le.mp habs).1, bound y hy]
  let e : Fin (n+1) ≃ ι := Fintype.equivOfCardEq (by simp [hm])
  refine ⟨e, fun i j => ?_⟩
  change ⟪v (e i), v (e j)⟫ = _
  split_ifs with he
  · rw [he, real_inner_self_eq_norm_sq, hc.1, one_pow]
  obtain ⟨y, hy, ⟨f, hf, h⟩, hi, _⟩ := opposite hs (v (e i))
  have hmiss : e i ∉ Set.range f := by
    rintro ⟨k, heq⟩
    rw [← heq, h] at hi
    norm_num at hi
  obtain ⟨hsum', hj⟩ := face_sum hm hf h (e i) hmiss
  rw [hsum, inner_zero_right] at hsum'
  have hz : y + (n : ℝ) • v (e i) = 0 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (bound y hy) 2
    have hnorm : ‖y + (n : ℝ) • v (e i)‖^2 ≤ 0 := by
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, hc.1, Real.norm_eq_abs,
        abs_of_pos hn']
      nlinarith only [hsq, hsum']
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (y + (n : ℝ) • v (e i))])
  have h := hj (e j) (fun h => he (e.injective h.symm))
  rw [eq_neg_of_add_eq_zero_left hz, inner_neg_left, real_inner_smul_left] at h
  field_simp
  linarith

variable [FiniteDimensional ℝ E] [Nonempty ι]

/-- The simplex endpoint of the covering theorem, with no analytic or
numerical hypotheses. -/
theorem UnitCapCover.simplex_endpoint (hc : UnitCapCover v r) (hd : finrank ℝ E = n)
    (hn : 3 ≤ n) (hr : r ∈ Set.Ioo 0 (π/2)) (hcos : cos r = (n : ℝ)⁻¹) :
    regularPrice n (capParameter n r) ≤ Fintype.card ι ∧
    (regularPrice n (capParameter n r) = Fintype.card ι ↔
      ∃ e : Fin (n+1) ≃ ι, SimplexGram (v ∘ e)) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hr' : r ≤ π := by linarith [hr.2, Real.pi_pos]
  have hp : 0 < cos r := by rw [hcos]; positivity
  obtain ⟨_, B, hs⟩ := hc.exists_supported_fan hr' hp hd (by omega)
  have hK : capParameter n r = 1 / n := by rw [capParameter, hcos]; field_simp
  rw [hK, regularPrice_one_div hn]
  refine ⟨by exact_mod_cast hs.card_lower, fun he => hs.simplex hc hr' (by omega) hcos.ge ?_, ?_⟩
  · exact_mod_cast he.symm
  · rintro ⟨e, _⟩
    rw [← Fintype.card_congr e, Fintype.card_fin]
    push_cast
    rfl

/-- The large-cap comparison reduced to the count estimate of Aquila and
the bound of Schejter with its cross-polytope equality case. No rounding of
the continuous parameter is needed. -/
theorem UnitCapCover.large_caps (hc : UnitCapCover v r) (hd : finrank ℝ E = n)
    (hn : 3 ≤ n) (hr : r ∈ Set.Ioo 0 (π/2)) (hk : capParameter n r ≤ 1)
    (hmono : StrictMonoOn (regularPrice n) (Set.Ioo 0 n))
    (hcount : ∀ K : ℝ, 1 / (n : ℝ) < K → K < 1 → regularPrice n K < n + n*K)
    (hsites : 1 / (n : ℝ) < capParameter n r →
      n + n * capParameter n r ≤ (Fintype.card ι : ℝ))
    (hcross : capParameter n r = 1 → Fintype.card ι = 2*n →
      ∃ e : Fin n × Bool ≃ ι, CrossPolytopeGram (v ∘ e)) :
    regularPrice n (capParameter n r) ≤ Fintype.card ι ∧
      (regularPrice n (capParameter n r) = Fintype.card ι → Extremal n v r) := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn₀ : 0 < (n : ℝ) := by linarith
  have hcos := Real.cos_pos_of_mem_Ioo (show r ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith [hr.1, Real.pi_pos], hr.2⟩)
  rcases lt_trichotomy (capParameter n r) (1/(n:ℝ)) with h | h | h
  · have hbase : (1 : ℝ)/n ∈ Set.Ioo (0 : ℝ) n :=
      ⟨by positivity, (one_div_lt_one_div_of_lt zero_lt_one hn').trans_le (by linarith)⟩
    have hlt := hmono (capParameter_bounds (by omega) hr) hbase h
    rw [regularPrice_one_div hn] at hlt
    obtain ⟨_, _, hs⟩ := hc.exists_supported_fan (by linarith [hr.2, Real.pi_pos]) hcos hd
      (by omega)
    have hm : (n : ℝ) + 1 ≤ Fintype.card ι := by exact_mod_cast hs.card_lower
    exact ⟨hlt.le.trans hm, fun he => ((hlt.trans_le hm).ne he).elim⟩
  · have hsq : cos r ^ 2 = ((n : ℝ)⁻¹)^2 := by
      apply mul_left_cancel₀ hn₀.ne'
      rw [← capParameter, h]
      field_simp
    have he : cos r = (n : ℝ)⁻¹ := by nlinarith [inv_pos.mpr hn₀]
    have hcase := hc.simplex_endpoint hd hn hr he
    exact ⟨hcase.1, fun heq => .inl ⟨he, hcase.2.mp heq⟩⟩
  · have hm := hsites h
    rcases hk.eq_or_lt with he | he
    · rw [he, regularPrice_one hn]
      rw [he, mul_one] at hm
      refine ⟨by linarith, fun heq => .inr ⟨?_, hcross he ?_⟩⟩
      · apply mul_left_cancel₀ hn₀.ne'
        rw [← capParameter, he, mul_inv_cancel₀ hn₀.ne']
      · exact_mod_cast heq.symm
    · have hlt := (hcount _ h he).trans_le hm
      exact ⟨hlt.le, fun heq => (hlt.ne heq).elim⟩

end SphericalCovering
