import RenyiEntropy

/-!
# Conditioning on a frequency packet (consequence of Theorem 13)

For an affine restriction `g z = f (A z + b)` and a packet `a + W^⊥` of frequencies, `dim W = j`,
of positive spectral mass, the conditional squared Walsh law has Rényi entropy at most
`log₂ r + j + 512 · 2^j / √δ`. The function `z ↦ ∑_{w ∈ W} χ_a(w) g(z + w)` is a combination
of `2^j` affine pullbacks of `f` whose spectral law is the conditional law.
-/

namespace AffineCoverRank.Renyi
open Finset Real
open AffineCoverRank.RectangleSpectrum
noncomputable section
variable {n m : ℕ}

/-- A character sums over a subspace to its size or to zero. -/
lemma sum_chi_subspace (W : Submodule (ZMod 2) (Cube m)) [Fintype W] (v : Cube m)
    [Decidable (∀ w ∈ W, dot v w = 0)] :
    ∑ w : W, chi v (w : Cube m) =
      if ∀ w ∈ W, dot v w = 0 then (Fintype.card W : ℝ) else 0 := by
  split_ifs with h
  · have h1 : ∀ w : W, chi v (w : Cube m) = 1 := fun w => by simp [chi, h w w.2, sgn]
    simp [h1]
  · push Not at h
    obtain ⟨w0, hw0, hne⟩ := h
    have h1 : chi v w0 = -1 := by
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      have : dot v w0 = 1 := (zmod2_cases _).resolve_left hne
      simp [chi, this, sgn, h10]
    have hshift : ∑ w : W, chi v ((w + ⟨w0, hw0⟩ : W) : Cube m) = ∑ w : W, chi v (w : Cube m) :=
      Fintype.sum_equiv (Equiv.addRight (⟨w0, hw0⟩ : W)) _ _ (fun w => rfl)
    have hneg : ∑ w : W, chi v ((w + ⟨w0, hw0⟩ : W) : Cube m) = -∑ w : W, chi v (w : Cube m) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun w _ => ?_
      rw [Submodule.coe_add, chi_add_right, h1]
      ring
    linarith

open Classical in
/-- **Conditioning on a frequency packet.** -/
theorem renyi_packet (f : Cube n → ℝ) (X Y : Finset (Cube n)) {δ : ℝ} (hδ : 0 < δ)
    (h1 : δ ≤ 1) (floor : ∀ z, δ * 2 ^ n ≤ ((X.filter fun x => x + z ∈ Y).card : ℝ))
    (A : Cube m →ₗ[ZMod 2] Cube n) (b : Cube n) (g : Cube m → ℝ)
    (hg : ∀ z, g z = f (A z + b)) (W : Submodule (ZMod 2) (Cube m)) (j : ℕ)
    (hj : Module.finrank (ZMod 2) W = j) (a : Cube m) :
    let Pk : Finset (Cube m) := univ.filter fun u => ∀ w ∈ W, dot (u + a) w = 0
    let mass : ℝ := ∑ u ∈ Pk, spectralLaw g u
    let pc : Cube m → ℝ := fun u => if u ∈ Pk then spectralLaw g u / mass else 0
    let β := min δ (1 / 2)
    let θ := √β / 32
    let q := 1 / (1 + θ)
    let r := (tbl f X Y).rank
    0 < mass → renyi q pc ≤ Real.logb 2 r + j + 512 * 2 ^ j / √δ := by
  intro Pk mass pc β θ q r hmass
  let _ : Fintype W := Fintype.ofFinite W
  have hcard : Fintype.card W = 2 ^ j := by rw [Flats.dim_card W]; exact congrArg _ hj
  let g' : Cube m → ℝ := fun z => ∑ w : W, chi a (w : Cube m) * f (A z + (A (w : Cube m) + b))
  have hg' (z : Cube m) : g' z = ∑ w : W, chi a (w : Cube m) * g (z + w) :=
    sum_congr rfl fun w _ => by rw [hg, map_add, add_assoc]
  have hPk (u : Cube m) : u ∈ Pk ↔ ∀ w ∈ W, dot (u + a) w = 0 := by simp [Pk]
  have hw (u : Cube m) : walsh g' u =
      walsh g u * (if u ∈ Pk then (Fintype.card W : ℝ) else 0) := by
    have hs := sum_chi_subspace W (u + a)
    have hif : (if u ∈ Pk then (Fintype.card W : ℝ) else 0) =
        if ∀ w ∈ W, dot (u + a) w = 0 then (Fintype.card W : ℝ) else 0 :=
      if_congr (hPk u) rfl rfl
    rw [hif, ← hs]
    change ∑ z, g' z * chi u z = _
    simp_rw [hg', sum_mul]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun w _ => ?_
    have ht := row_transform g u (w : Cube m)
    calc ∑ z, chi a (w : Cube m) * g (z + w) * chi u z
        = chi a (w : Cube m) * ∑ t, chi u t * g (t + w) := by
          rw [mul_sum]; exact sum_congr rfl fun z _ => by ring
      _ = _ := by rw [ht, chi_add_left]; ring
  -- total and packet energies
  set Tot := ∑ v, walsh g v ^ 2 with hTot
  set SPk := ∑ v ∈ Pk, walsh g v ^ 2 with hSPk
  have hmass_eq : mass = SPk / Tot := by
    show ∑ u ∈ Pk, spectralLaw g u = _
    unfold spectralLaw
    rw [← sum_div]
  have hTot0 : Tot ≠ 0 := by
    intro h0
    rw [hmass_eq, h0, div_zero] at hmass
    exact lt_irrefl _ hmass
  have hTotpos : 0 < Tot :=
    lt_of_le_of_ne (sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hTot0)
  have hSPkpos : 0 < SPk := by
    rw [hmass_eq] at hmass
    exact (div_pos_iff_of_pos_right hTotpos).mp hmass
  have hWpos : (0 : ℝ) < Fintype.card W := by rw [hcard]; positivity
  have hsum' : ∑ v, walsh g' v ^ 2 = (Fintype.card W : ℝ) ^ 2 * SPk := by
    simp_rw [hw]
    rw [hSPk, mul_sum, ← sum_filter_add_sum_filter_not univ (fun v => v ∈ Pk)]
    have hz : ∑ v ∈ univ.filter (fun v => ¬ v ∈ Pk),
        (walsh g v * (if v ∈ Pk then (Fintype.card W : ℝ) else 0)) ^ 2 = 0 :=
      sum_eq_zero fun v hv => by
        simp only [(mem_filter.mp hv).2, ↓reduceIte]; ring
    rw [hz, add_zero]
    have hf : univ.filter (fun v => v ∈ Pk) = Pk := by ext v; simp
    rw [hf]
    exact sum_congr rfl fun v hv => by simp only [hv, ↓reduceIte]; ring
  have hlaw : spectralLaw g' = pc := by
    funext u
    show walsh g' u ^ 2 / ∑ v, walsh g' v ^ 2 = if u ∈ Pk then spectralLaw g u / mass else 0
    rw [hsum', hw]
    by_cases hu : u ∈ Pk
    · simp only [hu, ↓reduceIte]
      rw [hmass_eq]
      unfold spectralLaw
      rw [← hTot]
      field_simp
    · simp [hu]
  have hne : g' ≠ 0 := by
    intro h0
    have hz : ∑ v, walsh g' v ^ 2 = 0 := by
      rw [h0]
      simp [walsh]
    rw [hsum'] at hz
    have : 0 < (Fintype.card W : ℝ) ^ 2 * SPk := by positivity
    linarith
  have hf : f ≠ 0 := by
    rintro rfl
    exact hne (funext fun z => by simp [g'])
  have hr : 1 ≤ r := (spectral_entropy_rank f hf X Y hδ h1 floor).1
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have main := (renyi_affine_pullbacks f X Y hδ h1 floor (fun _ : W => A)
    (fun w : W => A (w : Cube m) + b) (fun w : W => chi a (w : Cube m)) g'
    (fun z => rfl) hne).2
  rw [hlaw, hcard] at main
  refine main.trans (le_of_eq ?_)
  push_cast
  rw [Real.logb_mul (by positivity) hr0.ne', Real.logb_pow,
    Real.logb_self_eq_one one_lt_two]
  ring

#print axioms renyi_packet
end
end AffineCoverRank.Renyi
