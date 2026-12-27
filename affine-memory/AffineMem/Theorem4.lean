module

public import AffineMem.PeriodSource
public import AffineMem.Attain

/-! # Theorem 4 (prescribed divisibility of attaining lengths) -/

@[expose] public section

namespace AffineMemory

open Finset Module

/-- The parameters: `b = ⌈t⌉ - 1`, `δ = t - b`, and `d`, `ℓ`, `m` with `r` coprime to `m d`,
`0 < 1 - tℓ/d < δ/2` and `2^m ≥ d + ℓ`. -/
theorem exists_params {t : ℝ} (ht : 0 < t) {r : ℕ} (hr : 2 ≤ r) :
    ∃ b d ℓ m : ℕ, 0 < t - b ∧ t - b ≤ 1 ∧ 0 < d ∧ 0 < ℓ ∧ 0 < m ∧ Nat.Coprime r (m * d) ∧
      d + ℓ ≤ 2 ^ m ∧ 0 < 1 - t * ℓ / d ∧ 1 - t * ℓ / d < (t - b) / 2 := by
  obtain ⟨b, hb⟩ : ∃ b, ⌈t⌉₊ = b + 1 := ⟨⌈t⌉₊ - 1, by have := Nat.ceil_pos.2 ht; omega⟩
  have hb1 : t ≤ b + 1 := by have := Nat.le_ceil t; rw [hb] at this; exact_mod_cast this
  have hb0 : (b : ℝ) < t := Nat.lt_ceil.1 (by omega)
  have hδ : 0 < t - b := by linarith
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  obtain ⟨i, hi⟩ := exists_nat_gt (2 * t / (t - b))
  let d := 1 + r * i
  have hd : 0 < d := by simp only [d]; omega
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hdi : (i : ℝ) ≤ d := by
    have : i ≤ d := by simp only [d]; nlinarith
    exact_mod_cast this
  have hdδ : 1 < (d : ℝ) / t * ((t - b) / 2) := by
    have h1 : 2 * t / (t - b) < d := hi.trans_le hdi
    rw [div_lt_iff₀ hδ] at h1
    rw [div_mul_div_comm, lt_div_iff₀ (by positivity)]
    linarith
  have hdt : 0 < (d : ℝ) / t := by positivity
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ⌈(d : ℝ) / t⌉₊ = ℓ + 1 :=
    ⟨⌈(d : ℝ) / t⌉₊ - 1, by have := Nat.ceil_pos.2 hdt; omega⟩
  have hℓ1 : (d : ℝ) / t ≤ ℓ + 1 := by
    have := Nat.le_ceil ((d : ℝ) / t); rw [hℓ] at this; exact_mod_cast this
  have hℓ0 : (ℓ : ℝ) < (d : ℝ) / t := Nat.lt_ceil.1 (by omega)
  have hlow : (d : ℝ) / t * (1 - (t - b) / 2) < ℓ := by linarith
  have hℓpos : 0 < ℓ := by
    have : (0 : ℝ) < ℓ := lt_of_le_of_lt (mul_nonneg hdt.le (by linarith)) hlow
    exact_mod_cast this
  let m := 1 + r * (d + ℓ)
  refine ⟨b, d, ℓ, m, hδ, by linarith, hd, hℓpos, by simp only [m]; omega, ?_, ?_, ?_, ?_⟩
  · refine Nat.Coprime.mul_right ?_ ?_
    · simp only [m]; simp
    · simp only [d]; simp
  · have : d + ℓ ≤ m := by simp only [m]; nlinarith
    exact this.trans (Nat.lt_two_pow_self).le
  · have : t * ℓ / d < 1 := by
      rw [div_lt_one hdr]
      rw [lt_div_iff₀ ht] at hℓ0; linarith
    linarith
  · have : 1 - (t - b) / 2 < t * ℓ / d := by
      rw [lt_div_iff₀ hdr]
      have := mul_lt_mul_of_pos_left hlow ht
      have e : t * ((d : ℝ) / t * (1 - (t - b) / 2)) = (1 - (t - b) / 2) * d := by field_simp
      rwa [e] at this
    linarith

section Main

variable {r b d ℓ m : ℕ}
  (P : (Fin (d + ℓ) → Fin m → ZMod 2) →ₗ[ZMod 2] (Fin d → Fin m → ZMod 2))

theorem psW_zero : ∀ j, 0 < j → j < psn r b d ℓ + 1 → psW r b d ℓ m j = 0 := by
  intro j _ h; unfold psW; rw [ite_eq_right (by omega)]

theorem psW_last : psW r b d ℓ m (psn r b d ℓ + 1) = m * d := by
  unfold psW; rw [ite_eq_left rfl]

/-- Lower bounds for all chains: at least `N v`, and at least `N v + c` when `r ∤ N`. -/
theorem ps_lower (hP : IsMDS P) (hr : 2 ≤ r) (hd : 0 < d) (hℓ : 0 < ℓ)
    (hco : Nat.Coprime r (m * d)) {a t β γ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hta : t = a / (1 - a))
    (hβ : β = 1 - t * ℓ / d) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hγ : γ = (t - b) - ((r : ℝ) + 1) / r * β) (hγ0 : 0 < γ) (hγ1 : γ < 1) (N : ℕ) :
    (((N : ℝ) * (t * (finrank (ZMod 2) (psC (r := r) (b := b) P) : ℝ) - γ * (m * d : ℕ)) : ℝ) :
        EReal) ≤ costA (ENNReal.ofReal a) (psC (r := r) (b := b) P) (psW r b d ℓ m) N ∧
    (¬ r ∣ N →
      (((N : ℝ) * (t * (finrank (ZMod 2) (psC (r := r) (b := b) P) : ℝ) - γ * (m * d : ℕ)) +
        min β (min (1 - γ) γ) * stabEps r : ℝ) : EReal) ≤
          costA (ENNReal.ofReal a) (psC (r := r) (b := b) P) (psW r b d ℓ m) N) := by
  have ht : 0 ≤ t := by rw [hta]; exact div_nonneg ha0.le (by linarith)
  have hcast : 2 ^ (N * psW r b d ℓ m (psn r b d ℓ + 1)) = 2 ^ (N * (m * d)) := by rw [psW_last]
  -- the three nonnegative residuals
  have main : ∀ e : ℝ, (∀ R : Blocks (κN N (psκ r b d ℓ m)) → ℝ, IsLaw R →
      ∀ (Z : Fin (r + 1) → Blocks (κN N (psκ r b d ℓ m)) → (Fin N → Fin d → Fin m → ZMod 2))
        (g : (Fin (r + 1) → Fin N → Fin d → Fin m → ZMod 2) → Fin (2 ^ (N * (m * d)))),
        (∀ y, R y ≠ 0 → ∑ i, Z i y = 0) →
        Hr R (fun y => g fun i => Z i y) ≤ Hr R (fun y i => Z i y) →
        e ≤ β * (∑ i, Hr R (Z i) - ((r : ℝ) + 1) / r * Hr R (fun y i => Z i y)) +
          (1 - γ) * (Hr R (fun y i => Z i y) - Hr R (fun y => g fun i => Z i y)) +
          γ * ((N * (m * d) : ℕ) - Hr R (fun y => g fun i => Z i y))) →
      (((N : ℝ) * (t * (finrank (ZMod 2) (psC (r := r) (b := b) P) : ℝ) - γ * (m * d : ℕ)) + e : ℝ) :
        EReal) ≤ costA (ENNReal.ofReal a) (psC (r := r) (b := b) P) (psW r b d ℓ m) N := by
    intro e he
    refine costA_last_cut (psC P) psW_zero psψ psψ_injective (psψ_spec P) ha0 ha1 N ?_
    intro R hR hs f
    obtain ⟨Z, g, hZ, hg, hle⟩ := ps_entropy P hP hd hℓ hR hs
      (fun z => Fin.cast hcast (f z)) (δ := t - b) rfl hβ hβ0.le hβ1 ht hγ
    have h1 := he R hR Z g hZ hg
    rw [Hr_injective (R := R) (fun y => f (y (Fin.last (psn r b d ℓ)).castSucc))
      (Fin.cast_injective hcast)] at hle
    rw [← hta]
    linarith
  have hrp : 0 < r := by omega
  constructor
  · have := main 0 fun R hR Z g hZ hg => by
      have h1 := nine hR hrp Z hZ
      have h2 := Hr_label_le' hR (fun y => g fun i => Z i y)
      have t1 := mul_nonneg hβ0.le (sub_nonneg.2 h1)
      have t2 := mul_nonneg (by linarith : 0 ≤ 1 - γ) (sub_nonneg.2 hg)
      have t3 := mul_nonneg hγ0.le (sub_nonneg.2 h2)
      linarith
    rwa [add_zero] at this
  · intro hN
    refine main _ fun R hR Z g hZ hg => ?_
    have h1 := nine hR hrp Z hZ
    have h2 := Hr_label_le' hR (fun y => g fun i => Z i y)
    have t1 := mul_nonneg hβ0.le (sub_nonneg.2 h1)
    have t2 := mul_nonneg (by linarith : 0 ≤ 1 - γ) (sub_nonneg.2 hg)
    have t3 := mul_nonneg hγ0.le (sub_nonneg.2 h2)
    set c := min β (min (1 - γ) γ) with hc
    have c1 : c ≤ β := min_le_left _ _
    have c2 : c ≤ 1 - γ := (min_le_right _ _).trans (min_le_left _ _)
    have c3 : c ≤ γ := (min_le_right _ _).trans (min_le_right _ _)
    have hcpos : 0 < c := lt_min hβ0 (lt_min (by linarith) hγ0)
    by_contra hcon
    push Not at hcon
    refine hN (hco.dvd_of_dvd_mul_right (stability hr hR Z hZ g ?_ ?_ ?_))
    · refine le_of_mul_le_mul_left ?_ hcpos
      have := mul_le_mul_of_nonneg_right c1 (sub_nonneg.2 h1)
      linarith
    · refine le_of_mul_le_mul_left ?_ hcpos
      have := mul_le_mul_of_nonneg_right c2 (sub_nonneg.2 hg)
      linarith
    · refine le_of_mul_le_mul_left ?_ hcpos
      have := mul_le_mul_of_nonneg_right c3 (sub_nonneg.2 h2)
      linarith

/-- `Φ` of the mixture `r⁻¹ δ_C + (1 - r⁻¹) δ_0`. -/
theorem ps_Phi_le (hr : 2 ≤ r) (hd : 0 < d) {t β γ : ℝ} (ht : 0 ≤ t)
    (hβ : β = 1 - t * ℓ / d) (hγ : γ = (t - b) - ((r : ℝ) + 1) / r * β) :
    Phi t (psC (r := r) (b := b) P) (psW r b d ℓ m) (mixLaw (psC P) (1 / r)) ≤
      t * (finrank (ZMod 2) (psC (r := r) (b := b) P) : ℝ) - γ * (m * d : ℕ) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hK : ((m * (r * d + (r + 1) * ℓ) : ℕ) : ℝ) ≤
      (finrank (ZMod 2) (psC (r := r) (b := b) P) : ℝ) := by
    exact_mod_cast ps_finrank (r := r) (b := b) P
  set K := (finrank (ZMod 2) (psC (r := r) (b := b) P) : ℝ)
  push_cast at hK
  have hK' := mul_le_mul_of_nonneg_left hK (by positivity : 0 ≤ (1 + t) / r)
  -- the identity behind the choice of parameters
  have key : (1 + t) / r * ((m : ℝ) * (r * d + (r + 1) * ℓ)) + (1 - γ) * (m * d) =
      1 / r * (((r : ℝ) + 1) * (d + ℓ) * m + (b + 2) * (r * (d * m))) := by
    rw [hγ, hβ]; field_simp; ring
  have hlast : Fintype.card (psκ r b d ℓ m (Fin.last (psn r b d ℓ + 1))) = r * (d * m) := by
    rw [Fintype.card_fin, ← size_iL]
  refine Phi_mix_le (psC P) psψ (psψ_spec P) _ (by positivity) ?_ ?_
  · rw [ps_card, psW_last]
    push_cast
    have e : t * ((1 - 1 / (r : ℝ)) * K) + (1 / r * (((r : ℝ) + 1) * (d + ℓ) * m +
        (b + 2) * (r * (d * m)) - K) - m * d) = t * K - (1 + t) / r * K +
        1 / r * (((r : ℝ) + 1) * (d + ℓ) * m + (b + 2) * (r * (d * m))) - m * d := by ring
    rw [e, ← key]
    linarith
  · rw [ps_card, hlast]
    push_cast
    have e : t * ((1 - 1 / (r : ℝ)) * K) + 1 / r * (((r : ℝ) + 1) * (d + ℓ) * m +
        (b + 2) * (r * (d * m)) - r * (d * m) - K) = t * K - (1 + t) / r * K +
        1 / r * (((r : ℝ) + 1) * (d + ℓ) * m + (b + 2) * (r * (d * m))) - m * d := by
      field_simp; ring
    rw [e, ← key]
    linarith

end Main

/-- **Theorem 4.**  For each order `0 < a < 1` and integer `r ≥ 2` there is a binary linear source with
block sizes `n_i`, and budgets with exactly one positive entry `w_{j₀}`, such that
`A_N = N L` if and only if `r ∣ N`, the same holds for `A_N^aff`, and on nonmultiples the total excess
`A_N - N L` lies between two positive constants (so the normalized excess is `Θ(1/N)`). -/
theorem theorem4_period {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {r : ℕ} (hr : 2 ≤ r) :
    ∃ (s : ℕ) (n : Fin s → ℕ) (C : Submodule (ZMod 2) (Blocks fun i => Fin (n i))) (w : ℕ → ℕ)
      (j₀ : ℕ), 1 ≤ j₀ ∧ j₀ ≤ s - 1 ∧ 0 < w j₀ ∧ (∀ j, j ≠ j₀ → w j = 0) ∧
      (∀ N : ℕ, 1 ≤ N → (costA (ENNReal.ofReal a) C w N =
        (((N : ℝ) * limitL (a / (1 - a)) C w : ℝ) : EReal) ↔ r ∣ N)) ∧
      (∀ N : ℕ, 1 ≤ N → (costAaff (ENNReal.ofReal a) C w N =
        (((N : ℝ) * limitL (a / (1 - a)) C w : ℝ) : EReal) ↔ r ∣ N)) ∧
      ∃ c c' : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N → ¬ r ∣ N →
        (((N : ℝ) * limitL (a / (1 - a)) C w + c : ℝ) : EReal) ≤ costA (ENNReal.ofReal a) C w N ∧
        costA (ENNReal.ofReal a) C w N ≤
          (((N : ℝ) * limitL (a / (1 - a)) C w + c' : ℝ) : EReal) := by
  set t := a / (1 - a) with hta
  have ht : 0 < t := div_pos ha0 (by linarith)
  obtain ⟨b, d, ℓ, m, hδ0, hδ1, hd, hℓ, hm, hco, hq, hβ0, hβ2⟩ := exists_params ht hr
  obtain ⟨P, hP⟩ := exists_MDS (d := d) (ℓ := ℓ) hm.ne' hq
  set β := 1 - t * ℓ / d with hβ
  set γ := (t - b) - ((r : ℝ) + 1) / r * β with hγ
  have hr0 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hA : ((r : ℝ) + 1) / r ≤ 3 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hA1 : 0 < ((r : ℝ) + 1) / r := by positivity
  have hβ1 : β ≤ 1 := by linarith
  have hγ0 : 0 < γ := by
    have := mul_le_mul_of_nonneg_right hA hβ0.le
    rw [hγ]; linarith
  have hγ1 : γ < 1 := by have := mul_pos hA1 hβ0; rw [hγ]; linarith
  let C := psC (r := r) (b := b) P
  let w := psW r b d ℓ m
  set v := t * (finrank (ZMod 2) (psC (r := r) (b := b) P) : ℝ) - γ * (m * d : ℕ) with hv
  have hlow := ps_lower (r := r) (b := b) P hP hr hd hℓ hco ha0 ha1 hta hβ hβ0 hβ1 hγ hγ0 hγ1
  have hPhi := ps_Phi_le (r := r) (b := b) P hr hd ht.le hβ hγ
  have hr1 : (1 : ℝ) / r ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hr2 : (0 : ℝ) ≤ 1 / r := by positivity
  have hL : limitL t C w = v :=
    le_antisymm ((limitL_le_Phi C w t (mixLaw_isLawOn C hr2 hr1)).trans hPhi)
      (le_limitL_of_costA C w ha0 ha1 fun N _ => (hlow N).1)
  set c := min β (min (1 - γ) γ) * stabEps r with hc
  have hcpos : 0 < c := mul_pos (lt_min hβ0 (lt_min (by linarith) hγ0)) (stabEps_pos hr)
  -- attaining lengths
  have hatt : ∀ N : ℕ, 1 ≤ N → r ∣ N →
      costA (ENNReal.ofReal a) C w N = (((N : ℝ) * v : ℝ) : EReal) ∧
      costAaff (ENNReal.ofReal a) C w N = (((N : ℝ) * v : ℝ) : EReal) := by
    rintro N hN ⟨z, hz⟩
    have h1 : limitLN N t C w ≤ v := (limitLN_le_Phi C w t hN (mixLaw_isLawOnN C hr2 hr1 (z := z)
      (by rw [hz]; push_cast; field_simp))).trans hPhi
    have h2 : costAaff (ENNReal.ofReal a) C w N ≤ (((N : ℝ) * v : ℝ) : EReal) := by
      rw [costAaff_eq C w ha0 ha1 hN, EReal.coe_le_coe_iff]
      exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg N)
    exact ⟨le_antisymm ((costA_le_costAaff C w _ N).trans h2) (hlow N).1,
      le_antisymm h2 ((hlow N).1.trans (costA_le_costAaff C w _ N))⟩
  have hgap : ∀ N : ℕ, ¬ r ∣ N →
      (((N : ℝ) * v : ℝ) : EReal) < costA (ENNReal.ofReal a) C w N := fun N hN =>
    lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 (by linarith)) ((hlow N).2 hN)
  refine ⟨psn r b d ℓ + 2, psSize r b d ℓ m, C, w, psn r b d ℓ + 1, by omega, by omega, ?_, ?_, ?_,
    ?_, c, (1 + t) * max (((psn r b d ℓ + 2 : ℕ) : ℝ) - 1 - t) 0 / (psn r b d ℓ + 2 : ℕ) *
      (finrank (ZMod 2) C : ℝ), hcpos, ?_⟩
  · change 0 < psW r b d ℓ m (psn r b d ℓ + 1)
    rw [psW_last]; positivity
  · intro j hj
    exact ite_eq_right hj
  · intro N hN
    rw [hL]
    exact ⟨fun h => by by_contra hc; exact (hgap N hc).ne' h, fun h => (hatt N hN h).1⟩
  · intro N hN
    rw [hL]
    exact ⟨fun h => by
      by_contra hc
      exact ((hgap N hc).trans_le (costA_le_costAaff C w _ N)).ne' h, fun h => (hatt N hN h).2⟩
  · intro N hN hdvd
    refine ⟨by rw [hL]; exact (hlow N).2 hdvd, ?_⟩
    exact (costA_le_costAaff C w _ N).trans (theorem2_limit C w ha0 ha1 (by omega) hN).2

end AffineMemory
