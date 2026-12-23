import BasisTransport
import FlatGluing
import LiteralCharge
import LightLoad
import HeavyCount
import ProjectionPacking
import Spectrum
import Bounds

namespace AffineCoverRank.Flats
open Real Finset
noncomputable section
variable {n s : ℕ} {δ B : ℝ}

private theorem in_coordinates (f : Cube n → ℝ) (hf : f ≠ 0) (X Y : Finset (Cube n))
    (J : Fin s → Finset (Fin n)) (b : Fin s → Cube n) (hs : 1 ≤ s)
    (pieces : ∀ x : Cube n, x ∈ X ↔ ∃ i, ∀ j ∈ J i, x j = b i j)
    (overlap : ∀ x : Cube n, ((univ.filter fun i => ∀ j ∈ J i, x j = b i j).card : ℝ) ≤ B)
    (hδ : 0 < δ) (h1 : δ ≤ 1)
    (floor : ∀ z, δ * 2 ^ n ≤ ((X.filter fun x => x + z ∈ Y).card : ℝ)) :
    let R := logb 2 (2 * (tbl f X Y).rank / δ)
    logb 2 (sp f) ≤ 81 / δ * R * logb 2 (2 + B * max 1 (s / R)) ∧
      ∀ H : ℝ, 0 < H → s ≤ H * logb 2 (sp f) →
        logb 2 (sp f) ≤ 2 * (81 / δ) * (logb 2 (2 + B * max 1 H) + logb 2 (81 / δ) + 2) * R := by
  intro R
  have hB : 1 ≤ B := by
    let i : Fin s := ⟨0,hs⟩
    refine le_trans ?_ (overlap (b i))
    exact_mod_cast card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,fun _ _ => rfl⟩⟩
  have hS : (wsupp f).Nonempty := card_pos.mp (Nat.pos_of_ne_zero fun e => hf (zero_of_sp e))
  have hr : 1 ≤ ((tbl f X Y).rank : ℝ) := by
    exact_mod_cast (spectral_entropy_rank f hf X Y hδ h1 floor).1
  have hR : 1 ≤ R := by
    have two : (2:ℝ) ≤ 2 * (tbl f X Y).rank / δ := (le_div_iff₀ hδ).mpr (by linarith)
    simpa only [logb_self_eq_one (by norm_num : (1:ℝ) < 2)] using
      logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) two
  let _ : Nonempty (Fin s) := ⟨⟨0,hs⟩⟩
  choose! own hown using fun x hx => (pieces x).mp hx
  let O := fun i => X.filter fun x => own x = i
  let a := fun i => ((O i).card : ℝ) / 2^n
  have owns (i) (x) (hx : x ∈ O i) : ∀ j ∈ J i, x j = b i j := by
    obtain ⟨hx,eq⟩ := mem_filter.mp hx
    rw [← eq]; exact hown x hx
  have ha (i) : 0 ≤ a i := by unfold a; positivity
  have ha1 : ∑ i, a i ≤ 1 := by
    have count : ∑ i, ((O i).card : ℝ) = (X.card : ℝ) := by
      calc
        _ = ∑ i, ∑ x ∈ X, if own x = i then (1 : ℝ) else 0 :=
          sum_congr rfl fun i _ => (sum_boole _ _).symm
        _ = _ := by rw [sum_comm]; simp
    rw [show ∑ i, a i = (∑ i, ((O i).card : ℝ)) / 2^n from (sum_div ..).symm,
      count, div_le_iff₀ (by positivity), one_mul, ← card_cube]
    exact Nat.cast_le.mpr (card_le_univ _)
  have mass (i) : a i * 2 ^ (J i).card ≤ 1 := by
    have sub : O i ⊆ univ.filter fun x : Cube n => ∀ j ∈ J i, x j = b i j :=
      fun x hx => mem_filter.mpr ⟨mem_univ _,owns i x hx⟩
    have h := (Nat.mul_le_mul_right (2 ^ (J i).card) (card_le_card sub)).trans_eq
      (literal_count (J i) (b i))
    unfold a
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast h
  let c := literalLoad J a
  have hc (j) : 0 ≤ c j := sum_nonneg fun i _ => ha i
  have light (E : ℝ) (hE : 1 ≤ E) : ∑ j ∈ univ.filter (fun j => c j ≤ E / s), c j ≤
      (⌈2 * logb 2 (3 * B * E)⌉₊ : ℝ) + 6 := light_load J b a hs hE hB ha ha1 mass overlap
  let D := max 1 (s / R)
  have hD : 1 ≤ D := le_max_left _ _
  have sp : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s from hs)
  have heavy := heavy_count c sp hD hB hc light
  have covers : ∀ x ∈ X, ∃ i, x ∈ O i := fun x hx => ⟨own x,mem_filter.mpr ⟨hx,rfl⟩⟩
  have whole := fun i x h => (pieces x).mpr ⟨i,h⟩
  have raw := projection_packing (wsupp f) c hδ hR hc (light D hD) heavy hS
    (literal_charge f hS X Y J b O covers owns whole hδ floor)
  have main := coordinate_arith hδ h1 hR sp.le hB raw
  refine ⟨main,fun H hH budget => ?_⟩
  have hK := logb_nonneg (by norm_num : (1:ℝ) < 2)
    (show 1 ≤ ((wsupp f).card : ℝ) by exact_mod_cast card_pos.mpr hS)
  exact (div_le_iff₀ (by linarith : 0 < R)).mp (coordinate_poly hδ h1 hR hB hH hK sp.le budget main)

/-- Theorem 3, including its polynomial-rank regime. A single arbitrary linear
coordinate system works for all pieces. No owners or projection bounds are given. -/
theorem coordinate_rank (f : Cube n → ℝ) (hf : f ≠ 0) (X Y : Finset (Cube n))
    (e : Cube n ≃ₗ[ZMod 2] Cube n) (J : Fin s → Finset (Fin n)) (b : Fin s → Cube n)
    (hs : 1 ≤ s) (pieces : ∀ x, x ∈ X ↔ ∃ i, ∀ j ∈ J i, e x j = b i j)
    (overlap : ∀ x, ((univ.filter fun i => ∀ j ∈ J i, e x j = b i j).card : ℝ) ≤ B)
    (hδ : 0 < δ) (h1 : δ ≤ 1)
    (floor : ∀ z, δ * 2 ^ n ≤ ((X.filter fun x => x + z ∈ Y).card : ℝ)) :
    let R := logb 2 (2 * (tbl f X Y).rank / δ)
    logb 2 (sp f) ≤ 81 / δ * R * logb 2 (2 + B * max 1 (s / R)) ∧
      ∀ H : ℝ, 0 < H → s ≤ H * logb 2 (sp f) →
        logb 2 (sp f) ≤ 2 * (81 / δ) * (logb 2 (2 + B * max 1 H) + logb 2 (81 / δ) + 2) * R := by
  obtain ⟨hspec,hrank,hfloor⟩ := transport_basis f X Y e floor
  have hg : (fun x => f (e.symm x)) ≠ 0 := by
    intro h; apply hf; funext x; simpa using congrFun h (e x)
  have hx (x : Cube n) : x ∈ X.image e ↔ ∃ i, ∀ j ∈ J i, x j = b i j := by
    obtain ⟨y,rfl⟩ := e.surjective x
    constructor
    · intro hy
      obtain ⟨z,hz,eq⟩ := mem_image.mp hy
      exact (pieces y).mp (e.injective eq ▸ hz)
    · exact fun h => mem_image.mpr ⟨y,(pieces y).mpr h,rfl⟩
  have hv (x : Cube n) : ((univ.filter fun i => ∀ j ∈ J i, x j = b i j).card : ℝ) ≤ B := by
    simpa using overlap (e.symm x)
  have h := in_coordinates _ hg _ _ J b hs hx hv hδ h1 hfloor
  rwa [hspec,hrank] at h

end
end AffineCoverRank.Flats
