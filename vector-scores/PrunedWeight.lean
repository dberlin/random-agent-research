module

public import Prop9

@[expose] public section

namespace VectorScores

open Finset
open scoped Classical

namespace Rep

variable {V I B : Type} [Fintype I] (R : Rep V Empty I B Empty)

/-- With no ternary scores we may delete every gate outside the binary union. -/
noncomputable def prune : Rep V Empty R.unionMid B Empty where
  bottom := R.bottom
  midBot i := R.midBot i
  midIn i := R.midIn i
  midOff i := R.midOff i
  midAcc i := R.midAcc i
  binMid b i := R.binMid b i
  binBot := R.binBot
  binIn := R.binIn
  binOff := R.binOff
  terMid d := d.elim
  terBot := R.terBot
  terIn := R.terIn
  terOff := R.terOff
  table := R.table

theorem prune_score [Fintype V] (b : B) (x : V → Bool) :
    R.prune.binScore b x = R.binScore b x := by
  let f (i : I) := R.binMid b i * bitv (R.mid i x)
  have h : (∑ i : R.unionMid, f i) = ∑ i, f i := by
    calc _ = ∑ i ∈ R.unionMid, f i := sum_attach _ _
      _ = ∑ i, f i := by
        apply sum_subset (subset_univ _)
        intro i _ hi
        have hzero : (fun b => R.binMid b i) = 0 := by simpa [unionMid] using hi
        exact mul_eq_zero_of_left (congrFun hzero b) _
  unfold binScore
  change R.binOff b + (∑ i : R.unionMid, f i) + _ + _ = _
  rw [h]
  rfl

theorem prune_per_score (b : B) : (R.prune.oddMid b).card ≤ (R.oddMid b).card := by
  refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩

private theorem in_union {i : I} (hi : i ∈ R.unionMid) : (fun b => R.binMid b i) ≠ 0 :=
  (mem_filter.mp hi).2

theorem prune_total [Fintype B] {M : ℕ} (hm : ∀ b, (R.oddMid b).card ≤ M) :
    Fintype.card R.unionMid ≤ Fintype.card B * M := by
  rw [Fintype.card_coe]
  have hsub : R.unionMid ⊆ univ.biUnion R.oddMid := by
    intro i hi
    by_contra h
    exact R.in_union hi (funext fun b => by
      by_contra hb
      exact h (mem_biUnion.mpr ⟨b, mem_univ _, mem_filter.mpr ⟨mem_univ _, hb⟩⟩))
  calc _ ≤ (univ.biUnion R.oddMid).card := card_le_card hsub
    _ ≤ ∑ b, (R.oddMid b).card := card_biUnion_le
    _ ≤ ∑ _ : B, M := sum_le_sum fun b _ => hm b
    _ = _ := by simp

end Rep

/-- Proposition 9 with simultaneous per-score and total middle-gate costs. -/
theorem proposition9_pruned (ℓ p : ℕ) (hp : 1 ≤ p) :
    ∃ (I B : Type) (_ : Fintype I) (_ : Fintype B)
      (R : Rep (Fin 3 × Fin ℓ) Empty I B Empty) (dec : (B → ZMod 2) → ℕ),
      (Fintype.card B : ℝ) ≤ 2 * (ℓ : ℝ) / (2 ^ p - 1) + 2 * p ∧
      (∀ b, (R.oddMid b).card ≤ 12 ^ 2 ^ p) ∧
      Fintype.card I ≤ Fintype.card B * 12 ^ 2 ^ p ∧
      ∀ x, dec (fun b => R.binScore b x) = directWeight x := by
  obtain ⟨I, B, _, _, R, dec, hb, hm, hd⟩ := proposition9 ℓ p hp
  exact ⟨R.unionMid, B, inferInstance, inferInstance, R.prune, dec, hb,
    fun b => (R.prune_per_score b).trans (hm b), R.prune_total hm,
    fun x => by simp only [Rep.prune_score, hd]⟩

private theorem square_small (p : ℕ) : p ^ 2 ≤ 4 * 2 ^ p := by
  have h : p ≤ 2 * 2 ^ (p / 2) := by
    have : p / 2 < 2 ^ (p / 2) := Nat.lt_two_pow_self
    omega
  calc _ ≤ (2 * 2 ^ (p / 2)) ^ 2 := Nat.pow_le_pow_left h 2
    _ = 4 * 2 ^ (p / 2 * 2) := by rw [mul_pow, ← pow_mul]; norm_num
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

private theorem choose_scale {C h : ℕ} (hC : 18 ≤ C) (hh : 8 * C ^ 3 + 1 ≤ h) :
    ∃ p : ℕ, 1 ≤ p ∧ C * h < 2 ^ p ∧ 2 ^ p ≤ 2 * C * h ∧ C * p ≤ h := by
  have h₀ : 0 < C * h := Nat.mul_pos (by omega) (by omega)
  let p := Nat.size (C * h)
  have hp : 0 < p := Nat.size_pos.mpr h₀
  have hu : 2 ^ p ≤ 2 * C * h := by
    have h₁ : 2 ^ (p - 1) ≤ C * h := Nat.lt_size.mp (by change p - 1 < p; omega)
    calc 2 ^ p = 2 ^ (p - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hp]
      _ ≤ C * h * 2 := Nat.mul_le_mul_right _ h₁
      _ = _ := by ring
  refine ⟨p, hp, Nat.lt_size_self _, hu, ?_⟩
  have hsq : (C * p) ^ 2 ≤ h ^ 2 := by
    calc _ = C ^ 2 * p ^ 2 := mul_pow _ _ _
      _ ≤ C ^ 2 * (4 * (2 * C * h)) :=
        Nat.mul_le_mul_left _ ((square_small p).trans (Nat.mul_le_mul_left _ hu))
      _ = 8 * C ^ 3 * h := by ring
      _ ≤ h * h := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  nlinarith

/-- For every fixed positive score fraction, the directly supplied words of length
`8h²` admit a polynomial-size middle layer (polynomial in `n = 2^h`). -/
theorem proposition9_polynomial (ε : ℝ) (hε : 0 < ε) :
    ∃ A h₀ : ℕ, ∀ h : ℕ, h₀ ≤ h →
      ∃ (I B : Type) (_ : Fintype I) (_ : Fintype B)
        (R : Rep (Fin 3 × Fin (8 * h ^ 2)) Empty I B Empty) (dec : (B → ZMod 2) → ℕ),
        (Fintype.card B : ℝ) ≤ ε * h ∧ Fintype.card I ≤ (2 ^ h) ^ A ∧
        ∀ x, dec (fun b => R.binScore b x) = directWeight x := by
  let C := 18 + ⌈18 / ε⌉₊
  have hC : 18 ≤ C := by unfold C; omega
  have hC' : (18 : ℝ) ≤ C := by exact_mod_cast hC
  have hc : (0 : ℝ) < C := by linarith
  have hεC : 18 ≤ (C : ℝ) * ε := by
    apply (div_le_iff₀ hε).mp
    exact (Nat.le_ceil _).trans (by unfold C; push_cast; linarith)
  refine ⟨1 + 8 * C, 8 * C ^ 3 + 1, fun h hh => ?_⟩
  obtain ⟨p, hp, hlo, hup, hcp⟩ := choose_scale hC hh
  obtain ⟨I, B, _, _, R, dec, hb, _, hi, hd⟩ := proposition9_pruned (8 * h ^ 2) p hp
  have hh' : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have ht : (C : ℝ) * h + 1 ≤ (2 : ℝ) ^ p := by
    exact_mod_cast (show C * h + 1 ≤ 2 ^ p from hlo)
  have hcp' : (C : ℝ) * p ≤ h := by exact_mod_cast hcp
  have hB : (C : ℝ) * Fintype.card B ≤ 18 * h := by
    push_cast at hb
    have hlow : (0 : ℝ) < 2 ^ p - 1 := by nlinarith
    have hdiv : (C : ℝ) * (2 * (8 * (h : ℝ) ^ 2) / (2 ^ p - 1)) ≤ 16 * h := by
      rw [← mul_div_assoc, div_le_iff₀ hlow]
      nlinarith [mul_le_mul_of_nonneg_left ht hh'.le]
    linarith [mul_le_mul_of_nonneg_left hb hc.le]
  have hb' : Fintype.card B ≤ h := by
    have h' : (Fintype.card B : ℝ) ≤ h := by
      nlinarith [mul_le_mul_of_nonneg_right hC' (Nat.cast_nonneg (α := ℝ) (Fintype.card B))]
    exact_mod_cast h'
  refine ⟨I, B, inferInstance, inferInstance, R, dec, ?_, hi.trans ?_, hd⟩
  · apply le_of_mul_le_mul_left _ hc
    nlinarith [mul_le_mul_of_nonneg_right hεC hh'.le]
  calc Fintype.card B * 12 ^ 2 ^ p ≤ 2 ^ h * (2 ^ 4) ^ (2 * C * h) :=
          Nat.mul_le_mul (hb'.trans Nat.lt_two_pow_self.le)
            ((Nat.pow_le_pow_left (by decide : 12 ≤ 2 ^ 4) _).trans
              (Nat.pow_le_pow_right (by decide) hup))
    _ = (2 ^ h) ^ (1 + 8 * C) := by
      rw [← pow_mul, ← pow_add, ← pow_mul]; congr 1; ring

end VectorScores
