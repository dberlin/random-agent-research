module

public import Model
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Algebra.Polynomial.BigOperators

@[expose] public section
namespace Probes
noncomputable section
open Finset
open scoped Classical BigOperators

private theorem maskCharacter (L : Type) [Field L] [Algebra (ZMod 2) L] :
    ∃ (bit : L → Bool) (w : L), sg (bit 0) = 1 ∧ sg (bit w) = -1 ∧
      ∀ a b, sg (bit (a + b)) = sg (bit a) * sg (bit b) := by
  let e := Module.Free.chooseBasis (ZMod 2) L
  obtain ⟨i⟩ := e.index_nonempty
  let f := e.coord i
  have hi : f (e i) = 1 := by simp [f, Module.Basis.coord_apply]
  refine ⟨fun z => decide (f z = 1), e i, by simp [sg], by simp [sg, hi], ?_⟩
  intro a b
  have cases₂ : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hadd : (1 : ZMod 2) + 1 = 0 := by decide
  simp only [map_add]
  rcases cases₂ (f a) with ha | ha <;> rcases cases₂ (f b) with hb | hb <;>
    simp [sg, ha, hb, hadd]

variable {L : Type} [Field L] [Fintype L]

private theorem maskAverage (bit : L → Bool) (w : L)
    (hz : sg (bit 0) = 1) (hw : sg (bit w) = -1)
    (ha : ∀ a b, sg (bit (a + b)) = sg (bit a) * sg (bit b)) (z : L) :
    (𝔼 u : L, sg (bit (u * z))) = if z = 0 then 1 else 0 := by
  by_cases h : z = 0
  · simp [h, hz]
  rw [ite_eq_right h]
  have he : (𝔼 u : L, sg (bit (u * z))) = 𝔼 u : L, -sg (bit (u * z)) := by
    symm
    refine Fintype.expect_equiv (Equiv.addRight (w / z)) _ _ fun u => ?_
    simp [add_mul, div_mul_cancel₀ _ h, ha, hw]
  rw [expect_neg_distrib] at he
  linarith

private theorem maskRoots {B : ℕ} (hB : 4 ≤ B) (hl : Fintype.card L = B^12)
    {X : Type} (S : Finset X) (d : X → ℕ) (hd : ∀ x, d x ≤ B^10)
    (x : X) (hx : x ∈ S) (hiso : ∀ y ∈ S, y ≠ x → d x ≠ d y) :
    (𝔼 v : L, if (∑ y ∈ S, v ^ d y) = 0 then (1 : ℝ) else 0) ≤ 1 / (B : ℝ) := by
  let P : Polynomial L := ∑ y ∈ S, Polynomial.X ^ d y
  have hp : P ≠ 0 := by
    have hc : P.coeff (d x) = 1 := by
      unfold P
      rw [Polynomial.finsetSum_coeff, sum_eq_single_of_mem x hx]
      · exact Polynomial.coeff_X_pow_self _
      · intro y hy hne
        rw [Polynomial.coeff_X_pow, ite_eq_right (hiso y hy hne)]
    intro h
    simp [h] at hc
  have hdeg : P.natDegree ≤ B^10 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun y _ => ?_
    rw [Polynomial.natDegree_X_pow]
    exact hd y
  have hr : (univ.filter (fun v : L => (∑ y ∈ S, v ^ d y) = 0)).card ≤ B^10 := by
    refine (Polynomial.card_le_degree_of_subset_roots (p := P) ?_).trans hdeg
    intro v hv
    rw [Polynomial.mem_roots hp]
    simpa [Polynomial.IsRoot, P, Polynomial.eval_finsetSum] using (mem_filter.mp hv).2
  rw [Fintype.expect_eq_sum_div_card, sum_boole, hl]
  have hb : (1 : ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  have hb' : (0 : ℝ) < B := by linarith
  push_cast
  apply (div_le_div_iff₀ (by positivity) hb').mpr
  rw [one_mul, show (B : ℝ)^12 = (B : ℝ)^10 * B * B by ring]
  exact mul_le_mul_of_nonneg_right
    ((show (_ : ℝ) ≤ (B : ℝ)^10 by exact_mod_cast hr).trans
      (le_mul_of_one_le_right (by positivity) hb)) hb'.le

private theorem maskWalsh {X : Type} (S : Finset X) (d : X → ℕ)
    (bit : L → Bool) (w : L) (hz : sg (bit 0) = 1) (hw : sg (bit w) = -1)
    (ha : ∀ a b, sg (bit (a + b)) = sg (bit a) * sg (bit b)) :
    (𝔼 r : L × L, walsh S (fun y => bit (r.2 * r.1 ^ d y))) =
      𝔼 v : L, if (∑ y ∈ S, v ^ d y) = 0 then (1 : ℝ) else 0 := by
  rw [← univ_product_univ, expect_product]
  refine expect_congr rfl fun v _ => ?_
  rw [← maskAverage bit w hz hw ha]
  refine expect_congr rfl fun u _ => ?_
  simp only [walsh, mul_sum]
  induction S using Finset.induction_on with
  | empty => simp [hz]
  | @insert x s hx ih => rw [prod_insert hx, sum_insert hx, ha, ih]

theorem masks {B n : ℕ} (hB : 4 ≤ B) {K : Type} [Field K] [Fintype K]
    (hk : Fintype.card K = B^10)
    (hc : ∀ x y : Addr n, x ≠ y → (𝔼 t : K, if evalAddr t x = evalAddr t y then (1:ℝ) else 0) ≤ 1 / (B : ℝ)^9)
    (hpow : ∃ k : ℕ, B = 2^k) :
    ∃ (R : Type) (_ : Fintype R) (_ : Nonempty R) (M : R → Table (Addr n)),
      Fintype.card R ≤ B^34 ∧ (∀ r, ∃ t : K, Entry (M r) t) ∧ SparseBias M B := by
  obtain ⟨k, he⟩ := hpow
  have hk' : k ≠ 0 := by intro h; simp [h] at he; omega
  let F := GaloisField 2 (12*k)
  let : Fintype F := Fintype.ofFinite F
  have hf : Fintype.card F = B^12 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 (12*k) (by omega), he, ← pow_mul,
      Nat.mul_comm k 12]
  obtain ⟨bit, w, hz, hw, ha⟩ := maskCharacter F
  let idx := Fintype.equivFin K
  let d := fun (t : K) (x : Addr n) => (idx (evalAddr t x)).val
  let M : K × F × F → Table (Addr n) := fun r x => bit (r.2.2 * r.2.1 ^ d r.1 x)
  refine ⟨_, inferInstance, inferInstance, M, ?_, ?_, ?_⟩
  · rw [Fintype.card_prod, Fintype.card_prod, hk, hf, ← pow_add, ← pow_add]
  · exact fun r => ⟨r.1, fun z => bit (r.2.2 * r.2.1 ^ (idx z).val), fun _ => rfl⟩
  intro S hS hs
  obtain ⟨x, hx⟩ := hS
  let bad := fun (t : K) (y : Addr n) => if evalAddr t x = evalAddr t y then (1 : ℝ) else 0
  have hb : (1 : ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  have hb' : (0 : ℝ) < B := by linarith
  have hbad : (𝔼 t : K, ∑ y ∈ S.erase x, bad t y) ≤ 1 / (B : ℝ) := by
    rw [expect_sum_comm]
    refine (sum_le_sum (g := fun _ => 1 / (B : ℝ)^9)
      (fun y hy => hc x y (mem_erase.mp hy).1.symm)).trans ?_
    rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
    have hs' : ((S.erase x).card : ℝ) ≤ (B : ℝ)^3 := by
      exact_mod_cast (card_le_card (erase_subset x S)).trans hs
    apply (div_le_div_iff₀ (by positivity) hb').mpr
    rw [one_mul, show (B : ℝ)^9 = (B : ℝ)^3 * B * B^5 by ring]
    exact (mul_le_mul_of_nonneg_right hs' hb'.le).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hb))
  rw [← univ_product_univ, expect_product]
  refine (abs_expect_le _ _).trans ?_
  calc
    _ ≤ 𝔼 t : K, (1 / (B : ℝ) + ∑ y ∈ S.erase x, bad t y) := by
      apply expect_le_expect
      intro t _
      change |𝔼 r : F × F, walsh S (fun y => bit (r.2 * r.1 ^ d t y))| ≤ _
      rw [maskWalsh S (d t) bit w hz hw ha, abs_of_nonneg (expect_nonneg (by intros; split <;> norm_num))]
      have hn : ∀ y ∈ S.erase x, 0 ≤ bad t y := by intros; unfold bad; split <;> norm_num
      by_cases h : ∃ y ∈ S.erase x, evalAddr t x = evalAddr t y
      · obtain ⟨y, hy, heq⟩ := h
        have h1 := single_le_sum hn hy
        rw [show bad t y = 1 by simp [bad, heq]] at h1
        refine (expect_le univ_nonempty (a := (1 : ℝ)) (by intros; split <;> norm_num)).trans ?_
        exact h1.trans (le_add_of_nonneg_left (by positivity))
      · refine (maskRoots hB hf S (d t) (fun y => ?_) x hx ?_).trans
          (le_add_of_nonneg_right (sum_nonneg hn))
        · rw [← hk]; exact (idx (evalAddr t y)).isLt.le
        · intro y hy hne heq
          exact h ⟨y, mem_erase.mpr ⟨hne, hy⟩, idx.injective (Fin.ext heq)⟩
    _ ≤ 2 / (B : ℝ) := by
      rw [expect_add_distrib, Fintype.expect_const]
      exact (add_le_add_right hbad _).trans_eq (by ring)

end
end Probes
