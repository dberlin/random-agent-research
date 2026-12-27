module

public import PachCapBasic
public import PachLeverage

/-! Leverage of the degree `m/2` symmetric tensor. Grouping ordered tuples by
multiset retains the binomial dimension, rather than the ordered tensor dimension. -/

@[expose] public section

namespace PachSelection

open Finset

variable {d m : ℕ}

noncomputable def capDimension (d m : ℕ) : ℝ := Nat.choose (d + m / 2 - 1) (m / 2)

/-- The full degree-`s` monomial column, indexed by multisets of coordinates. -/
noncomputable def capTensor (s : ℕ) (x : Fin d → ℝ) (u : Sym (Fin d) s) : ℝ :=
  ((u : Multiset (Fin d)).map x).prod

theorem capTensor_smul (s : ℕ) (c : ℝ) (x : Fin d → ℝ) (u : Sym (Fin d) s) :
    capTensor s (c • x) u = c ^ s * capTensor s x u := by
  have h (t : Multiset (Fin d)) : (t.map (c • x)).prod = c ^ t.card * (t.map x).prod := by
    induction t using Multiset.induction_on with
    | empty => simp
    | cons i t ih =>
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, ih,
        Multiset.card_cons, pow_succ, Pi.smul_apply, smul_eq_mul]
      ring
  simpa only [capTensor, Sym.card_coe] using h u

private theorem tensor_linear (s : ℕ) (L : (Fin d → ℝ) →ₗ[ℝ] ℝ) :
    ∃ b : Sym (Fin d) s → ℝ, ∀ x, b ⬝ᵥ capTensor s x = L x ^ s := by
  classical
  let a := fun i => L (Pi.basisFun ℝ (Fin d) i)
  have hl (x : Fin d → ℝ) : L x = ∑ i, a i * x i := by
    have h := congrArg L ((Pi.basisFun ℝ (Fin d)).sum_repr x)
    simpa only [a, map_sum, map_smul, Pi.basisFun_repr, smul_eq_mul, mul_comm] using h.symm
  let q := fun f : Fin s → Fin d => Sym.mk (List.ofFn f : Multiset (Fin d))
    (show (List.ofFn f : Multiset (Fin d)).card = s by simp)
  refine ⟨fun u => ∑ f ∈ univ.filter (fun f => q f = u), ∏ k, a (f k), fun x => ?_⟩
  have h : (∑ i, a i * x i) ^ s = ∑ f : Fin s → Fin d, ∏ k, a (f k) * x (f k) := by
    simpa using Fintype.prod_sum (fun (_ : Fin s) (i : Fin d) => a i * x i)
  rw [hl, h, ← sum_fiberwise univ q, dotProduct]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun f hf => ?_
  rw [← (mem_filter.mp hf).2, prod_mul_distrib]
  simp [capTensor, q, List.map_ofFn, List.prod_ofFn, Function.comp_def]

/-- The profile bounds every homogeneous polynomial on the rows, regardless of
linear dependencies between monomial columns. -/
theorem exists_tensorProfile {I : Type*} [Fintype I] (p : I → ℝ) (v : I → Fin d → ℝ)
    (hp : ∀ j, 0 < p j) (m : ℕ) :
    ∃ ℓ : I → ℝ, (∀ j, 0 ≤ ℓ j) ∧ (∑ j, p j * ℓ j) ≤ capDimension d m ∧
      ∀ (b : Sym (Fin d) (m / 2) → ℝ) j,
        (b ⬝ᵥ capTensor (m / 2) (v j)) ^ 2 ≤ ℓ j *
          ∑ k, p k * (b ⬝ᵥ capTensor (m / 2) (v k)) ^ 2 := by
  classical
  obtain ⟨ℓ, hℓ, hcost, hval⟩ := exists_cofactorLeverage p (fun j => capTensor (m / 2) (v j))
    (fun j => (hp j).le)
  refine ⟨ℓ, hℓ, ?_, fun b j => hval b j (hp j)⟩
  simpa only [Sym.card_sym_eq_multichoose, Fintype.card_fin, Nat.multichoose_eq,
    capDimension] using hcost

/-- A single profile works for all linear forms, including determinants with every
possible choice of the other rows. It also works for every tensor coefficient vector. -/
theorem exists_tensorLeverage {I : Type*} [Fintype I] (p : I → ℝ) (v : I → Fin d → ℝ)
    (hp : ∀ j, 0 < p j) (he : Even m) :
    ∃ ℓ : I → ℝ, (∀ j, 0 ≤ ℓ j) ∧ (∑ j, p j * ℓ j) ≤ capDimension d m ∧
      ∀ (L : (Fin d → ℝ) →ₗ[ℝ] ℝ) j,
        |L (v j)| ^ m ≤ ℓ j * ∑ k, p k * |L (v k)| ^ m := by
  obtain ⟨ℓ, hℓ, hcost, hval⟩ := exists_tensorProfile p v hp m
  refine ⟨ℓ, hℓ, hcost, fun L j => ?_⟩
  obtain ⟨b, hb⟩ := tensor_linear (m / 2) L
  simpa only [hb, ← pow_mul, Nat.div_mul_cancel he.two_dvd, he.pow_abs] using hval b j

noncomputable def capDetForm (M : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    (Fin d → ℝ) →ₗ[ℝ] ℝ where
  toFun x := (M.updateRow i x).det
  map_add' := Matrix.det_updateRow_add M i
  map_smul' := Matrix.det_updateRow_smul M i

/-- Markov's inequality applied to the common tensor profile. -/
theorem exists_leverageGood {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → ℝ) (v : I → Fin d → ℝ)
    (hp : ∀ j, 0 < p j) (he : Even m) {C : ℝ} (hC : 1 < C) (i : Fin d) :
    ∃ good : Finset I, (∑ j ∈ univ \ good, p j) ≤ 1 / C ^ 2 ∧
      ∀ j ∈ good, ∀ M : Matrix (Fin d) (Fin d) ℝ,
        |(M.updateRow i (v j)).det| ^ m ≤ (C ^ 2 * capDimension d m) *
          ∑ k, p k * |(M.updateRow i (v k)).det| ^ m := by
  classical
  obtain ⟨ℓ, hℓ, hcost, hval⟩ := exists_tensorLeverage p v hp he
  let B := C ^ 2 * capDimension d m
  let good := univ.filter fun j => ℓ j ≤ B
  refine ⟨good, ?_, fun j hj M => (hval (capDetForm M i) j).trans ?_⟩
  · have hpos : 0 < capDimension d m := by
      unfold capDimension
      have hd := i.isLt
      exact_mod_cast Nat.choose_pos (by omega : m / 2 ≤ d + m / 2 - 1)
    have hC0 : 0 < C := by linarith
    rw [le_div_iff₀ (pow_pos hC0 2)]
    apply (mul_le_mul_iff_left₀ hpos).mp
    rw [one_mul, mul_assoc, sum_mul]
    refine le_trans (sum_le_sum (g := fun j => p j * ℓ j) ?_) (le_trans ?_ hcost)
    · intro j hj
      exact mul_le_mul_of_nonneg_left (le_of_not_ge fun h => (mem_sdiff.mp hj).2
        (mem_filter.mpr ⟨mem_univ _, h⟩)) (hp j).le
    · exact sum_le_sum_of_subset_of_nonneg (subset_univ (univ \ good)) fun j _ _ =>
        mul_nonneg (hp j).le (hℓ j)
  · exact mul_le_mul_of_nonneg_right (mem_filter.mp hj).2
      (sum_nonneg fun k _ => mul_nonneg (hp k).le (pow_nonneg (abs_nonneg _) _))

variable {ι : Fin d → Type*} [∀ i, Fintype (ι i)] {p : ∀ i, ι i → ℝ}
  {v : ∀ i, ι i → Fin d → ℝ}

/-- Replace the deterministic rows one at a time by independent random rows.
The leverage hypotheses need hold only at the row being replaced. -/
theorem successive_leverage (hp : ∀ i j, 0 ≤ p i j) (hsum : ∀ i, ∑ j, p i j = 1)
    {B : ℝ} (hB : 0 ≤ B) (Y : Matrix (Fin d) (Fin d) ℝ)
    (hlev : ∀ i (M : Matrix (Fin d) (Fin d) ℝ),
      |(M.updateRow i (Y i)).det| ^ m ≤ B * ∑ j, p i j * |(M.updateRow i (v i j)).det| ^ m) :
    |Y.det| ^ m ≤ B ^ d * capZ p v m := by
  let M := fun (S : Finset (Fin d)) (J : ∀ i, ι i) =>
    Matrix.of fun i => if i ∈ S then v i (J i) else Y i
  let P := fun J : ∀ i, ι i => ∏ i, p i (J i)
  let F := fun S => ∑ J, P J * |(M S J).det| ^ m
  have step (S : Finset (Fin d)) (i : Fin d) (hi : i ∉ S) :
      F S ≤ B * F (insert i S) := by
    let f := fun J => |(M (insert i S) J).det| ^ m
    change F S ≤ B * ∑ J, P J * f J
    rw [show (∑ J, P J * f J) = _ from (cap_resample hsum i f).symm, mul_sum]
    refine sum_le_sum fun J _ => ?_
    rw [mul_left_comm B]
    refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun _ _ => hp _ _)
    have hy : (M S J).updateRow i (Y i) = M S J := by
      have he : Y i = M S J i := by ext k; simp [M, hi]
      rw [he, Matrix.updateRow_eq_self]
    have hv (j : ι i) : (M S J).updateRow i (v i j) =
        M (insert i S) (Function.update J i j) := by
      ext k l
      by_cases h : k = i
      · subst k; simp [M]
      · simp [M, h]
    simpa only [hy, hv] using hlev i (M S J)
  have main (S : Finset (Fin d)) : |Y.det| ^ m ≤ B ^ S.card * F S := by
    induction S using Finset.induction_on with
    | empty =>
      have he (J) : M ∅ J = Y := by ext k l; simp [M]
      simp only [F, he, ← sum_mul, P, sum_frameProduct hsum, card_empty, pow_zero, one_mul, le_refl]
    | @insert i S hi ih =>
      rw [card_insert_of_notMem hi, pow_succ, mul_assoc]
      exact ih.trans (mul_le_mul_of_nonneg_left (step S i hi) (pow_nonneg hB _))
  simpa [F, M, P, capZ, capWeight] using main univ

end PachSelection

end
