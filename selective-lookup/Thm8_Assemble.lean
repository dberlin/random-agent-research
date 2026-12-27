module

public import Thm8_Cyl
public import Thm8_Tree

/-!
# Theorem 8: choosing the cylinder after seeing the table

Paper, "Choosing the cylinder after seeing the table". Given mask families `𝓕 m`
(exact masks with `m` rows) such that every read pattern of size at most `t` misses
some mask, refine every decoder leaf by a mask missing its probes and fix all other
bits. The pieces are whole cylinders; the weighted Cauchy–Schwarz inequality
(`selectedFiber_correlation_sq_le`) and the maximum bound over each family give
`Corr² ≤ E W₀ · n · ∑_m e^{B'} (2k_m - 1)^m e^m b^(-m)`.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

namespace ReadPrice

open Finset Real
open scoped Classical BigOperators

noncomputable section

variable {b B : ℕ}

/-- Zero the free bits: the canonical representative of a cylinder. -/
def canon (ω : Mask b B) (x : Tuple b B) : Tuple b B :=
  fun i j => if ω.free (i, j) then false else x i j

theorem canon_mem_cyl (ω : Mask b B) (x : Tuple b B) : canon ω x ∈ cyl ω x := by
  rw [mem_cyl]; intro i j hf; simp [canon, hf]

theorem canon_eq_of_mem {ω : Mask b B} {x y : Tuple b B} (h : y ∈ cyl ω x) :
    canon ω y = canon ω x := by
  rw [mem_cyl] at h
  funext i j
  by_cases hf : ω.free (i, j)
  · simp [canon, hf]
  · simp [canon, hf, h i j hf]

/-- The square of a cylinder polynomial is dominated by the family maximum. -/
theorem fiberZ_sq_le_famMax {ι : Type*} (F : Finset ι) (c : ι → Finset (Word b) → ℝ) {k : ℕ}
    (hk : k ≠ 0) {ω : ι} (hω : ω ∈ F) (Z : (Word b → Bool) → ℝ)
    (hZ : ∀ g, Z g = poly (c ω) g) (g : Word b → Bool) : Z g ^ 2 ≤ famMax F c k g := by
  rw [hZ]; exact sq_le_famMax F c hk hω g

/-- The coefficients of the cylinder polynomial of the mask `ω` at the point `x`. -/
def cylCoeff {n : ℕ} (W : Tuple b B → ℝ) (enc : Tuple b B → Fin n) (u : Fin n) (x : Tuple b B)
    (ω : Mask b B) : Finset (Word b) → ℝ :=
  zCoeff (cyl ω x) ω.1 W enc u

theorem corr_sq_le_family (hb : 2 ≤ b) (hB : 1 ≤ B) (t : ℕ) (S : Finset ℕ) (𝓕 : ℕ → Finset (Mask b B))
    (hex : ∀ m, ∀ ω ∈ 𝓕 m, ω.Exact (ellOf b) ∧ ω.1.card = m)
    (hcov : ∀ P : Finset (Pos b B), P.card ≤ t →
      ∃ m ∈ S, ∃ ω ∈ 𝓕 m, ∀ p ∈ P, ¬ ω.free p)
    (k : ℕ → ℕ) (hk : ∀ m, 1 ≤ k m) (B' : ℝ) (hsize : ∀ m, ((𝓕 m).card : ℝ) ≤ exp (B' * k m))
    {n : ℕ} (enc : Tuple b B → Fin n) (dec : Table b → Fin n → ProbeTree (Pos b B))
    (hdepth : ∀ g u, (dec g u).depth ≤ t) :
    corr enc dec ^ 2 ≤ (𝔼 x, weight0 b B (ellOf b) (nOf b B) x) *
      (n * ∑ m ∈ S, exp B' * (2 * k m - 1) ^ m * (exp m / (b : ℝ) ^ m)) := by
  have hWpos : ∀ x, 0 < (weight0 b B (ellOf b) (nOf b B)) x := weight0_pos b B _ _ (by omega)
  -- the mask choice
  have hchoose : ∀ P : Finset (Pos b B), ∃ ω : Mask b B, P.card ≤ t →
      ∃ m ∈ S, ω ∈ 𝓕 m ∧ ∀ p ∈ P, ¬ ω.free p := by
    intro P
    by_cases hP : P.card ≤ t
    · obtain ⟨m, hm, ω, hω, hav⟩ := hcov P hP
      exact ⟨ω, fun _ => ⟨m, hm, hω, hav⟩⟩
    · exact ⟨(∅, fun _ => ∅), fun h => absurd h hP⟩
  choose cm hcm using hchoose
  let μ : Table b → Fin n → Tuple b B → Mask b B := fun g u x => cm ((dec g u).probes (bits x))
  have hμ : ∀ g u x, ∃ m ∈ S, μ g u x ∈ 𝓕 m ∧
      ∀ p ∈ (dec g u).probes (bits x), ¬ (μ g u x).free p := fun g u x =>
    hcm _ ((ProbeTree.probes_card_le _ _).trans (hdepth g u))
  -- invariance on the cylinder of a leaf
  have hinv : ∀ g u x y, y ∈ cyl (μ g u x) x →
      (dec g u).probes (bits y) = (dec g u).probes (bits x) ∧
      (dec g u).eval (bits y) = (dec g u).eval (bits x) := by
    intro g u x y hy
    have hag : ∀ p ∈ (dec g u).probes (bits x), bits y p = bits x p := by
      intro p hp
      obtain ⟨_, _, _, hav⟩ := hμ g u x
      exact (mem_cyl.mp hy) p.1 p.2 (hav p hp)
    exact ⟨ProbeTree.probes_congr _ _ _ hag, ProbeTree.eval_congr _ _ _ hag⟩
  let owner : Table b → Fin n → Tuple b B → Mask b B × Tuple b B :=
    fun g u x => (μ g u x, canon (μ g u x) x)
  let C : Mask b B × Tuple b B → Finset (Tuple b B) := fun j => cyl j.1 j.2
  have hownC : ∀ g u x, C (owner g u x) = cyl (μ g u x) x := fun g u x =>
    cyl_eq_of_mem (canon_mem_cyl _ _)
  have hpart : ∀ g u j, j ∈ univ.image (owner g u) → ∀ x, x ∈ C j ↔ owner g u x = j := by
    intro g u j hj x
    obtain ⟨x', -, rfl⟩ := mem_image.mp hj
    constructor
    · intro hx
      rw [hownC] at hx
      have hμeq : μ g u x = μ g u x' := by
        simp only [μ]; rw [(hinv g u x' x hx).1]
      simp only [owner, hμeq]
      rw [canon_eq_of_mem hx]
    · intro hx
      rw [← hx, hownC]
      exact mem_cyl_self _ _
  have hpin : ∀ j : Mask b B × Tuple b B, ∀ x ∈ C j, ∀ i ∉ j.1.1, x i = j.2 i := by
    intro j x hx i hi
    funext jj
    exact (mem_cyl.mp hx) i jj (fun h => hi h.1)
  let predict : Table b → Fin n → Mask b B × Tuple b B → Bool :=
    fun g u j => (dec g u).eval (bits j.2)
  have hpred : ∀ g x, predict g (enc x) (owner g (enc x) x) = (dec g (enc x)).eval (bits x) := by
    intro g x
    exact (hinv g (enc x) x _ (canon_mem_cyl _ _)).2
  have hmain := selectedFiber_correlation_sq_le C (fun j => j.1.1) (fun j => j.2) hpin (weight0 b B (ellOf b) (nOf b B)) hWpos enc
    (fun g u => univ.image (owner g u)) owner (fun g u x => mem_image_of_mem _ (mem_univ x))
    hpart predict
  simp only [hpred] at hmain
  -- left side
  have hleft : corr enc dec ^ 2 ≤ (𝔼 g, |𝔼 x, tableSign ((dec g (enc x)).eval (bits x)) *
      ∏ i, tableSign (g (x i))|) ^ 2 := by
    unfold corr lookupSign
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_expect_le _ _) 2
  -- right side: rewrite the partition sum as an average over sampled points
  have hpiece : ∀ g u, ∑ j ∈ univ.image (owner g u), fiberMass (C j) *
      fiberZ (C j) j.1.1 (weight0 b B (ellOf b) (nOf b B)) enc u g ^ 2 =
      𝔼 x, fiberZ (cyl (μ g u x) x) (μ g u x).1 (weight0 b B (ellOf b) (nOf b B)) enc u g ^ 2 := by
    intro g u
    have h := fiberPartition_expect C (univ.image (owner g u)) (owner g u)
      (fun x => mem_image_of_mem _ (mem_univ x)) (hpart g u)
      (fun j _ => fiberZ (C j) j.1.1 (weight0 b B (ellOf b) (nOf b B)) enc u g ^ 2)
    have hne : ∀ j ∈ univ.image (owner g u), (C j).Nonempty := by
      intro j hj
      obtain ⟨x, -, rfl⟩ := mem_image.mp hj
      exact ⟨x, (hpart g u _ hj x).mpr rfl⟩
    rw [sum_congr rfl fun j hj => by rw [expect_const (hne j hj)]] at h
    rw [h]
    refine expect_congr rfl fun x _ => ?_
    rw [hownC]
  -- domination by the family maxima
  have hdom : ∀ g u x, fiberZ (cyl (μ g u x) x) (μ g u x).1 (weight0 b B (ellOf b) (nOf b B)) enc u g ^ 2 ≤
      ∑ m ∈ S, famMax (𝓕 m) (cylCoeff (weight0 b B (ellOf b) (nOf b B)) enc u x) (k m) g := by
    intro g u x
    obtain ⟨m, hm, hω, _⟩ := hμ g u x
    refine le_trans ?_ (single_le_sum (f := fun m => famMax (𝓕 m) (cylCoeff (weight0 b B (ellOf b) (nOf b B)) enc u x) (k m) g)
      (fun m _ => famMax_nonneg _ _ _ g) hm)
    exact fiberZ_sq_le_famMax (𝓕 m) (cylCoeff (weight0 b B (ellOf b) (nOf b B)) enc u x) (by have := hk m; omega) hω _
      (fun g => fiberZ_eq_sum _ _ _ _ _ g) g
  have hfam : ∀ u x m, m ∈ S → 𝔼 g, famMax (𝓕 m) (cylCoeff (weight0 b B (ellOf b) (nOf b B)) enc u x) (k m) g ≤
      exp B' * (2 * k m - 1) ^ m * (exp m / (b : ℝ) ^ m) := by
    intro u x m _
    have hK0 : (0 : ℝ) ≤ exp m / (b : ℝ) ^ m := div_nonneg (exp_pos _).le (by positivity)
    have h1 : ∀ ω ∈ 𝓕 m, ∀ T : Finset (Word b), m < T.card → cylCoeff (weight0 b B (ellOf b) (nOf b B)) enc u x ω T = 0 := by
      intro ω hω T hT
      have := (cyl_zCoeff hb hB (hex m ω hω).1 x enc u).1 T
      rw [(hex m ω hω).2] at this
      exact this hT
    have h2 : ∀ ω ∈ 𝓕 m, ∑ T, cylCoeff (weight0 b B (ellOf b) (nOf b B)) enc u x ω T ^ 2 ≤ exp m / (b : ℝ) ^ m := by
      intro ω hω
      have := (cyl_zCoeff hb hB (hex m ω hω).1 x enc u).2
      rw [(hex m ω hω).2] at this
      exact this
    have key := expect_famMax_le (𝓕 m) (cylCoeff (weight0 b B (ellOf b) (nOf b B)) enc u x) m
      (k m) (hk m) (exp m / (b : ℝ) ^ m) B' hK0 h1 h2 (hsize m)
    convert key using 2
    congr 1
    exact Subsingleton.elim _ _
  have hright : (𝔼 g, ∑ u, ∑ j ∈ univ.image (owner g u), fiberMass (C j) *
      fiberZ (C j) j.1.1 (weight0 b B (ellOf b) (nOf b B)) enc u g ^ 2) ≤
      n * ∑ m ∈ S, exp B' * (2 * k m - 1) ^ m * (exp m / (b : ℝ) ^ m) := by
    simp only [hpiece]
    calc (𝔼 g, ∑ u, 𝔼 x, fiberZ (cyl (μ g u x) x) (μ g u x).1 (weight0 b B (ellOf b) (nOf b B)) enc u g ^ 2)
        ≤ 𝔼 g, ∑ u : Fin n, 𝔼 x : Tuple b B,
            ∑ m ∈ S, famMax (𝓕 m) (cylCoeff (weight0 b B (ellOf b) (nOf b B)) enc u x) (k m) g :=
          expect_le_expect fun g _ => sum_le_sum fun u _ => expect_le_expect fun x _ => hdom g u x
      _ = ∑ u : Fin n, 𝔼 x : Tuple b B, ∑ m ∈ S,
            𝔼 g, famMax (𝓕 m) (cylCoeff (weight0 b B (ellOf b) (nOf b B)) enc u x) (k m) g := by
          rw [expect_sum_comm]
          refine sum_congr rfl fun u _ => ?_
          rw [expect_comm]
          refine expect_congr rfl fun x _ => ?_
          rw [expect_sum_comm]
      _ ≤ ∑ _u : Fin n, 𝔼 _x : Tuple b B, ∑ m ∈ S,
            exp B' * (2 * k m - 1) ^ m * (exp m / (b : ℝ) ^ m) :=
          sum_le_sum fun u _ => expect_le_expect fun x _ => sum_le_sum fun m hm => hfam u x m hm
      _ = _ := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, expect_const univ_nonempty]
  have hWexp : 0 ≤ 𝔼 x, (weight0 b B (ellOf b) (nOf b B)) x := expect_nonneg fun x _ => (hWpos x).le
  calc corr enc dec ^ 2 ≤ _ := hleft
    _ ≤ _ := by convert hmain
    _ ≤ _ := mul_le_mul_of_nonneg_left (by convert hright) hWexp

end

end ReadPrice

end SelectiveLookup
