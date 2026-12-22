import Tree
import Agreement

/-!
# The sum-diagonal projection and the lower bound of Theorem 4

On `𝔽₂^d × 𝔽₂^d` the sum-diagonal average of a matrix is `proj M z = 2^(-d) ∑ x, M x (x + z)`.

* `wc_proj`: for `M(x,y) = ⟨a(x), b(y)⟩` the Walsh coefficients are `∑_k â_k(u) b̂_k(u)`.
* `parseval_wc`: `∑_u ĝ(u)² = 2^(-d) ∑_x g(x)²`.
* `proj_bound` (inequality (3.3)): `A(proj M)² ≤ (E_x ‖a(x)‖²)(E_y ‖b(y)‖²)`.
* `proj_xor`: `proj` of `H(x + y)` is `H`; `xor_fact`: `H(x+y)` factors with both bounds `A(H)`,
  so `γ₂(H(x+y)) ≤ A(H)`; with `proj_bound` this gives the identity `γ₂ = A` for XOR matrices.
* `agreement_leaves` (the lower bound of Theorem 4, conditional on the stack condition): a valid
  tree with unit root on `𝔽₂^d × 𝔽₂^d`, each of whose leaves vanishes off the kernel of some
  `A_i` (that is, off the pairs agreeing in coordinate `i`), has at least `16 · 9^t` leaves.
-/

namespace Gamma2Protocols

open Finset

variable {d : ℕ}

/-- The sum-diagonal average `P_M(z) = 2^(-d) ∑_x M(x, x + z)`. -/
noncomputable def proj (M : Cube d → Cube d → ℝ) (z : Cube d) : ℝ :=
  ((2:ℝ) ^ d)⁻¹ * ∑ x, M x (x + z)

lemma cube_add_cancel (x z : Cube d) : x + (x + z) = z := by
  rw [← add_assoc, add_self_cube, zero_add]

/-- Normalized Parseval identity. -/
theorem parseval_wc (g : Cube d → ℝ) : ∑ u, wc g u ^ 2 = ((2:ℝ) ^ d)⁻¹ * ∑ x, g x ^ 2 := by
  have hp := parseval (wc g)
  simp_rw [inversion] at hp
  rw [hp]; field_simp

section Proj

variable {κ : Type} [Fintype κ]

theorem wc_proj (a b : Cube d → κ → ℝ) (u : Cube d) :
    wc (proj (fun x y => ip (a x) (b y))) u =
      ∑ k, wc (fun x => a x k) u * wc (fun y => b y k) u := by
  have hre : ∀ x : Cube d, ∑ z : Cube d, ip (a x) (b (x + z)) * chi u z =
      ∑ y : Cube d, ip (a x) (b y) * (chi u x * chi u y) := by
    intro x
    refine Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun z => ?_)
    simp only [Equiv.coe_addLeft]
    rw [show chi u z = chi u x * chi u (x + z) by
      rw [← chi_add_right, cube_add_cancel]]
  calc wc (proj (fun x y => ip (a x) (b y))) u
      = ((2:ℝ) ^ d)⁻¹ * ((2:ℝ) ^ d)⁻¹ * ∑ x : Cube d, ∑ z : Cube d, ip (a x) (b (x + z)) * chi u z := by
        simp only [wc, proj, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun z _ => ?_))
        ring
    _ = ((2:ℝ) ^ d)⁻¹ * ((2:ℝ) ^ d)⁻¹ *
          ∑ x : Cube d, ∑ y : Cube d, ip (a x) (b y) * (chi u x * chi u y) := by
        simp_rw [hre]
    _ = ∑ k, wc (fun x => a x k) u * wc (fun y => b y k) u := by
        have hk : ∀ k, wc (fun x => a x k) u * wc (fun y => b y k) u =
            ((2:ℝ) ^ d)⁻¹ * ((2:ℝ) ^ d)⁻¹ *
              ∑ x : Cube d, ∑ y : Cube d, a x k * b y k * (chi u x * chi u y) := by
          intro k
          simp only [wc]
          rw [mul_mul_mul_comm, Finset.sum_mul_sum]
          congr 1
          exact Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => by ring))
        simp_rw [hk, ← Finset.mul_sum]
        congr 1
        simp only [ip, Finset.sum_mul]
        symm
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.sum_comm]

/-- **Inequality (3.3)**: `A(P_M)² ≤ (E_x ‖a(x)‖²)(E_y ‖b(y)‖²)` for `M(x,y) = ⟨a(x), b(y)⟩`. -/
theorem proj_bound (a b : Cube d → κ → ℝ) :
    wnorm (proj (fun x y => ip (a x) (b y))) ^ 2 ≤
      (((2:ℝ) ^ d)⁻¹ * ∑ x, nsq (a x)) * (((2:ℝ) ^ d)⁻¹ * ∑ y, nsq (b y)) := by
  set A : Cube d → κ → ℝ := fun u k => wc (fun x => a x k) u
  set B : Cube d → κ → ℝ := fun u k => wc (fun y => b y k) u
  have h1 : wnorm (proj (fun x y => ip (a x) (b y))) ≤ ∑ q : Cube d × κ, |A q.1 q.2| * |B q.1 q.2| := by
    rw [wnorm, Fintype.sum_prod_type]
    refine Finset.sum_le_sum (fun u _ => ?_)
    rw [wc_proj]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    simp [A, B, abs_mul]
  have h0 : 0 ≤ wnorm (proj (fun x y => ip (a x) (b y))) := wnorm_nonneg _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Cube d × κ))
    (fun q => |A q.1 q.2|) (fun q => |B q.1 q.2|)
  simp only [sq_abs] at hcs
  have hA : ∑ q : Cube d × κ, A q.1 q.2 ^ 2 = ((2:ℝ) ^ d)⁻¹ * ∑ x, nsq (a x) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [A, parseval_wc, nsq, ← Finset.mul_sum]
    rw [Finset.sum_comm]
  have hB : ∑ q : Cube d × κ, B q.1 q.2 ^ 2 = ((2:ℝ) ^ d)⁻¹ * ∑ y, nsq (b y) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [B, parseval_wc, nsq, ← Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hA, hB] at hcs
  calc _ ≤ (∑ q : Cube d × κ, |A q.1 q.2| * |B q.1 q.2|) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ ≤ _ := hcs

end Proj

/-- `P_M = H` for the XOR matrix `M(x,y) = H(x + y)`. -/
theorem proj_xor (H : Cube d → ℝ) (z : Cube d) : proj (fun x y => H (x + y)) z = H z := by
  simp only [proj, cube_add_cancel, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_cube]
  field_simp

/-- **The Walsh factorization** of an XOR matrix: `H(x + y)` factors with both row bounds `A(H)`. -/
theorem xor_fact (H : Cube d → ℝ) :
    Fact (fun x y => H (x + y)) (fun _ => wnorm H) (fun _ => wnorm H) := by
  refine ⟨Cube d, inferInstance, fun x u => Real.sqrt |wc H u| * chi u x,
    fun y u => SignType.sign (wc H u) * Real.sqrt |wc H u| * chi u y, fun x y => ?_,
    fun x => le_of_eq ?_, fun y => le_of_eq ?_⟩
  · show H (x + y) = ∑ u, (Real.sqrt |wc H u| * chi u x) *
      ((SignType.sign (wc H u) : ℝ) * Real.sqrt |wc H u| * chi u y)
    rw [← inversion H (x + y)]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [chi_add_right]
    have hs : Real.sqrt |wc H u| * Real.sqrt |wc H u| = |wc H u| :=
      Real.mul_self_sqrt (abs_nonneg _)
    have hsg : (SignType.sign (wc H u) : ℝ) * |wc H u| = wc H u := sign_mul_abs _
    rw [show Real.sqrt |wc H u| * chi u x * ((SignType.sign (wc H u) : ℝ) * Real.sqrt |wc H u| *
        chi u y) = (SignType.sign (wc H u) : ℝ) * (Real.sqrt |wc H u| * Real.sqrt |wc H u|) *
        (chi u x * chi u y) by ring, hs, hsg]
  · simp only [mul_pow, chi, sq_abs, Real.sq_sqrt (abs_nonneg _)]
    simp [wnorm, sq, sgn_mul_self]
  · simp only [mul_pow, Real.sq_sqrt (abs_nonneg _)]
    rw [wnorm]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    have hc : chi u y ^ 2 = 1 := by rw [sq, chi_mul_self]
    rw [hc, mul_one]
    rcases lt_trichotomy (wc H u) 0 with hn | hz | hp
    · simp [sign_neg hn]
    · simp [hz]
    · simp [sign_pos hp]

/-! ### Leaf sums over a tree on `𝔽₂^d × 𝔽₂^d` -/

namespace VTree

variable {κ : Type} [Fintype κ]

/-- The leaf sum `∑_ℓ G(a_ℓ, b_ℓ)`. -/
def lfold (G : (Cube d → κ → ℝ) → (Cube d → κ → ℝ) → ℝ) : VTree (Cube d) (Cube d) κ → ℝ
  | leaf _ a b => G a b
  | alice _ _ l r => l.lfold G + r.lfold G
  | bob _ _ l r => l.lfold G + r.lfold G

lemma lfold_proj (z : Cube d) : ∀ t : VTree (Cube d) (Cube d) κ,
    t.lfold (fun a b => proj (fun x y => ip (a x) (b y)) z) = proj t.lsum z
  | leaf _ _ _ => rfl
  | alice _ _ l r => by
      simp only [lfold, lsum]; rw [lfold_proj z l, lfold_proj z r]
      simp only [proj, Finset.sum_add_distrib, mul_add]
  | bob _ _ l r => by
      simp only [lfold, lsum]; rw [lfold_proj z l, lfold_proj z r]
      simp only [proj, Finset.sum_add_distrib, mul_add]

lemma lfold_dualF {ι : Type*} [Fintype ι] [DecidableEq ι] {b : ℕ} (At : ι → Cube b →+ Cube d)
    (t₀ : ℕ) (Φ : (ι → Cube b) → ℝ) : ∀ t : VTree (Cube d) (Cube d) κ,
    dualF At t₀ Φ (fun z => t.lfold (fun a b => proj (fun x y => ip (a x) (b y)) z)) =
      t.lfold (fun a b => dualF At t₀ Φ (proj (fun x y => ip (a x) (b y))))
  | leaf _ _ _ => rfl
  | alice _ _ l r => by simp only [lfold, dualF_add, lfold_dualF At t₀ Φ l, lfold_dualF At t₀ Φ r]
  | bob _ _ l r => by simp only [lfold, dualF_add, lfold_dualF At t₀ Φ l, lfold_dualF At t₀ Φ r]

lemma lfold_abs_le (G : (Cube d → κ → ℝ) → (Cube d → κ → ℝ) → ℝ) :
    ∀ t : VTree (Cube d) (Cube d) κ, |t.lfold G| ≤ t.lfold (fun a b => |G a b|)
  | leaf _ _ _ => le_rfl
  | alice _ _ l r => (abs_add_le _ _).trans (add_le_add (lfold_abs_le G l) (lfold_abs_le G r))
  | bob _ _ l r => (abs_add_le _ _).trans (add_le_add (lfold_abs_le G l) (lfold_abs_le G r))

lemma lfold_mono (G G' : (Cube d → κ → ℝ) → (Cube d → κ → ℝ) → ℝ)
    (hG : ∀ a b, G a b ≤ G' a b) : ∀ t : VTree (Cube d) (Cube d) κ, t.lfold G ≤ t.lfold G'
  | leaf _ _ _ => hG _ _
  | alice _ _ l r => add_le_add (lfold_mono G G' hG l) (lfold_mono G G' hG r)
  | bob _ _ l r => add_le_add (lfold_mono G G' hG l) (lfold_mono G G' hG r)

lemma lfold_smul (c : ℝ) (G : (Cube d → κ → ℝ) → (Cube d → κ → ℝ) → ℝ) :
    ∀ t : VTree (Cube d) (Cube d) κ, t.lfold (fun a b => c * G a b) = c * t.lfold G
  | leaf _ _ _ => rfl
  | alice _ _ l r => by simp only [lfold, lfold_smul c G l, lfold_smul c G r]; ring
  | bob _ _ l r => by simp only [lfold, lfold_smul c G l, lfold_smul c G r]; ring

lemma lfold_nonneg (G : (Cube d → κ → ℝ) → (Cube d → κ → ℝ) → ℝ) (hG : ∀ a b, 0 ≤ G a b) :
    ∀ t : VTree (Cube d) (Cube d) κ, 0 ≤ t.lfold G
  | leaf _ _ _ => hG _ _
  | alice _ _ l r => add_nonneg (lfold_nonneg G hG l) (lfold_nonneg G hG r)
  | bob _ _ l r => add_nonneg (lfold_nonneg G hG l) (lfold_nonneg G hG r)

lemma two_term_cs {x y L₁ L₂ S₁ S₂ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hS₁ : 0 ≤ S₁) (hS₂ : 0 ≤ S₂) (h₁ : x ^ 2 ≤ L₁ * S₁) (h₂ : y ^ 2 ≤ L₂ * S₂) :
    (x + y) ^ 2 ≤ (L₁ + L₂) * (S₁ + S₂) := by
  have hxy : 2 * (x * y) ≤ L₁ * S₂ + L₂ * S₁ := by
    have h4 : (2 * (x * y)) ^ 2 ≤ (L₁ * S₂ + L₂ * S₁) ^ 2 := by
      have : (x * y) ^ 2 ≤ (L₁ * S₁) * (L₂ * S₂) := by
        rw [mul_pow]; exact mul_le_mul h₁ h₂ (sq_nonneg _) (mul_nonneg hL₁ hS₁)
      nlinarith [sq_nonneg (L₁ * S₂ - L₂ * S₁)]
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h4
  nlinarith

/-- **Cauchy–Schwarz over the leaves**: `(∑_ℓ x_ℓ)² ≤ #leaves · ∑_ℓ S_ℓ` when `x_ℓ² ≤ S_ℓ`. -/
lemma lfold_cs (G S : (Cube d → κ → ℝ) → (Cube d → κ → ℝ) → ℝ) (hG : ∀ a b, 0 ≤ G a b)
    (hS : ∀ a b, G a b ^ 2 ≤ S a b) :
    ∀ t : VTree (Cube d) (Cube d) κ, t.lfold G ^ 2 ≤ t.leaves * t.lfold S
  | leaf _ a b => by simp only [lfold, leaves, Nat.cast_one, one_mul]; exact hS a b
  | alice _ _ l r => by
      simp only [lfold, leaves, Nat.cast_add]
      exact two_term_cs (lfold_nonneg G hG l) (lfold_nonneg G hG r) (Nat.cast_nonneg _)
        (Nat.cast_nonneg _) (lfold_nonneg S (fun a b => (sq_nonneg _).trans (hS a b)) l)
        (lfold_nonneg S (fun a b => (sq_nonneg _).trans (hS a b)) r)
        (lfold_cs G S hG hS l) (lfold_cs G S hG hS r)
  | bob _ _ l r => by
      simp only [lfold, leaves, Nat.cast_add]
      exact two_term_cs (lfold_nonneg G hG l) (lfold_nonneg G hG r) (Nat.cast_nonneg _)
        (Nat.cast_nonneg _) (lfold_nonneg S (fun a b => (sq_nonneg _).trans (hS a b)) l)
        (lfold_nonneg S (fun a b => (sq_nonneg _).trans (hS a b)) r)
        (lfold_cs G S hG hS l) (lfold_cs G S hG hS r)

lemma lfold_energy (μ ν : Cube d → ℝ) : ∀ t : VTree (Cube d) (Cube d) κ,
    t.lfold (fun a b => (∑ x, μ x * nsq (a x)) * (∑ y, ν y * nsq (b y))) = t.energy μ ν
  | leaf _ _ _ => rfl
  | alice _ _ l r => by simp only [lfold, energy, lfold_energy μ ν l, lfold_energy μ ν r]
  | bob _ _ l r => by simp only [lfold, energy, lfold_energy μ ν l, lfold_energy μ ν r]

/-- Every leaf vanishes off the pairs whose sum lies in the kernel of some `A_i`. -/
def KerLeaves {ι : Type*} (A : ι → Cube d → Cube 2) : VTree (Cube d) (Cube d) κ → Prop
  | leaf _ a b => ∃ i, ∀ x y, A i (x + y) ≠ 0 → ip (a x) (b y) = 0
  | alice _ _ l r => l.KerLeaves A ∧ r.KerLeaves A
  | bob _ _ l r => l.KerLeaves A ∧ r.KerLeaves A

/-- **The lower bound of Theorem 4** (conditional on the stack condition). -/
theorem agreement_leaves {ι : Type*} [Fintype ι] [DecidableEq ι] {At : ι → Cube 2 →+ Cube d}
    {t₀ : ℕ} (A : ι → Cube d → Cube 2) (hadj : ∀ i v x, dot v (A i x) = dot (At i v) x)
    (hS : StackRank At (2 * t₀ + 2)) (t : VTree (Cube d) (Cube d) κ) (ht : t.Valid)
    (e : κ → ℝ) (he : nsq e = 1) (ha : ∀ x, t.a x = e) (hb : ∀ y, t.b y = e)
    (hK : t.KerLeaves A) :
    16 * 9 ^ t₀ ≤ (t.leaves : ℝ) := by
  -- the projected leaf tables sum to one
  have hsum : ∀ z, t.lfold (fun a b => proj (fun x y => ip (a x) (b y)) z) = 1 := by
    intro z
    rw [lfold_proj, show t.lsum = fun x y => (1:ℝ) from funext fun x => funext fun y => by
      rw [lsum_eq t ht, ha, hb, ip_self, he]]
    simp [proj, card_cube]
  have hψ0 : prodW (ι := ι) psi3 0 = 1 := by rw [prodW_psi3, dlen_zero, pow_zero]
  have h1 : dualF At t₀ (prodW psi3) (fun _ => 1) = 1 := dualF_const hS _ hψ0 1
  rw [show (fun _ : Cube d => (1:ℝ)) = fun z => t.lfold
      (fun a b => proj (fun x y => ip (a x) (b y)) z) from funext fun z => (hsum z).symm,
    lfold_dualF] at h1
  -- each leaf obeys the functional inequality
  have hleaf : ∀ t' : VTree (Cube d) (Cube d) κ, t'.KerLeaves A →
      t'.lfold (fun a b => |dualF At t₀ (prodW psi3) (proj (fun x y => ip (a x) (b y)))|) ≤
        (1 / 3) ^ t₀ * (1 / 4) * t'.lfold (fun a b => wnorm (proj (fun x y => ip (a x) (b y)))) := by
    intro t' hK'
    induction t' with
    | leaf c a b =>
        obtain ⟨i, hi⟩ := hK'
        simp only [lfold]
        have hloc : proj (fun x y => ip (a x) (b y)) =
            fun z => proj (fun x y => ip (a x) (b y)) z * ind0 (A i z) := by
          funext z
          by_cases hz : A i z = 0
          · simp [ind0, hz]
          · have : proj (fun x y => ip (a x) (b y)) z = 0 := by
              simp only [proj]
              rw [Finset.sum_eq_zero (fun x _ => hi x (x + z) (by rwa [cube_add_cancel])),
                mul_zero]
            simp [this]
        rw [hloc]
        refine (dual_bound A hadj hS i _).trans (le_of_eq ?_)
        rw [← hloc]
    | alice _ _ l r ihl ihr =>
        simp only [lfold, mul_add]
        exact add_le_add (ihl hK'.1) (ihr hK'.2)
    | bob _ _ l r ihl ihr =>
        simp only [lfold, mul_add]
        exact add_le_add (ihl hK'.1) (ihr hK'.2)
  have hA : 1 ≤ (1 / 3) ^ t₀ * (1 / 4) *
      t.lfold (fun a b => wnorm (proj (fun x y => ip (a x) (b y)))) := by
    calc (1:ℝ) = |t.lfold (fun a b => dualF At t₀ (prodW psi3) (proj (fun x y => ip (a x) (b y))))| := by
          rw [h1, abs_one]
      _ ≤ _ := lfold_abs_le _ t
      _ ≤ _ := hleaf t hK
  -- Cauchy–Schwarz and the energy identity
  set μ : Cube d → ℝ := fun _ => ((2:ℝ) ^ d)⁻¹
  have hcs := lfold_cs (fun a b => wnorm (proj (fun x y => ip (a x) (b y))))
    (fun a b => (∑ x, μ x * nsq (a x)) * (∑ y, μ y * nsq (b y)))
    (fun a b => wnorm_nonneg _) (fun a b => by
      simp only [μ, ← Finset.mul_sum]; exact proj_bound a b) t
  rw [lfold_energy, energy_eq μ μ t ht] at hcs
  have hE : (∑ x, μ x * nsq (t.a x)) * (∑ y, μ y * nsq (t.b y)) = 1 := by
    simp only [μ, ha, hb, he, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_cube]
    field_simp
  rw [hE, mul_one] at hcs
  set S := t.lfold (fun a b => wnorm (proj (fun x y => ip (a x) (b y))))
  have hS0 : 0 ≤ S := lfold_nonneg _ (fun a b => wnorm_nonneg _) t
  have h3 : (0:ℝ) < 3 ^ t₀ := by positivity
  have hS4 : 4 * 3 ^ t₀ ≤ S := by
    rw [show (1 / 3 : ℝ) ^ t₀ * (1 / 4) * S = S / (4 * 3 ^ t₀) by rw [one_div_pow]; field_simp]
      at hA
    rwa [one_le_div (by positivity)] at hA
  calc (16 : ℝ) * 9 ^ t₀ = (4 * 3 ^ t₀) ^ 2 := by
        rw [mul_pow, show (9:ℝ) = 3 ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm t₀ 2]; norm_num
    _ ≤ S ^ 2 := pow_le_pow_left₀ (by positivity) hS4 2
    _ ≤ _ := hcs

end VTree

end Gamma2Protocols
