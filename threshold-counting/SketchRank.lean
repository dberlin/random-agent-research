module

public import SketchFourier

@[expose] public section

/-!
# The rank argument of Theorem 4 ("Why no direction is missed")
-/

namespace ThresholdCounting.Sketch
open Finset

/-- The squared Frobenius norm is at most the rank times the squared operator norm. The operator
norm bound is given in bilinear form, `β` playing the role of its square. Proof: expand each
column in an orthonormal basis of the column space. -/
theorem frobenius_le_rank_mul {m k : Type} [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]
    (A : Matrix m k ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (hop : ∀ (p : m → ℝ) (q : k → ℝ),
      (∑ i, ∑ j, p i * A i j * q j) ^ 2 ≤ β * (∑ i, p i ^ 2) * (∑ j, q j ^ 2)) :
    ∑ i, ∑ j, A i j ^ 2 ≤ A.rank * β := by
  let e : (m → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ m := (WithLp.linearEquiv 2 ℝ (m → ℝ)).symm
  let S : Submodule ℝ (EuclideanSpace ℝ m) := (LinearMap.range A.mulVecLin).map e.toLinearMap
  have hS : Module.finrank ℝ S = A.rank := by
    rw [Matrix.rank]
    exact LinearEquiv.finrank_map_eq e _
  let b := stdOrthonormalBasis ℝ S
  let p : Fin (Module.finrank ℝ S) → m → ℝ := fun t i => (b t : EuclideanSpace ℝ m) i
  let q : Fin (Module.finrank ℝ S) → k → ℝ := fun t j => ∑ i, p t i * A i j
  have hcol (j : k) : e (fun i => A i j) ∈ S := by
    refine ⟨fun i => A i j, ⟨Pi.single j 1, ?_⟩, rfl⟩
    funext i
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hinner (t) (j : k) : inner ℝ (b t) (⟨e (fun i => A i j), hcol j⟩ : S) = q t j := by
    rw [Submodule.coe_inner, PiLp.inner_apply]
    refine sum_congr rfl fun i _ => ?_
    simp [p, e, mul_comm]
  have hnorm (j : k) : ∑ i, A i j ^ 2 = ∑ t, q t j ^ 2 := by
    have h := b.sum_sq_inner_right (⟨e (fun i => A i j), hcol j⟩ : S)
    simp_rw [hinner] at h
    rw [h, ← Submodule.norm_coe, EuclideanSpace.norm_sq_eq]
    refine sum_congr rfl fun i _ => ?_
    simp [e]
  have hp (t) : ∑ i, p t i ^ 2 = 1 := by
    have h := b.orthonormal.1 t
    rw [← Submodule.norm_coe] at h
    have h2 := EuclideanSpace.norm_sq_eq (b t : EuclideanSpace ℝ m)
    rw [h] at h2
    simp only [Real.norm_eq_abs, sq_abs, one_pow] at h2
    exact h2.symm
  have ht (t) : ∑ j, q t j ^ 2 ≤ β := by
    have h := hop (p t) (q t)
    have e1 : ∑ i, ∑ j, p t i * A i j * q t j = ∑ j, q t j ^ 2 := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [← sum_mul, sq]
    rw [e1, hp t, mul_one] at h
    have h0 : 0 ≤ ∑ j, q t j ^ 2 := sum_nonneg fun j _ => sq_nonneg _
    by_contra hc
    rw [not_le] at hc
    nlinarith
  calc ∑ i, ∑ j, A i j ^ 2 = ∑ j, ∑ i, A i j ^ 2 := sum_comm
    _ = ∑ j, ∑ t, q t j ^ 2 := sum_congr rfl fun j _ => hnorm j
    _ = ∑ t, ∑ j, q t j ^ 2 := sum_comm
    _ ≤ ∑ _t : Fin (Module.finrank ℝ S), β := sum_le_sum fun t _ => ht t
    _ = A.rank * β := by simp [hS]


theorem rank_sub_le {m k : Type} [Fintype m] [Fintype k] [DecidableEq k]
    (A B : Matrix m k ℝ) : (A - B).rank ≤ A.rank + B.rank := by
  have h : LinearMap.range (A - B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    have : (A - B).mulVecLin x = A.mulVecLin x - B.mulVecLin x := by
      simp
    rw [this]
    exact Submodule.sub_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  exact (Submodule.finrank_mono h).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- Rows and columns selected through partial maps, the rest filled with zeros. -/
def masked {W X' Y' : Type} (G : Matrix X' Y' ℝ) (ρ : W → Option X') (γ : W → Option Y') :
    Matrix W W ℝ := Matrix.of fun u w => match ρ u, γ w with
      | some x, some y => G x y
      | _, _ => 0

/-- Selecting rows and columns through partial maps, and filling the rest with zeros, does not
increase the rank. -/
theorem rank_masked_le {W X' Y' : Type} [Fintype W] [Fintype X'] [Fintype Y']
    [DecidableEq W] [DecidableEq X'] [DecidableEq Y']
    (G : Matrix X' Y' ℝ) (ρ : W → Option X') (γ : W → Option Y') :
    (masked G ρ γ).rank ≤ G.rank := by
  let P : Matrix W X' ℝ := fun u x => if ρ u = some x then 1 else 0
  let Q : Matrix Y' W ℝ := fun y w => if γ w = some y then 1 else 0
  have e : masked G ρ γ = P * G * Q := by
    funext u w
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, masked, Matrix.of_apply]
    cases hu : ρ u <;> cases hw : γ w <;> simp [P, Q, hu, hw]
  rw [e]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The matrix `(h(u+w))` has operator norm at most `N max |ĥ|`. -/
theorem conv_bilinear (h : (I → Bool) → ℝ) (b : ℝ) (hb : ∀ s, |coef h s| ≤ b)
    (p q : (I → Bool) → ℝ) :
    (∑ u, ∑ w, p u * h (sh u w) * q w) ^ 2 ≤
      (cubeSize I * b) ^ 2 * (∑ u, p u ^ 2) * (∑ w, q w ^ 2) := by
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb zero)
  have hN := cubeSize_pos (I := I)
  have e : ∑ u, ∑ w, p u * h (sh u w) * q w =
      cubeSize I ^ 2 * ∑ s, coef h s * (coef p s * coef q s) := by
    have e1 : ∀ s, cubeSize I ^ 2 * (coef h s * (coef p s * coef q s)) =
        coef h s * ((∑ u, p u * chi s u) * ∑ w, q w * chi s w) := by
      intro s; rw [sum_mul_chi, sum_mul_chi]; ring
    rw [mul_sum]
    simp_rw [e1, sum_mul_sum, mul_sum]
    symm
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun w _ => ?_
    rw [inversion h (sh u w), mul_sum, sum_mul]
    refine sum_congr rfl fun s _ => ?_
    rw [chi_sh_right]; ring
  have hT : |∑ s, coef h s * (coef p s * coef q s)| ≤ b * ∑ s, |coef p s| * |coef q s| := by
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_)
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (hb s) (by positivity)
  have hCS : (∑ s, |coef p s| * |coef q s|) ^ 2 ≤
      ((∑ u, p u ^ 2) / cubeSize I) * ((∑ w, q w ^ 2) / cubeSize I) := by
    have := sum_mul_sq_le_sq_mul_sq univ (fun s => |coef p s|) (fun s => |coef q s|)
    simp_rw [sq_abs] at this
    rwa [parseval_sq, parseval_sq] at this
  have h0 : 0 ≤ ∑ s, |coef p s| * |coef q s| := sum_nonneg fun s _ => by positivity
  rw [e, mul_pow, ← sq_abs (∑ s, coef h s * (coef p s * coef q s))]
  calc (cubeSize I ^ 2) ^ 2 * |∑ s, coef h s * (coef p s * coef q s)| ^ 2
      ≤ (cubeSize I ^ 2) ^ 2 * (b * ∑ s, |coef p s| * |coef q s|) ^ 2 := by
        gcongr
    _ = (cubeSize I ^ 2) ^ 2 * b ^ 2 * (∑ s, |coef p s| * |coef q s|) ^ 2 := by ring
    _ ≤ (cubeSize I ^ 2) ^ 2 * b ^ 2 *
        (((∑ u, p u ^ 2) / cubeSize I) * ((∑ w, q w ^ 2) / cubeSize I)) := by
        gcongr
    _ = (cubeSize I * b) ^ 2 * (∑ u, p u ^ 2) * (∑ w, q w ^ 2) := by
        field_simp


private lemma xor4 : ∀ p q r : Bool, xor (xor p q) (xor r q) = xor p r := by decide

private lemma xor5 : ∀ p q r s : Bool, xor (xor p q) (xor (xor r q) s) = xor (xor p r) s := by
  decide

omit [Fintype I] [DecidableEq I] in
lemma sh_sh_sh (u a w : I → Bool) : sh (sh u a) (sh w a) = sh u w :=
  funext fun _ => xor4 _ _ _

omit [Fintype I] [DecidableEq I] in
lemma sh_sh_sh' (u c w v : I → Bool) : sh (sh u c) (sh (sh w c) v) = sh (sh u w) v :=
  funext fun _ => xor5 _ _ _ _

section Offsets
variable (f : (I → Bool) → ℝ) (X Y : Finset (I → Bool)) (v : I → Bool)

/-- For fixed offsets `a, c`, restrict rows to `u+a, u+c ∈ X` and columns to `w+a, w+c+v ∈ Y`.
The restricted difference table is a difference of two tables of rank at most `r`, and its
operator norm is at most that of the full table. -/
theorem masked_frobenius (r : ℕ)
    (hrank : (Matrix.of fun (x : X) (y : Y) => f (sh x.1 y.1)).rank ≤ r)
    (b : ℝ) (hb : ∀ s, |coef (fun x => f x - f (sh x v)) s| ≤ b) (a c : I → Bool) :
    ∑ u, ∑ w, (if (sh u a ∈ X ∧ sh u c ∈ X) ∧ (sh w a ∈ Y ∧ sh (sh w c) v ∈ Y)
      then (f (sh u w) - f (sh (sh u w) v)) ^ 2 else 0) ≤ 2 * r * (cubeSize I * b) ^ 2 := by
  classical
  let h : (I → Bool) → ℝ := fun x => f x - f (sh x v)
  let G : Matrix X Y ℝ := Matrix.of fun (x : X) (y : Y) => f (sh x.1 y.1)
  let ρ1 : (I → Bool) → Option X := fun u =>
    if hR : sh u a ∈ X ∧ sh u c ∈ X then some ⟨sh u a, hR.1⟩ else none
  let ρ2 : (I → Bool) → Option X := fun u =>
    if hR : sh u a ∈ X ∧ sh u c ∈ X then some ⟨sh u c, hR.2⟩ else none
  let γ1 : (I → Bool) → Option Y := fun w =>
    if hC : sh w a ∈ Y ∧ sh (sh w c) v ∈ Y then some ⟨sh w a, hC.1⟩ else none
  let γ2 : (I → Bool) → Option Y := fun w =>
    if hC : sh w a ∈ Y ∧ sh (sh w c) v ∈ Y then some ⟨sh (sh w c) v, hC.2⟩ else none
  let F1 : Matrix (I → Bool) (I → Bool) ℝ := masked G ρ1 γ1
  let F2 : Matrix (I → Bool) (I → Bool) ℝ := masked G ρ2 γ2
  let D : Matrix (I → Bool) (I → Bool) ℝ := Matrix.of fun u w =>
    if (sh u a ∈ X ∧ sh u c ∈ X) ∧ (sh w a ∈ Y ∧ sh (sh w c) v ∈ Y) then h (sh u w) else 0
  have hD : D = F1 - F2 := by
    funext u w
    simp only [D, F1, F2, masked, Matrix.sub_apply, Matrix.of_apply, ρ1, ρ2, γ1, γ2]
    by_cases hR : sh u a ∈ X ∧ sh u c ∈ X <;> by_cases hC : sh w a ∈ Y ∧ sh (sh w c) v ∈ Y
    · simp [hR, hC, G, h, sh_sh_sh, sh_sh_sh']
    · simp [hR, hC]
    · simp [hR, hC]
    · simp [hR, hC]
  have hr : D.rank ≤ 2 * r := by
    rw [hD]
    have h1 : F1.rank ≤ G.rank := rank_masked_le G ρ1 γ1
    have h2 : F2.rank ≤ G.rank := rank_masked_le G ρ2 γ2
    have h3 : G.rank ≤ r := hrank
    have := rank_sub_le F1 F2
    omega
  have hop : ∀ p q : (I → Bool) → ℝ, (∑ u, ∑ w, p u * D u w * q w) ^ 2 ≤
      (cubeSize I * b) ^ 2 * (∑ u, p u ^ 2) * (∑ w, q w ^ 2) := by
    intro p q
    let p' : (I → Bool) → ℝ := fun u => if sh u a ∈ X ∧ sh u c ∈ X then p u else 0
    let q' : (I → Bool) → ℝ := fun w => if sh w a ∈ Y ∧ sh (sh w c) v ∈ Y then q w else 0
    have e : ∑ u, ∑ w, p u * D u w * q w = ∑ u, ∑ w, p' u * h (sh u w) * q' w := by
      refine sum_congr rfl fun u _ => sum_congr rfl fun w _ => ?_
      simp only [D, Matrix.of_apply, p', q']
      by_cases hR : sh u a ∈ X ∧ sh u c ∈ X <;>
        by_cases hC : sh w a ∈ Y ∧ sh (sh w c) v ∈ Y <;> simp [hR, hC]
    rw [e]
    refine (conv_bilinear h b hb p' q').trans ?_
    have hp : ∑ u, p' u ^ 2 ≤ ∑ u, p u ^ 2 := sum_le_sum fun u _ => by
      dsimp only [p']; split_ifs
      · exact le_rfl
      · nlinarith [sq_nonneg (p u)]
    have hq : ∑ w, q' w ^ 2 ≤ ∑ w, q w ^ 2 := sum_le_sum fun w _ => by
      dsimp only [q']; split_ifs
      · exact le_rfl
      · nlinarith [sq_nonneg (q w)]
    have hp0 : 0 ≤ ∑ u, p' u ^ 2 := sum_nonneg fun u _ => sq_nonneg _
    have hq0 : 0 ≤ ∑ w, q' w ^ 2 := sum_nonneg fun u _ => sq_nonneg _
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hp hq hq0 (hp0.trans hp)) (sq_nonneg _)
  have hF := frobenius_le_rank_mul D ((cubeSize I * b) ^ 2) (sq_nonneg _) hop
  calc ∑ u, ∑ w, (if (sh u a ∈ X ∧ sh u c ∈ X) ∧ (sh w a ∈ Y ∧ sh (sh w c) v ∈ Y)
          then (f (sh u w) - f (sh (sh u w) v)) ^ 2 else 0)
      = ∑ u, ∑ w, D u w ^ 2 := by
        refine sum_congr rfl fun u _ => sum_congr rfl fun w _ => ?_
        simp only [D, Matrix.of_apply, h]
        split_ifs <;> simp
    _ ≤ D.rank * (cubeSize I * b) ^ 2 := hF
    _ ≤ 2 * r * (cubeSize I * b) ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact_mod_cast hr

omit [Fintype I] [DecidableEq I] in
private lemma eq_of_sh_eq {x y s : I → Bool} (h : sh x y = s) : y = sh x s := by
  rw [← h, sh_sh_cancel_left]

/-- Averaging over two independent offsets: every entry survives with probability at least
`δ²`, while each restricted table has rank at most `2r`. -/
theorem offsets_inequality (δ : ℝ) (hδ : 0 ≤ δ) (r : ℕ)
    (hrep : ∀ s, δ * cubeSize I ≤ (((X ×ˢ Y).filter fun xy => sh xy.1 xy.2 = s).card : ℝ))
    (hrank : (Matrix.of fun (x : X) (y : Y) => f (sh x.1 y.1)).rank ≤ r)
    (b : ℝ) (hb : ∀ s, |coef (fun x => f x - f (sh x v)) s| ≤ b) :
    δ ^ 2 * ∑ x, (f x - f (sh x v)) ^ 2 ≤ 2 * r * cubeSize I * b ^ 2 := by
  classical
  have hN := cubeSize_pos (I := I)
  let h : (I → Bool) → ℝ := fun x => f x - f (sh x v)
  let c1 : (I → Bool) → (I → Bool) → ℕ := fun u w =>
    (univ.filter fun a => sh u a ∈ X ∧ sh w a ∈ Y).card
  let c2 : (I → Bool) → (I → Bool) → ℕ := fun u w =>
    (univ.filter fun c => sh u c ∈ X ∧ sh (sh w c) v ∈ Y).card
  have cnt1 (u w : I → Bool) : δ * cubeSize I ≤ (c1 u w : ℝ) := by
    refine (hrep (sh u w)).trans ?_
    norm_cast
    refine card_le_card_of_injOn (fun xy => sh u xy.1) ?_ ?_
    · intro xy hxy
      rw [mem_coe, mem_filter, mem_product] at hxy
      obtain ⟨⟨hx, hy⟩, he⟩ := hxy
      rw [mem_coe, mem_filter]
      refine ⟨mem_univ _, by simpa using hx, ?_⟩
      have := eq_of_sh_eq he
      rw [this] at hy
      convert hy using 1
      funext i; simp [sh]
      cases u i <;> cases w i <;> cases xy.1 i <;> rfl
    · intro xy hxy xy' hxy' he
      rw [mem_coe, mem_filter] at hxy hxy'
      have e1 : xy.1 = xy'.1 := by
        have := congrArg (sh u) he
        simpa using this
      have e2 : xy.2 = xy'.2 := by
        rw [eq_of_sh_eq hxy.2, eq_of_sh_eq hxy'.2, e1]
      exact Prod.ext e1 e2
  have cnt2 (u w : I → Bool) : δ * cubeSize I ≤ (c2 u w : ℝ) := by
    refine (hrep (sh (sh u w) v)).trans ?_
    norm_cast
    refine card_le_card_of_injOn (fun xy => sh u xy.1) ?_ ?_
    · intro xy hxy
      rw [mem_coe, mem_filter, mem_product] at hxy
      obtain ⟨⟨hx, hy⟩, he⟩ := hxy
      rw [mem_coe, mem_filter]
      refine ⟨mem_univ _, by simpa using hx, ?_⟩
      have := eq_of_sh_eq he
      rw [this] at hy
      convert hy using 1
      funext i; simp [sh]
      cases u i <;> cases w i <;> cases xy.1 i <;> cases v i <;> rfl
    · intro xy hxy xy' hxy' he
      rw [mem_coe, mem_filter] at hxy hxy'
      have e1 : xy.1 = xy'.1 := by
        have := congrArg (sh u) he
        simpa using this
      have e2 : xy.2 = xy'.2 := by
        rw [eq_of_sh_eq hxy.2, eq_of_sh_eq hxy'.2, e1]
      exact Prod.ext e1 e2
  let F : (I → Bool) → (I → Bool) → (I → Bool) → (I → Bool) → ℝ := fun a c u w =>
    if (sh u a ∈ X ∧ sh u c ∈ X) ∧ (sh w a ∈ Y ∧ sh (sh w c) v ∈ Y)
      then (f (sh u w) - f (sh (sh u w) v)) ^ 2 else 0
  have upper : ∑ a, ∑ c, ∑ u, ∑ w, F a c u w ≤
      cubeSize I * (cubeSize I * (2 * r * (cubeSize I * b) ^ 2)) := by
    calc ∑ a, ∑ c, ∑ u, ∑ w, F a c u w
        ≤ ∑ _a : I → Bool, ∑ _c : I → Bool, 2 * r * (cubeSize I * b) ^ 2 :=
          sum_le_sum fun a _ => sum_le_sum fun c _ => masked_frobenius f X Y v r hrank b hb a c
      _ = _ := by
          simp only [sum_const, card_univ, nsmul_eq_mul, card_cube]
  have reorder : ∑ a, ∑ c, ∑ u, ∑ w, F a c u w = ∑ u, ∑ w, ∑ a, ∑ c, F a c u w := by
    calc ∑ a, ∑ c, ∑ u, ∑ w, F a c u w
        = ∑ a, ∑ u, ∑ c, ∑ w, F a c u w := sum_congr rfl fun a _ => sum_comm
      _ = ∑ u, ∑ a, ∑ c, ∑ w, F a c u w := sum_comm
      _ = ∑ u, ∑ a, ∑ w, ∑ c, F a c u w :=
          sum_congr rfl fun u _ => sum_congr rfl fun a _ => sum_comm
      _ = ∑ u, ∑ w, ∑ a, ∑ c, F a c u w := sum_congr rfl fun u _ => sum_comm
  have inner (u w : I → Bool) : ∑ a, ∑ c, F a c u w = h (sh u w) ^ 2 * (c1 u w * c2 u w) := by
    have e (a c : I → Bool) : F a c u w =
        (if sh u a ∈ X ∧ sh w a ∈ Y then (1 : ℝ) else 0) *
          ((if sh u c ∈ X ∧ sh (sh w c) v ∈ Y then (1 : ℝ) else 0) * h (sh u w) ^ 2) := by
      simp only [F, h]
      by_cases h1 : sh u a ∈ X <;> by_cases h2 : sh w a ∈ Y <;>
        by_cases h3 : sh u c ∈ X <;> by_cases h4 : sh (sh w c) v ∈ Y <;> simp [h1, h2, h3, h4]
    simp_rw [e, ← mul_sum, ← sum_mul, sum_boole]
    simp only [c1, c2]
    ring
  have lower : (δ * cubeSize I) ^ 2 * (cubeSize I * ∑ x, h x ^ 2) ≤
      ∑ u, ∑ w, ∑ a, ∑ c, F a c u w := by
    have e : cubeSize I * ∑ x, h x ^ 2 = ∑ u : I → Bool, ∑ w, h (sh u w) ^ 2 := by
      have e1 (u : I → Bool) : ∑ w, h (sh u w) ^ 2 = ∑ x, h x ^ 2 :=
        Equiv.sum_comp (shEquiv' u) (fun x => h x ^ 2)
      simp only [e1, sum_const, card_univ, nsmul_eq_mul, card_cube]
    rw [e, mul_sum]
    refine sum_le_sum fun u _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun w _ => ?_
    rw [inner, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [sq]
    exact mul_le_mul (cnt1 u w) (cnt2 u w) (by positivity) (Nat.cast_nonneg _)
  have main := lower.trans (reorder ▸ upper)
  have h3 : 0 < cubeSize I ^ 3 := by positivity
  refine le_of_mul_le_mul_right ?_ h3
  calc (δ ^ 2 * ∑ x, (f x - f (sh x v)) ^ 2) * cubeSize I ^ 3
      = (δ * cubeSize I) ^ 2 * (cubeSize I * ∑ x, h x ^ 2) := by simp only [h]; ring
    _ ≤ cubeSize I * (cubeSize I * (2 * r * (cubeSize I * b) ^ 2)) := main
    _ = 2 * r * cubeSize I * b ^ 2 * cubeSize I ^ 3 := by ring

end Offsets

/-- **Why no direction is missed.** If the sign table `f(x+y)` on `X × Y` has rank at most
`r`, every sum has at least `δN` representations, and `v` is not a period of `f`, then some
label `u` with `⟨u,v⟩ = 1` has `δ² ≤ 2r |f̂(u)|`. -/
theorem missed_direction (f : (I → Bool) → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1)
    (X Y : Finset (I → Bool)) (δ : ℝ) (hδ : 0 ≤ δ) (r : ℕ)
    (hrep : ∀ s, δ * cubeSize I ≤ (((X ×ˢ Y).filter fun xy => sh xy.1 xy.2 = s).card : ℝ))
    (hrank : (Matrix.of fun (x : X) (y : Y) => f (sh x.1 y.1)).rank ≤ r)
    (v : I → Bool) (hv : ∃ x, f (sh x v) ≠ f x) :
    ∃ u, dotZ u v = 1 ∧ δ ^ 2 ≤ 2 * r * |coef f u| := by
  classical
  have hN := cubeSize_pos (I := I)
  let h : (I → Bool) → ℝ := fun x => f x - f (sh x v)
  have hcoef (u : I → Bool) : coef h u = coef f u * (1 - chi u v) := by
    rw [coef_sub, coef_shift]; ring
  obtain ⟨u, -, hu⟩ := exists_max_image (univ : Finset (I → Bool)) (fun s => |coef h s|)
    ⟨zero, mem_univ _⟩
  set b := |coef h u| with hbdef
  have hb : ∀ s, |coef h s| ≤ b := fun s => hu s (mem_univ s)
  have key := offsets_inequality f X Y v δ hδ r hrep hrank b hb
  -- `h` takes values in `{0, ±2}`
  have habs (x : I → Bool) : |h x| = h x ^ 2 / 2 := by
    simp only [h]
    rcases hf x with e1 | e1 <;> rcases hf (sh x v) with e2 | e2 <;> rw [e1, e2] <;> norm_num
  set S := ∑ x, h x ^ 2 with hS
  have hSpos : 0 < S := by
    obtain ⟨x, hx⟩ := hv
    have h0 : 0 < h x ^ 2 := by
      have : h x ≠ 0 := by simp only [h]; exact sub_ne_zero.mpr (Ne.symm hx)
      positivity
    exact lt_of_lt_of_le h0 (single_le_sum (f := fun x => h x ^ 2) (fun _ _ => sq_nonneg _)
      (mem_univ x))
  have hbS : b ≤ S / (2 * cubeSize I) := by
    have := abs_coef_le h u
    simp_rw [habs, ← sum_div] at this
    rw [div_div] at this
    exact this
  have hbpos : 0 < b := by
    by_contra hc
    have hz : ∀ s, coef h s = 0 := fun s => by
      have := hb s
      have h0 := abs_nonneg (coef h s)
      exact abs_eq_zero.mp (le_antisymm (this.trans (not_lt.mp hc)) h0)
    have hp := parseval_sq h
    simp only [hz] at hp
    have : S / cubeSize I = 0 := by simpa using hp.symm
    rw [div_eq_zero_iff] at this
    rcases this with e | e
    · exact hSpos.ne' e
    · exact hN.ne' e
  -- hence `δ² ≤ r b`
  have hrb : δ ^ 2 ≤ r * b := by
    have h1 : 2 * cubeSize I * b ≤ S := by
      rw [le_div_iff₀ (by positivity)] at hbS
      linarith
    have h2 : δ ^ 2 * (2 * cubeSize I * b) ≤ 2 * r * cubeSize I * b ^ 2 :=
      (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans key
    have h3 : 0 < 2 * cubeSize I * b := by positivity
    refine le_of_mul_le_mul_right ?_ h3
    calc δ ^ 2 * (2 * cubeSize I * b) ≤ 2 * r * cubeSize I * b ^ 2 := h2
      _ = r * b * (2 * cubeSize I * b) := by ring
  -- the maximizing label is odd on `v`
  have hd : dotZ u v = 1 := by
    by_contra hne
    have h0 : dotZ u v = 0 := by
      have : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      rcases this (dotZ u v) with e | e
      · exact e
      · exact absurd e hne
    have : coef h u = 0 := by rw [hcoef, chi_eq_sgn, h0, sgn_zero]; ring
    rw [hbdef, this, abs_zero] at hbpos
    exact lt_irrefl _ hbpos
  refine ⟨u, hd, ?_⟩
  have hb2 : b = 2 * |coef f u| := by
    rw [hbdef, hcoef, chi_eq_sgn, hd]
    have : sgn 1 = -1 := by simp [sgn]
    rw [this, abs_mul]
    norm_num
    ring
  rw [hb2] at hrb
  linarith

end ThresholdCounting.Sketch
