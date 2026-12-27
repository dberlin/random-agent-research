module

public import Mathlib

@[expose] public section

/-!
# Simultaneous compression of matrix spaces

Lemma 9 of the paper: over an infinite field `K`, if each space in a finite family of subspaces
of `d × d` matrices has dimension greater than `(r - 1) (2d - r + 1)`, then there are
`X ∈ K^{d × r}` and `Y ∈ K^{r × d}` with `Y U X = M_r(K)` for every `U` in the family.

The proof follows the paper.  For one space, columns `j₀, j₁, …` are chosen greedily so that
the `l`-th column of the matrices of `U` that vanish on the earlier chosen columns spans a
space of dimension at least `r`; then `Y` is a common non-root of `r` nonzero polynomials
`det (Y D_l)`, and the preimage of a given `C` is assembled column by column.  For the family,
each space contributes a nonzero polynomial in the entries of `(X, Y)` (an `r² × r²`
determinant that equals one at that space's own witness), and a common non-root of their
product works for all spaces.  The infinitude of `K` is used only through
`MvPolynomial.funext`.
-/

namespace DetOrbit

open MvPolynomial Matrix Module

variable {K : Type*} [Field K]

/-- `Y U X = M_r(K)`. -/
def Compresses {d r : ℕ} (U : Submodule K (Matrix (Fin d) (Fin d) K))
    (X : Matrix (Fin d) (Fin r) K) (Y : Matrix (Fin r) (Fin d) K) : Prop :=
  ∀ C : Matrix (Fin r) (Fin r) K, ∃ A ∈ U, Y * A * X = C

/-- A nonzero polynomial over an infinite field has a non-root. -/
lemma exists_eval_ne_zero [Infinite K] {τ : Type*} {p : MvPolynomial τ K} (hp : p ≠ 0) :
    ∃ x, eval x p ≠ 0 := by
  by_contra h
  push Not at h
  exact hp (MvPolynomial.funext fun x => by simp [h x])

variable {d : ℕ}

/-- The `j`-th column. -/
def colMap (j : Fin d) : Matrix (Fin d) (Fin d) K →ₗ[K] (Fin d → K) where
  toFun A i := A i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma colMap_apply (j : Fin d) (A : Matrix (Fin d) (Fin d) K) (i : Fin d) :
    colMap j A i = A i j := rfl

/-- The matrices of `U` vanishing on the columns `js 0, …, js (l-1)`. -/
def cutSpace (U : Submodule K (Matrix (Fin d) (Fin d) K)) (js : ℕ → Fin d) :
    ℕ → Submodule K (Matrix (Fin d) (Fin d) K)
  | 0 => U
  | l + 1 => cutSpace U js l ⊓ LinearMap.ker (colMap (js l))

lemma cutSpace_le (U : Submodule K (Matrix (Fin d) (Fin d) K)) (js : ℕ → Fin d) :
    ∀ l, cutSpace U js l ≤ U
  | 0 => le_rfl
  | l + 1 => le_trans inf_le_left (cutSpace_le U js l)

lemma cutSpace_antitone (U : Submodule K (Matrix (Fin d) (Fin d) K)) (js : ℕ → Fin d)
    {l l' : ℕ} (h : l ≤ l') : cutSpace U js l' ≤ cutSpace U js l := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans inf_le_left ih

lemma col_eq_zero_of_mem_cutSpace {U : Submodule K (Matrix (Fin d) (Fin d) K)} {js : ℕ → Fin d}
    {l : ℕ} {A : Matrix (Fin d) (Fin d) K} (hA : A ∈ cutSpace U js l) {m : ℕ} (hm : m < l) :
    colMap (js m) A = 0 := by
  have : A ∈ cutSpace U js (m + 1) := cutSpace_antitone U js hm hA
  exact LinearMap.mem_ker.mp (Submodule.mem_inf.mp this).2

lemma cutSpace_congr (U : Submodule K (Matrix (Fin d) (Fin d) K)) {js js' : ℕ → Fin d} :
    ∀ l, (∀ m < l, js' m = js m) → cutSpace U js' l = cutSpace U js l
  | 0, _ => rfl
  | l + 1, h => by
    simp only [cutSpace]
    rw [cutSpace_congr U l (fun m hm => h m (by omega)), h l (by omega)]

lemma finrank_le_inf_ker (W : Submodule K (Matrix (Fin d) (Fin d) K))
    (f : Matrix (Fin d) (Fin d) K →ₗ[K] (Fin d → K)) :
    finrank K W ≤ finrank K ↥(W ⊓ LinearMap.ker f) + d := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq W (LinearMap.ker f)
  have h2 := LinearMap.finrank_range_add_finrank_ker f
  have h3 : finrank K (LinearMap.range f) ≤ d := by
    simpa using Submodule.finrank_le (LinearMap.range f)
  have h5 : finrank K (Matrix (Fin d) (Fin d) K) = d * d := by simp [Module.finrank_matrix]
  have h4 : finrank K ↥(W ⊔ LinearMap.ker f) ≤ d * d := h5 ▸ Submodule.finrank_le _
  omega

lemma finrank_cutSpace (U : Submodule K (Matrix (Fin d) (Fin d) K)) (js : ℕ → Fin d) :
    ∀ l, finrank K U ≤ finrank K (cutSpace U js l) + l * d
  | 0 => by
    show finrank K U ≤ finrank K U + 0 * d
    omega
  | l + 1 => by
    have h1 := finrank_cutSpace U js l
    have h2 := finrank_le_inf_ker (cutSpace U js l) (colMap (js l))
    show finrank K U ≤ finrank K ↥(cutSpace U js l ⊓ LinearMap.ker (colMap (js l))) + (l + 1) * d
    rw [Nat.succ_mul]
    omega

/-- Column selection: a space of matrices vanishing on the columns `S` and of dimension greater
than `(r - 1) (d - |S|)` has a column outside `S` whose values span at least `r` dimensions. -/
lemma exists_good_col {r : ℕ} (W : Submodule K (Matrix (Fin d) (Fin d) K)) (S : Finset (Fin d))
    (hW : ∀ A ∈ W, ∀ j ∈ S, colMap j A = 0) (hdim : (r - 1) * (d - S.card) < finrank K W) :
    ∃ j ∉ S, r ≤ finrank K (W.map (colMap j)) := by
  classical
  by_contra h
  push Not at h
  let φ : W →ₗ[K] ((j : {j // j ∉ S}) → W.map (colMap j.1)) :=
    LinearMap.pi fun j => ((colMap j.1).domRestrict W).codRestrict (W.map (colMap j.1))
      (fun A => Submodule.mem_map_of_mem A.2)
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro A hA
    apply Subtype.ext
    ext i j
    by_cases hj : j ∈ S
    · exact congrFun (hW A A.2 j hj) i
    · have h3 : ((φ A ⟨j, hj⟩ : W.map (colMap j)) : Fin d → K) i = 0 := by
        rw [congrFun hA ⟨j, hj⟩]
        rfl
      exact h3
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi_fintype] at hle
  have hsum : ∑ j : {j // j ∉ S}, finrank K (W.map (colMap j.1)) ≤
      ∑ _j : {j // j ∉ S}, (r - 1) :=
    Finset.sum_le_sum fun j _ => by have := h j.1 j.2; omega
  have hcard : Fintype.card {j // j ∉ S} = d - S.card := by
    simp [Fintype.card_subtype_compl]
  rw [Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul] at hsum
  have : (d - S.card) * (r - 1) = (r - 1) * (d - S.card) := Nat.mul_comm _ _
  omega

/-- The greedy choice of `r` distinct columns. -/
lemma exists_cols {r : ℕ} (hr : 1 ≤ r) (hrd : r ≤ d) (U : Submodule K (Matrix (Fin d) (Fin d) K))
    (hU : (r - 1) * (2 * d - r + 1) < finrank K U) :
    ∀ i ≤ r, ∃ js : ℕ → Fin d, Set.InjOn js {m | m < i} ∧
      ∀ l < i, r ≤ finrank K ((cutSpace U js l).map (colMap (js l))) := by
  classical
  intro i
  induction i with
  | zero =>
    intro _
    exact ⟨fun _ => ⟨0, by omega⟩, by simp, by simp⟩
  | succ i ih =>
    intro hi
    obtain ⟨js, hinj, hjs⟩ := ih (by omega)
    set S := (Finset.range i).image js with hS
    have hcardS : S.card = i := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro a ha b hb hab
      exact hinj (by simpa using ha) (by simpa using hb) hab
    have hW : ∀ A ∈ cutSpace U js i, ∀ j ∈ S, colMap j A = 0 := by
      intro A hA j hj
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hj
      exact col_eq_zero_of_mem_cutSpace hA (Finset.mem_range.mp hm)
    have key : (r - 1) * (d - i) + i * d ≤ (r - 1) * (2 * d - r + 1) := by
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hi
      obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hrd
      have h1 : i + 1 + c - 1 = i + c := by omega
      have h2 : i + 1 + c + e - i = 1 + c + e := by omega
      have h3 : 2 * (i + 1 + c + e) - (i + 1 + c) + 1 = i + c + 2 * e + 2 := by omega
      rw [h1, h2, h3]
      nlinarith [Nat.zero_le (c * e)]
    have hdim : (r - 1) * (d - S.card) < finrank K (cutSpace U js i) := by
      have := finrank_cutSpace U js i
      rw [hcardS]
      omega
    obtain ⟨j, hjS, hjr⟩ := exists_good_col _ S hW hdim
    set js' := Function.update js i j with hjs'
    have hagree : ∀ m < i, js' m = js m := fun m hm => Function.update_of_ne (by omega) _ _
    have hcut : ∀ l ≤ i, cutSpace U js' l = cutSpace U js l :=
      fun l hl => cutSpace_congr U l (fun m hm => hagree m (by omega))
    refine ⟨js', ?_, ?_⟩
    · intro a ha b hb hab
      simp only [Set.mem_ofPred_eq] at ha hb
      rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha' | rfl <;>
        rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb' | rfl
      · rw [hagree a ha', hagree b hb'] at hab
        exact hinj ha' hb' hab
      · exfalso
        rw [hagree a ha', hjs', Function.update_self] at hab
        exact hjS (hab ▸ Finset.mem_image_of_mem js (Finset.mem_range.mpr ha'))
      · exfalso
        rw [hagree b hb', hjs', Function.update_self] at hab
        exact hjS (hab.symm ▸ Finset.mem_image_of_mem js (Finset.mem_range.mpr hb'))
      · rfl
    · intro l hl
      rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl' | rfl
      · rw [hcut l hl'.le, hagree l hl']
        exact hjs l hl'
      · rw [hcut l le_rfl, hjs', Function.update_self]
        exact hjr

/-- A space of dimension at least `r` contains the columns of a matrix with a left inverse. -/
lemma exists_leftInv_cols {r : ℕ} (W : Submodule K (Fin d → K)) (hW : r ≤ finrank K W) :
    ∃ D : Matrix (Fin d) (Fin r) K, (∀ k, (fun i => D i k) ∈ W) ∧
      ∃ Y0 : Matrix (Fin r) (Fin d) K, Y0 * D = 1 := by
  classical
  let b := Module.finBasis K W
  let w : Fin r → (Fin d → K) := fun k => (b (Fin.castLE hW k) : Fin d → K)
  refine ⟨Matrix.of fun i k => w k i, fun k => (b (Fin.castLE hW k)).2, ?_⟩
  set D : Matrix (Fin d) (Fin r) K := Matrix.of fun i k => w k i
  have hli : LinearIndependent K w :=
    (b.linearIndependent.comp _ (Fin.castLE_injective hW)).map' W.subtype (Submodule.ker_subtype W)
  have hker : LinearMap.ker (Matrix.toLin' D) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    rw [Matrix.toLin'_apply] at hc
    have : ∑ k, c k • w k = 0 := by
      ext i
      have := congrFun hc i
      simpa [Matrix.mulVec, dotProduct, D, mul_comm, Finset.sum_apply] using this
    exact funext (Fintype.linearIndependent_iff.mp hli c this)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ hker
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  rw [← LinearMap.toMatrix'_toLin' D, ← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id]

/-- A common `Y` mapping each of `r` spaces of dimension at least `r` onto `K^r`. -/
lemma exists_Y [Infinite K] {r : ℕ} (Ws : Fin r → Submodule K (Fin d → K))
    (hWs : ∀ l, r ≤ finrank K (Ws l)) :
    ∃ Y : Matrix (Fin r) (Fin d) K, ∀ l (c : Fin r → K), ∃ w ∈ Ws l, Y *ᵥ w = c := by
  classical
  choose D hD Y0 hY0 using fun l => exists_leftInv_cols (Ws l) (hWs l)
  let p : Fin r → MvPolynomial (Fin r × Fin d) K := fun l =>
    (Matrix.of fun k k' : Fin r => ∑ a, (X (k, a) : MvPolynomial (Fin r × Fin d) K) *
      C (D l a k')).det
  have heval : ∀ (x : Fin r × Fin d → K) l,
      eval x (p l) = ((Matrix.of fun k a => x (k, a)) * D l).det := by
    intro x l
    refine (RingHom.map_det (MvPolynomial.eval x) _).trans ?_
    congr 1
    ext k k'
    simp [RingHom.mapMatrix_apply, Matrix.mul_apply]
  have hp : ∀ l, p l ≠ 0 := by
    intro l h
    have := heval (fun ka => Y0 l ka.1 ka.2) l
    rw [h, map_zero] at this
    have e : (Matrix.of fun k a => (fun ka : Fin r × Fin d => Y0 l ka.1 ka.2) (k, a)) = Y0 l := by
      ext k a
      simp
    rw [e, hY0 l, Matrix.det_one] at this
    exact zero_ne_one this
  have hprod : ∏ l, p l ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ => hp l
  obtain ⟨x, hx⟩ := exists_eval_ne_zero hprod
  rw [map_prod] at hx
  refine ⟨Matrix.of fun k a => x (k, a), fun l c => ?_⟩
  have hdet : ((Matrix.of fun k a => x (k, a)) * D l).det ≠ 0 := by
    rw [← heval]
    exact (Finset.prod_ne_zero_iff.mp hx) l (Finset.mem_univ _)
  set Y : Matrix (Fin r) (Fin d) K := Matrix.of fun k a => x (k, a)
  set M := Y * D l
  refine ⟨D l *ᵥ (M⁻¹ *ᵥ c), ?_, ?_⟩
  · have : D l *ᵥ (M⁻¹ *ᵥ c) = ∑ k, (M⁻¹ *ᵥ c) k • (fun i => D l i k) := by
      ext i
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [this]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hD l k)
  · rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]

/-- **Compression of one space** (first part of the proof of Lemma 9). -/
theorem exists_compress_one [Infinite K] {r : ℕ} (hr : 1 ≤ r) (hrd : r ≤ d)
    (U : Submodule K (Matrix (Fin d) (Fin d) K)) (hU : (r - 1) * (2 * d - r + 1) < finrank K U) :
    ∃ (X : Matrix (Fin d) (Fin r) K) (Y : Matrix (Fin r) (Fin d) K), Compresses U X Y := by
  classical
  obtain ⟨js, -, hjs⟩ := exists_cols hr hrd U hU r le_rfl
  obtain ⟨Y, hY⟩ := exists_Y (fun l : Fin r => (cutSpace U js l.val).map (colMap (js l.val)))
    (fun l => hjs l.val l.2)
  let X : Matrix (Fin d) (Fin r) K := Matrix.of fun a l => if a = js l.val then 1 else 0
  refine ⟨X, Y, fun C => ?_⟩
  have hYAX : ∀ (A : Matrix (Fin d) (Fin d) K) k (l : Fin r),
      (Y * A * X) k l = (Y *ᵥ colMap (js l.val) A) k := by
    intro A k l
    simp [Matrix.mul_apply, X, Matrix.mulVec, dotProduct]
  have step : ∀ i ≤ r, ∃ A ∈ U, ∀ l : Fin r, l.val < i →
      Y *ᵥ colMap (js l.val) A = fun k => C k l := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨0, U.zero_mem, fun l hl => absurd hl (Nat.not_lt_zero _)⟩
    | succ i ih =>
      intro hi
      obtain ⟨A, hA, hAl⟩ := ih (by omega)
      obtain ⟨w, hw, hYw⟩ := hY ⟨i, by omega⟩
        ((fun k => C k ⟨i, by omega⟩) - Y *ᵥ colMap (js i) A)
      obtain ⟨B, hB, rfl⟩ := Submodule.mem_map.mp hw
      refine ⟨A + B, U.add_mem hA (cutSpace_le U js i hB), fun l hl => ?_⟩
      rw [map_add, Matrix.mulVec_add]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hli | hli
      · rw [col_eq_zero_of_mem_cutSpace hB hli, Matrix.mulVec_zero, add_zero, hAl l hli]
      · have hl' : l = ⟨i, by omega⟩ := Fin.ext hli
        rw [hl']
        rw [hYw, add_sub_cancel]
  obtain ⟨A, hA, hAl⟩ := step r le_rfl
  refine ⟨A, hA, ?_⟩
  ext k l
  rw [hYAX, hAl l l.2]

/-- **Lemma 9 (simultaneous compression).**  Over an infinite field, for `1 ≤ r ≤ d` and a finite
family of subspaces of `d × d` matrices, each of dimension greater than `(r - 1) (2d - r + 1)`,
there are `X ∈ K^{d × r}` and `Y ∈ K^{r × d}` with `Y U X = M_r(K)` for every member `U`. -/
theorem exists_compress [Infinite K] {r : ℕ} (hr : 1 ≤ r) (hrd : r ≤ d) {ι : Type*} [Fintype ι]
    (U : ι → Submodule K (Matrix (Fin d) (Fin d) K))
    (hU : ∀ i, (r - 1) * (2 * d - r + 1) < finrank K (U i)) :
    ∃ (X : Matrix (Fin d) (Fin r) K) (Y : Matrix (Fin r) (Fin d) K), ∀ i, Compresses (U i) X Y := by
  classical
  choose X0 Y0 h0 using fun i => exists_compress_one hr hrd (U i) (hU i)
  choose A hAU hA using fun i (ce : Fin r × Fin r) => h0 i (Matrix.single ce.1 ce.2 (1 : K))
  let τ := (Fin d × Fin r) ⊕ (Fin r × Fin d)
  let Xof : (τ → K) → Matrix (Fin d) (Fin r) K := fun x => Matrix.of fun a l => x (Sum.inl (a, l))
  let Yof : (τ → K) → Matrix (Fin r) (Fin d) K := fun x => Matrix.of fun k a => x (Sum.inr (k, a))
  let Mof : (τ → K) → ι → Matrix (Fin r × Fin r) (Fin r × Fin r) K :=
    fun x i => Matrix.of fun ab ce => (Yof x * A i ce * Xof x) ab.1 ab.2
  let q : ι → MvPolynomial τ K := fun i =>
    (Matrix.of fun ab ce : Fin r × Fin r => ∑ k, ∑ l,
      (X (Sum.inr (ab.1, k)) : MvPolynomial τ K) * C (A i ce k l) * X (Sum.inl (l, ab.2))).det
  have heval : ∀ x i, eval x (q i) = (Mof x i).det := by
    intro x i
    refine (RingHom.map_det (MvPolynomial.eval x) _).trans ?_
    congr 1
    ext ab ce
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Mof, Xof, Yof,
      Matrix.mul_apply, map_sum, map_mul, eval_X, eval_C, Finset.sum_mul]
    exact Finset.sum_comm
  have hq : ∀ i, q i ≠ 0 := by
    intro i h
    let x0 : τ → K := Sum.elim (fun al => X0 i al.1 al.2) (fun ka => Y0 i ka.1 ka.2)
    have := heval x0 i
    rw [h, map_zero] at this
    have e1 : Xof x0 = X0 i := by ext; simp [Xof, x0]
    have e2 : Yof x0 = Y0 i := by ext; simp [Yof, x0]
    have e3 : Mof x0 i = 1 := by
      ext ab ce
      simp only [Mof, Matrix.of_apply, e1, e2, hA i ce, Matrix.single_apply, Matrix.one_apply,
        Prod.ext_iff, @eq_comm _ ab.1, @eq_comm _ ab.2]
    rw [e3, Matrix.det_one] at this
    exact zero_ne_one this
  have hprod : ∏ i, q i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hq i
  obtain ⟨x, hx⟩ := exists_eval_ne_zero hprod
  rw [map_prod] at hx
  refine ⟨Xof x, Yof x, fun i C => ?_⟩
  have hdet : (Mof x i).det ≠ 0 := by
    rw [← heval]
    exact (Finset.prod_ne_zero_iff.mp hx) i (Finset.mem_univ _)
  set M := Mof x i
  set c : Fin r × Fin r → K := fun ab => C ab.1 ab.2
  set lam := M⁻¹ *ᵥ c
  have hMlam : M *ᵥ lam = c := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  refine ⟨∑ ce, lam ce • A i ce, Submodule.sum_mem _ fun ce _ => Submodule.smul_mem _ _ (hAU i ce),
    ?_⟩
  ext a b
  have := congrFun hMlam (a, b)
  simp only [Matrix.mulVec, dotProduct, M, Mof, Matrix.of_apply, c] at this
  rw [← this]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun ce _ => mul_comm _ _

end DetOrbit
