module

public import AffineMem.Gadget
public import AffineMem.LastCut
public import AffineMem.MixPhi

/-! # The source of Theorem 4

Free vectors `X_1,…,X_r ∈ F_q^d` (`q = 2^m`), `Z_i = X_i` and `Z_{r+1} = ∑ X_i`, and words
`Y_i ∈ F_q^(d+ℓ)` with `P Y_i = Z_i`.  The blocks are the `(r+1)(d+ℓ)` field coordinates of the `Y_i`,
then `b + 2` copies of `X`.  Here the entropy inequality (11) is proved for every chain. -/

@[expose] public section

namespace AffineMemory

open Finset Module

section Source

variable (r b d ℓ m : ℕ)

/-- Number of blocks minus two. -/
abbrev psn : ℕ := (r + 1) * (d + ℓ) + b

/-- Block sizes: `m` bits for a field coordinate, `r d m` bits for a copy of `X`. -/
def psSize (i : Fin (psn r b d ℓ + 2)) : ℕ :=
  if (i : ℕ) < (r + 1) * (d + ℓ) then m else r * (d * m)

/-- Coordinates of the blocks. -/
abbrev psκ : Fin (psn r b d ℓ + 2) → Type := fun i => Fin (psSize r b d ℓ m i)

variable {r b d ℓ m}

/-- Block of the coordinate `Y_{ij}`. -/
def iY (i : Fin (r + 1)) (j : Fin (d + ℓ)) : Fin (psn r b d ℓ + 2) :=
  (Fin.castAdd b (finProdFinEquiv (i, j))).castSucc.castSucc

/-- Block of the `q`th single copy of `X`. -/
def iB (q : Fin b) : Fin (psn r b d ℓ + 2) := (Fin.natAdd ((r + 1) * (d + ℓ)) q).castSucc.castSucc

theorem size_iY (i : Fin (r + 1)) (j : Fin (d + ℓ)) : m = psSize r b d ℓ m (iY i j) := by
  unfold psSize iY
  rw [ite_eq_left]
  exact (finProdFinEquiv (i, j)).isLt

theorem size_iB (q : Fin b) : r * (d * m) = psSize r b d ℓ m (iB q) := by
  unfold psSize iB
  rw [ite_eq_right]
  simp

theorem size_iA : r * (d * m) = psSize r b d ℓ m (Fin.last (psn r b d ℓ)).castSucc := by
  unfold psSize
  rw [ite_eq_right]
  simp

theorem size_iL : r * (d * m) = psSize r b d ℓ m (Fin.last (psn r b d ℓ + 1)) := by
  unfold psSize
  rw [ite_eq_right]
  simp only [Fin.val_last, not_lt]; unfold psn; omega

/-- Every block is one of the four kinds. -/
theorem ps_cases {p : Fin (psn r b d ℓ + 2) → Prop} (hY : ∀ i j, p (iY i j)) (hB : ∀ q, p (iB q))
    (hA : p (Fin.last (psn r b d ℓ)).castSucc) (hL : p (Fin.last (psn r b d ℓ + 1))) : ∀ i, p i := by
  intro i
  refine Fin.lastCases hL (fun i => ?_) i
  refine Fin.lastCases hA (fun i => ?_) i
  refine Fin.addCases (fun i => ?_) (fun q => hB q) i
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective i
  exact hY i j

/-- Flat index of a bit of `X`. -/
def encX : Fin r × (Fin d × Fin m) ≃ Fin (r * (d * m)) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

/-- Read a copy of `X` from block `p`. -/
def rX (p : Fin (psn r b d ℓ + 2)) (h : r * (d * m) = psSize r b d ℓ m p) :
    Blocks (psκ r b d ℓ m) →ₗ[ZMod 2] (Fin r → Fin d → Fin m → ZMod 2) where
  toFun y := fun i e k => y p (Fin.cast h (encX (i, (e, k))))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Read `Y_i`. -/
def rY (i : Fin (r + 1)) :
    Blocks (psκ r b d ℓ m) →ₗ[ZMod 2] (Fin (d + ℓ) → Fin m → ZMod 2) where
  toFun y := fun j k => y (iY i j) (Fin.cast (size_iY i j) k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `Z = (X_1,…,X_r, ∑ X_i)`. -/
def zL : (Fin r → Fin d → Fin m → ZMod 2) →ₗ[ZMod 2] (Fin (r + 1) → Fin d → Fin m → ZMod 2) where
  toFun X := Fin.snoc (α := fun _ => Fin d → Fin m → ZMod 2) X (∑ i, X i)
  map_add' X X' := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [Finset.sum_add_distrib]
    · simp
  map_smul' c X := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [Finset.smul_sum]
    · simp

theorem zL_castSucc (X : Fin r → Fin d → Fin m → ZMod 2) (i : Fin r) : zL X i.castSucc = X i :=
  Fin.snoc_castSucc (α := fun _ => Fin d → Fin m → ZMod 2) _ _ _

theorem zL_sum (X : Fin r → Fin d → Fin m → ZMod 2) : ∑ i, zL X i = 0 := by
  rw [Fin.sum_univ_castSucc]
  simp only [zL_castSucc]
  have : zL X (Fin.last r) = ∑ i, X i :=
    Fin.snoc_last (α := fun _ => Fin d → Fin m → ZMod 2) _ _
  rw [this, bin_add_self]

variable (P : (Fin (d + ℓ) → Fin m → ZMod 2) →ₗ[ZMod 2] (Fin d → Fin m → ZMod 2))

/-- The defining relations: all copies of `X` agree and `P Y_i = Z_i`. -/
def psRel : Blocks (psκ r b d ℓ m) →ₗ[ZMod 2]
    (Fin b → Fin r → Fin d → Fin m → ZMod 2) × (Fin r → Fin d → Fin m → ZMod 2) ×
      (Fin (r + 1) → Fin d → Fin m → ZMod 2) :=
  LinearMap.prod (LinearMap.pi fun q => rX (iB q) (size_iB q) - rX _ size_iL)
    (LinearMap.prod (rX _ size_iA - rX _ size_iL)
      (LinearMap.pi fun i => P ∘ₗ rY i - LinearMap.proj i ∘ₗ zL ∘ₗ rX _ size_iL))

/-- The source of Theorem 4. -/
def psC : Submodule (ZMod 2) (Blocks (psκ r b d ℓ m)) := LinearMap.ker (psRel P)

theorem mem_psC {y : Blocks (psκ r b d ℓ m)} : y ∈ psC P ↔
    (∀ q, rX (iB q) (size_iB q) y = rX _ size_iL y) ∧ rX _ size_iA y = rX _ size_iL y ∧
      ∀ i, P (rY i y) = zL (rX _ size_iL y) i := by
  unfold psC
  rw [LinearMap.mem_ker]
  change ((fun q => rX (iB q) (size_iB q) y - rX _ size_iL y), rX _ size_iA y - rX _ size_iL y,
    fun i => P (rY i y) - zL (rX _ size_iL y) i) = (0, 0, 0) ↔ _
  rw [Prod.mk.injEq, Prod.mk.injEq]
  refine and_congr ?_ (and_congr sub_eq_zero ?_) <;> rw [funext_iff] <;>
    simp only [Pi.zero_apply, sub_eq_zero]

theorem ps_card : ∑ i, Fintype.card (psκ r b d ℓ m i) =
    (r + 1) * (d + ℓ) * m + (b + 2) * (r * (d * m)) := by
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_add, ← size_iA, ← size_iL]
  have e1 : ∀ p : Fin ((r + 1) * (d + ℓ)),
      psSize r b d ℓ m (Fin.castAdd b p).castSucc.castSucc = m := by
    intro p; unfold psSize; rw [ite_eq_left]; exact p.isLt
  have e2 : ∀ q : Fin b, psSize r b d ℓ m (Fin.natAdd ((r + 1) * (d + ℓ)) q).castSucc.castSucc =
      r * (d * m) := fun q => (size_iB q).symm
  simp only [e1, e2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- `K ≥ m (r d + (r+1) ℓ)`, by counting relations. -/
theorem ps_finrank : m * (r * d + (r + 1) * ℓ) ≤ finrank (ZMod 2) (psC (r := r) (b := b) P) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (psRel (r := r) (b := b) P)
  have h2 := Submodule.finrank_le (LinearMap.range (psRel (r := r) (b := b) P))
  have h3 : finrank (ZMod 2) (Blocks (psκ r b d ℓ m)) =
      (r + 1) * (d + ℓ) * m + (b + 2) * (r * (d * m)) := by
    rw [← ps_card, Module.finrank_pi_fintype]
    simp only [Module.finrank_fintype_fun_eq_card]
  rw [h3] at h1
  simp only [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_self,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h2
  unfold psC
  nlinarith

/-- The last two blocks agree. -/
def psψ (z : Blk (psκ r b d ℓ m) (Fin.last (psn r b d ℓ)).castSucc) :
    Blk (psκ r b d ℓ m) (Fin.last (psn r b d ℓ + 1)) :=
  fun j => z (Fin.cast (size_iL.symm.trans size_iA) j)

theorem psψ_injective : Function.Injective (psψ (r := r) (b := b) (d := d) (ℓ := ℓ) (m := m)) := by
  intro z z' h
  funext j
  have := congrFun h (Fin.cast (size_iA.symm.trans size_iL) j)
  simpa [psψ] using this

theorem rX_injective {p p' : Fin (psn r b d ℓ + 2)} (h : r * (d * m) = psSize r b d ℓ m p)
    (h' : r * (d * m) = psSize r b d ℓ m p') {y y' : Blocks (psκ r b d ℓ m)}
    (he : rX p h y = rX p' h' y') (k : Fin (r * (d * m))) :
    y p (Fin.cast h k) = y' p' (Fin.cast h' k) := by
  obtain ⟨⟨i, e, k⟩, rfl⟩ := encX.surjective k
  exact congrFun (congrFun (congrFun he i) e) k

theorem psψ_spec : ∀ y ∈ psC (r := r) (b := b) P,
    y (Fin.last (psn r b d ℓ + 1)) = psψ (y (Fin.last (psn r b d ℓ)).castSucc) := by
  intro y hy
  funext j
  have := rX_injective size_iA size_iL ((mem_psC P).1 hy).2.1 (Fin.cast size_iL.symm j)
  simpa [psψ] using this.symm

end Source

/-! ## The entropy inequality (11) -/

section Entropy

variable {r b d ℓ m : ℕ}
  (P : (Fin (d + ℓ) → Fin m → ZMod 2) →ₗ[ZMod 2] (Fin d → Fin m → ZMod 2))

/-- Budgets: `m d` bits at the last cut, zero elsewhere. -/
def psW (r b d ℓ m : ℕ) : ℕ → ℕ := fun j => if j = psn r b d ℓ + 1 then m * d else 0

/-- Expression (10) is at least (11), for every variational law on the grouped source. -/
theorem ps_entropy (hP : IsMDS P) (hd : 0 < d) (hℓ : 0 < ℓ) {N : ℕ}
    {R : Blocks (κN N (psκ r b d ℓ m)) → ℝ} (hR : IsLaw R)
    (hs : ∀ y, R y ≠ 0 → y ∈ powN N (psC P))
    (f : Blk (κN N (psκ r b d ℓ m)) (Fin.last (psn r b d ℓ)).castSucc →
      Fin (2 ^ (N * (m * d)))) {t β γ δ : ℝ} (hδ : δ = t - b) (hβ : β = 1 - t * ℓ / d)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (ht : 0 ≤ t) (hγ : γ = δ - ((r : ℝ) + 1) / r * β) :
    ∃ (Z : Fin (r + 1) → Blocks (κN N (psκ r b d ℓ m)) → (Fin N → Fin d → Fin m → ZMod 2))
      (g : (Fin (r + 1) → Fin N → Fin d → Fin m → ZMod 2) → Fin (2 ^ (N * (m * d)))),
      (∀ y, R y ≠ 0 → ∑ i, Z i y = 0) ∧
      Hr R (fun y => g fun i => Z i y) ≤ Hr R (fun y i => Z i y) ∧
      (N : ℝ) * (t * (finrank (ZMod 2) (psC (r := r) (b := b) P) : ℝ) - γ * (m * d : ℕ)) +
        β * (∑ i, Hr R (Z i) - ((r : ℝ) + 1) / r * Hr R (fun y i => Z i y)) +
        (1 - γ) * (Hr R (fun y i => Z i y) - Hr R (fun y => g fun i => Z i y)) +
        γ * ((N * (m * d) : ℕ) - Hr R (fun y => g fun i => Z i y)) ≤
      t * ((N : ℝ) * (finrank (ZMod 2) (psC (r := r) (b := b) P) : ℝ) - entropyBits R) +
        ((∑ i : Fin (psn r b d ℓ), Hr R (fun y => y i.castSucc.castSucc)) +
          2 * Hr R (fun y => y (Fin.last (psn r b d ℓ)).castSucc) -
          Hr R (fun y => f (y (Fin.last (psn r b d ℓ)).castSucc)) - entropyBits R) := by
  classical
  -- the variables
  let X : Blocks (κN N (psκ r b d ℓ m)) → (Fin N → Fin r → Fin d → Fin m → ZMod 2) :=
    fun y c => rX _ size_iL (copyMap N _ c y)
  let Y : Fin (r + 1) → Fin (d + ℓ) → Blocks (κN N (psκ r b d ℓ m)) → (Fin N → Fin m → ZMod 2) :=
    fun i j y c => rY i (copyMap N _ c y) j
  let Z : Fin (r + 1) → Blocks (κN N (psκ r b d ℓ m)) → (Fin N → Fin d → Fin m → ZMod 2) :=
    fun i y c => zL (X y c) i
  have hrel : ∀ y, R y ≠ 0 → ∀ c, copyMap N _ c y ∈ psC P := fun y hy c =>
    (Submodule.mem_iInf _).1 (hs y hy) c
  -- `X` determines and is determined by `(Z_i)`
  have hXZ : ∀ y y', X y = X y' ↔ (fun i => Z i y) = fun i => Z i y' := by
    intro y y'
    constructor
    · intro h; funext i; simp only [Z, h]
    · intro h
      funext c i
      have := congrFun (congrFun h i.castSucc) c
      simp only [Z, zL_castSucc] at this
      exact this
  -- every copy of `X` has the entropy of `X`
  have hblkX : ∀ (p : Fin (psn r b d ℓ + 2)) (h : r * (d * m) = psSize r b d ℓ m p),
      (∀ y, R y ≠ 0 → ∀ c, rX p h (copyMap N _ c y) = X y c) →
      ∀ y y', R y ≠ 0 → R y' ≠ 0 → (y p = y' p ↔ X y = X y') := by
    intro p h hp y y' hy hy'
    constructor
    · intro he
      funext c
      rw [← hp y hy c, ← hp y' hy' c]
      funext i e k
      exact congrFun he (c, _)
    · intro he
      funext ⟨c, k⟩
      have h1 : rX p h (copyMap N _ c y) = rX p h (copyMap N _ c y') := by
        rw [hp y hy c, hp y' hy' c, he]
      have := rX_injective h h h1 (Fin.cast h.symm k)
      simpa [copyMap] using this
  have hB : ∀ q : Fin b, ∀ y, R y ≠ 0 → ∀ c,
      rX (iB q) (size_iB q) (copyMap N _ c y) = X y c := fun q y hy c =>
    ((mem_psC P).1 (hrel y hy c)).1 q
  have hA : ∀ y, R y ≠ 0 → ∀ c, rX _ size_iA (copyMap N _ c y) = X y c := fun y hy c =>
    ((mem_psC P).1 (hrel y hy c)).2.1
  have hPY : ∀ y, R y ≠ 0 → ∀ c i, P (rY i (copyMap N _ c y)) = Z i y c := fun y hy c i =>
    ((mem_psC P).1 (hrel y hy c)).2.2 i
  have hYblk : ∀ i j y y', y (iY i j) = y' (iY i j) ↔ Y i j y = Y i j y' := by
    intro i j y y'
    constructor
    · intro h; funext c k; exact congrFun h (c, _)
    · intro h
      funext ⟨c, k⟩
      have := congrFun (congrFun h c) (Fin.cast (size_iY i j).symm k)
      simpa [Y, rY, copyMap] using this
  set h := Hr R X with hh
  have eB : ∀ q : Fin b, Hr R (fun y => y (iB q)) = h := fun q =>
    Hr_eq_of_rel hR _ _ fun y y' a a' => (hblkX _ _ (hB q) y y' a a').symm
  have eA : Hr R (fun y => y (Fin.last (psn r b d ℓ)).castSucc) = h :=
    Hr_eq_of_rel hR _ _ fun y y' a a' => (hblkX _ _ hA y y' a a').symm
  have eY : ∀ i j, Hr R (fun y => y (iY i j)) = Hr R (Y i j) := fun i j =>
    Hr_eq_of_rel hR _ _ fun y y' _ _ => (hYblk i j y y').symm
  have eZ : Hr R (fun y i => Z i y) = h :=
    Hr_eq_of_rel hR _ _ fun y y' _ _ => hXZ y y'
  have eR : entropyBits R = Hr R (fun y => (X y, fun i j => Y i j y)) := by
    rw [← Hr_id R]
    refine Hr_eq_of_rel hR _ _ fun y y' a a' => ⟨fun he => ?_, fun he => by rw [he]⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
    refine funext (ps_cases (fun i j => ?_) (fun q => ?_) ?_ ?_)
    · exact (hYblk i j y y').2 (congrFun (congrFun h2 i) j)
    · exact (hblkX _ _ (hB q) y y' a a').2 h1
    · exact (hblkX _ _ hA y y' a a').2 h1
    · exact (hblkX _ size_iL (fun _ _ _ => rfl) y y' a a').2 h1
  -- the gadget inequality for each `i`
  have hgad : ∀ i, β * Hr R (Z i) + (1 + t) * (Hr R (fun y => (X y, fun j => Y i j y)) - h) ≤
      ∑ j, Hr R (Y i j) := by
    intro i
    refine gadget_ineq hR hd hℓ X (Z i) (Y i) ?_ ?_ ?_ hβ hβ0 hβ1
    · intro y y' _ _ he; simp only [Z, he]
    · intro y y' a a' he
      funext c
      rw [← hPY y a c i, ← hPY y' a' c i]
      congr 1
      funext j
      exact congrFun (he j) c
    · intro y y' a a' he T hT hj j
      funext c
      have h1 : rY i (copyMap N _ c y) - rY i (copyMap N _ c y') = 0 := by
        refine hP _ ?_ T hT fun j hjT => ?_
        · rw [map_sub, hPY y a c i, hPY y' a' c i]
          simp only [Z, he, sub_self]
        · rw [Pi.sub_apply, sub_eq_zero]
          exact congrFun (hj j hjT) c
      exact congrFun (sub_eq_zero.1 h1) j
  have hsub := Hr_cond_pi_le hR X (fun i y j => Y i j y)
  rw [← eR] at hsub
  have hgs := Finset.sum_le_sum fun i (_ : i ∈ univ) => hgad i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hgs
  -- the sum over blocks
  have hblocks : ∑ i : Fin (psn r b d ℓ), Hr R (fun y => y i.castSucc.castSucc) =
      ∑ i, ∑ j, Hr R (Y i j) + b * h := by
    rw [Fin.sum_univ_add, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => eY i j
    · have e : ∀ q : Fin b, Hr R (fun y => y (Fin.natAdd ((r + 1) * (d + ℓ)) q).castSucc.castSucc) =
          h := eB
      simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- the label
  obtain ⟨y0, _⟩ := exists_pos_of_isLaw hR
  let g : (Fin (r + 1) → Fin N → Fin d → Fin m → ZMod 2) → Fin (2 ^ (N * (m * d))) := fun z =>
    if H : ∃ y, R y ≠ 0 ∧ (fun i => Z i y) = z then f (H.choose (Fin.last (psn r b d ℓ)).castSucc)
    else f (y0 (Fin.last (psn r b d ℓ)).castSucc)
  have eg : Hr R (fun y => g fun i => Z i y) =
      Hr R (fun y => f (y (Fin.last (psn r b d ℓ)).castSucc)) := by
    refine Hr_congr fun y hy => ?_
    have H : ∃ y', R y' ≠ 0 ∧ (fun i => Z i y') = fun i => Z i y := ⟨y, hy, rfl⟩
    simp only [g, H, ↓reduceDIte]
    congr 1
    exact (hblkX _ _ hA _ _ H.choose_spec.1 hy).2 ((hXZ _ _).2 H.choose_spec.2)
  refine ⟨Z, g, ?_, Hr_comp_le hR _ g, ?_⟩
  · intro y _
    funext c
    rw [Finset.sum_apply]
    exact zL_sum (X y c)
  · rw [eg, eZ, hblocks, eA]
    set F := Hr R (fun y => f (y (Fin.last (psn r b d ℓ)).castSucc))
    set SZ := ∑ i, Hr R (Z i)
    set u := entropyBits R - h with hu
    have hER : entropyBits R = h + u := by rw [hu]; ring
    rw [hER]
    have h1 := mul_le_mul_of_nonneg_left hsub (by linarith : 0 ≤ 1 + t)
    have key : β * SZ + (1 + t) * u ≤ ∑ i, ∑ j, Hr R (Y i j) := by linarith
    push_cast
    have e : (b : ℝ) = t - δ := by rw [hδ]; ring
    have e2 : ((r : ℝ) + 1) / r * β = δ - γ := by rw [hγ]; ring
    have e3 : β * (SZ - ((r : ℝ) + 1) / r * h) = β * SZ - (δ - γ) * h := by rw [← e2]; ring
    rw [e3, e]
    linarith

end Entropy

end AffineMemory
