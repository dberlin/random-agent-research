module

public import AffineMem.Extremizer1

/-! # The entropy extremizer identity (4)

For a binary space `E`, linear maps `L j` and nonnegative weights `a j`, with
`T(X) = H(X) - ∑ j, a j * H(L j X)`,
`max_X T(X) = max_U (dim U - ∑ j, a j * dim (L j U))`,
over laws supported in a subspace `W` and subspaces `U ≤ W`.

The proof is the paper's doubling argument: a maximizer of largest entropy is, by the chain
rule and the equality case of subadditivity, independent of its sum with an independent
copy, hence uniform on a coset of a subgroup. -/

@[expose] public section

namespace AffineMemory

open Finset Module

section Doubling

variable {E : Type*} [AddCommGroup E] [Fintype E]

/-- The law of two independent copies. -/
def prodLaw (X : E → ℝ) : E × E → ℝ := fun p => X p.1 * X p.2

/-- The sum map. -/
def sumMap : E × E → E := fun p => p.1 + p.2

/-- The law of the sum `S = X + Y` of two independent copies. -/
noncomputable def convLaw (X : E → ℝ) : E → ℝ := pushLaw sumMap (prodLaw X)

/-- The law of `Y` given `X + Y = z`. -/
noncomputable def condSum (X : E → ℝ) (z : E) : E → ℝ :=
  pushLaw Prod.snd (condOn sumMap (prodLaw X) z)

omit [AddCommGroup E] in
theorem prodLaw_isLaw {X : E → ℝ} (hX : IsLaw X) : IsLaw (prodLaw X) where
  nonneg p := mul_nonneg (hX.nonneg _) (hX.nonneg _)
  sum_one := by
    unfold prodLaw
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, hX.sum_one, mul_one]

omit [AddCommGroup E] [Fintype E] in
theorem prodLaw_pos {X : E → ℝ} (hX : ∀ x, 0 ≤ X x) {p : E × E} (hp : 0 < prodLaw X p) :
    0 < X p.1 ∧ 0 < X p.2 := by
  have h1 : X p.1 ≠ 0 := fun h => by simp [prodLaw, h] at hp
  have h2 : X p.2 ≠ 0 := fun h => by simp [prodLaw, h] at hp
  exact ⟨(hX _).lt_of_ne h1.symm, (hX _).lt_of_ne h2.symm⟩

theorem convLaw_isLaw {X : E → ℝ} (hX : IsLaw X) : IsLaw (convLaw X) :=
  pushLaw_isLaw _ (prodLaw_isLaw hX)

theorem condSum_isLaw {X : E → ℝ} (hX : IsLaw X) {z : E} (hz : 0 < convLaw X z) :
    IsLaw (condSum X z) :=
  pushLaw_isLaw _ (condOn_isLaw (prodLaw_isLaw hX).nonneg sumMap hz)

theorem convLaw_support {X : E → ℝ} (hX : IsLaw X) (W : AddSubgroup E)
    (hW : ∀ x, 0 < X x → x ∈ W) {z : E} (hz : 0 < convLaw X z) : z ∈ W := by
  obtain ⟨p, hp, hpos⟩ := ent_pos_of_pushLaw_pos _ (prodLaw_isLaw hX).nonneg hz
  obtain ⟨h1, h2⟩ := prodLaw_pos hX.nonneg hpos
  rw [← hp]
  exact W.add_mem (hW _ h1) (hW _ h2)

theorem condSum_support {X : E → ℝ} (hX : IsLaw X) (W : AddSubgroup E)
    (hW : ∀ x, 0 < X x → x ∈ W) {z y : E} (hy : 0 < condSum X z y) : y ∈ W := by
  obtain ⟨p, hp, hpos⟩ := ent_pos_of_pushLaw_pos _
    (condOn_nonneg (prodLaw_isLaw hX).nonneg sumMap z) hy
  obtain ⟨_, h2⟩ := prodLaw_pos hX.nonneg (condOn_pos (prodLaw_isLaw hX).nonneg sumMap hpos).2
  rw [← hp]
  exact hW _ h2

omit [Fintype E] in
theorem shear_injective : Function.Injective (fun q : E × E => (q.1 + q.2, q.2)) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, rfl⟩ := h
  rw [add_left_inj] at h1
  rw [h1]

/-- `H(X + Y, Y) = 2 H(X)` for independent copies. -/
theorem entropyBits_shear_prodLaw {X : E → ℝ} (hX : IsLaw X) :
    entropyBits (pushLaw (fun ω : E × E => (sumMap ω, Prod.snd ω)) (prodLaw X)) =
      2 * entropyBits X := by
  have h := entropyBits_pushLaw_injective (shear_injective (E := E)) (prodLaw X)
  have h2 : entropyBits (prodLaw X) = entropyBits X + entropyBits X :=
    entropyBits_prod hX.sum_one hX.sum_one
  rw [two_mul, ← h2, ← h]
  rfl

/-- The joint law of `(X + Y, Y)`. -/
theorem pushLaw_shear_apply (X : E → ℝ) (z y : E) :
    pushLaw (fun ω : E × E => (sumMap ω, Prod.snd ω)) (prodLaw X) (z, y) = X (z - y) * X y := by
  have h := ent_pushLaw_injective_apply (shear_injective (E := E)) (prodLaw X) (z - y, y)
  simp only [sub_add_cancel] at h
  exact h

/-- Chain rule for the entropy of two independent copies. -/
theorem ent_doubling_entropy {X : E → ℝ} (hX : IsLaw X) :
    2 * entropyBits X = entropyBits (convLaw X) +
      ∑ z, convLaw X z * entropyBits (condSum X z) := by
  rw [← entropyBits_shear_prodLaw hX]
  exact ent_chain (prodLaw_isLaw hX).nonneg sumMap Prod.snd

/-- Chain rule and data processing in an additive image. -/
theorem ent_doubling_map {F' : Type*} [AddCommGroup F'] [Fintype F'] (L : E →+ F')
    {X : E → ℝ} (hX : IsLaw X) :
    ∑ z, convLaw X z * entropyBits (pushLaw L (condSum X z)) ≤
      2 * entropyBits (pushLaw L X) - entropyBits (pushLaw L (convLaw X)) := by
  have hP := prodLaw_isLaw hX
  have c1 := ent_chain hP.nonneg sumMap (fun p : E × E => L p.2)
  have dp := ent_data_processing hP sumMap L (fun p : E × E => L p.2)
  have e1 : pushLaw (fun ω : E × E => L (sumMap ω)) (prodLaw X) = pushLaw L (convLaw X) :=
    (ent_pushLaw_comp sumMap L (prodLaw X)).symm
  have e2 : entropyBits (pushLaw (fun ω : E × E => (L (sumMap ω), L ω.2)) (prodLaw X)) =
      2 * entropyBits (pushLaw L X) := by
    have hc := ent_pushLaw_comp (fun p : E × E => (L p.1, L p.2))
      (fun q : F' × F' => (q.1 + q.2, q.2)) (prodLaw X)
    have hfun : pushLaw (fun ω : E × E => (L (sumMap ω), L ω.2)) (prodLaw X) =
        pushLaw (fun q : F' × F' => (q.1 + q.2, q.2))
          (pushLaw (fun p : E × E => (L p.1, L p.2)) (prodLaw X)) := by
      rw [hc]
      refine congrArg (fun f => pushLaw f (prodLaw X)) ?_
      funext ω
      simp [sumMap]
    have hl := pushLaw_isLaw L hX
    rw [hfun, entropyBits_pushLaw_injective shear_injective,
      show prodLaw X = fun p : E × E => X p.1 * X p.2 from rfl, ent_pushLaw_prodMap,
      entropyBits_prod hl.sum_one hl.sum_one, two_mul]
  have e3 : ∀ z, pushLaw L (condSum X z) =
      pushLaw (fun p : E × E => L p.2) (condOn sumMap (prodLaw X) z) :=
    fun z => ent_pushLaw_comp Prod.snd L _
  rw [e1, e2] at dp
  simp only [e3]
  unfold convLaw at *
  linarith

end Doubling

section Main

variable {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
  {ι : Type*} [Fintype ι] {F : ι → Type*} [∀ j, AddCommGroup (F j)]
  [∀ j, Module (ZMod 2) (F j)] [∀ j, Fintype (F j)]

/-- The functional `T(X) = H(X) - ∑ j, a j * H(L j X)`. -/
noncomputable def entT (L : ∀ j, E →ₗ[ZMod 2] F j) (a : ι → ℝ) (X : E → ℝ) : ℝ :=
  entropyBits X - ∑ j, a j * entropyBits (pushLaw (L j) X)

variable (L : ∀ j, E →ₗ[ZMod 2] F j) (a : ι → ℝ)

/-- The doubling inequality `2 T(X) ≤ T(S) + ∑_z P(S = z) T(Y | S = z)`. -/
theorem ent_doubling (ha : ∀ j, 0 ≤ a j) {X : E → ℝ} (hX : IsLaw X) :
    2 * entT L a X ≤ entT L a (convLaw X) + ∑ z, convLaw X z * entT L a (condSum X z) := by
  have hH := ent_doubling_entropy hX
  have hj : ∀ j, ∑ z, convLaw X z * entropyBits (pushLaw (L j) (condSum X z)) ≤
      2 * entropyBits (pushLaw (L j) X) - entropyBits (pushLaw (L j) (convLaw X)) :=
    fun j => ent_doubling_map (L j).toAddMonoidHom hX
  unfold entT
  have e : ∑ z, convLaw X z * (entropyBits (condSum X z) -
        ∑ j, a j * entropyBits (pushLaw (L j) (condSum X z))) =
      ∑ z, convLaw X z * entropyBits (condSum X z) -
        ∑ j, a j * ∑ z, convLaw X z * entropyBits (pushLaw (L j) (condSum X z)) := by
    simp only [mul_sub, sum_sub_distrib, mul_sum]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun z _ => by ring
  have hsum : ∑ j, a j * ∑ z, convLaw X z * entropyBits (pushLaw (L j) (condSum X z)) ≤
      ∑ j, a j * (2 * entropyBits (pushLaw (L j) X) -
        entropyBits (pushLaw (L j) (convLaw X))) :=
    sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hj j) (ha j)
  have e2 : ∑ j, a j * (2 * entropyBits (pushLaw (L j) X) -
        entropyBits (pushLaw (L j) (convLaw X))) =
      2 * ∑ j, a j * entropyBits (pushLaw (L j) X) -
        ∑ j, a j * entropyBits (pushLaw (L j) (convLaw X)) := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [e]
  linarith

/-- The sum of two independent copies of a maximizer is a maximizer. -/
theorem ent_conv_isMax (ha : ∀ j, 0 ≤ a j) (W : Submodule (ZMod 2) E) {X : E → ℝ}
    (hX : IsLaw X) (hW : ∀ x, 0 < X x → x ∈ W)
    (hmax : ∀ Y : E → ℝ, IsLaw Y → (∀ x, 0 < Y x → x ∈ W) → entT L a Y ≤ entT L a X) :
    entT L a (convLaw X) = entT L a X := by
  have hS := convLaw_isLaw hX
  have hW' : ∀ x, 0 < X x → x ∈ W.toAddSubgroup := hW
  have d := ent_doubling L a ha hX
  have hb : ∑ z, convLaw X z * entT L a (condSum X z) ≤ ∑ z, convLaw X z * entT L a X := by
    refine sum_le_sum fun z _ => ?_
    rcases (hS.nonneg z).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left
        (hmax _ (condSum_isLaw hX hpos) fun y hy => condSum_support hX _ hW' hy) hpos.le
  rw [← sum_mul, hS.sum_one, one_mul] at hb
  refine le_antisymm (hmax _ hS fun z hz => convLaw_support hX _ hW' hz) ?_
  linarith

omit [Module (ZMod 2) E] in
/-- If the sum has no more entropy than one copy, the sum is independent of each copy. -/
theorem ent_conv_indep {X : E → ℝ} (hX : IsLaw X)
    (hH : entropyBits (convLaw X) ≤ entropyBits X) :
    ∀ z y, X (z - y) * X y = convLaw X z * X y := by
  have hJ : IsLaw (pushLaw (fun ω : E × E => (sumMap ω, Prod.snd ω)) (prodLaw X)) :=
    pushLaw_isLaw _ (prodLaw_isLaw hX)
  have h₁ : ∀ z, ∑ y, pushLaw (fun ω : E × E => (sumMap ω, Prod.snd ω)) (prodLaw X) (z, y) =
      convLaw X z := fun z => ent_sum_pushLaw_pair sumMap Prod.snd (prodLaw X) z
  have h₂ : ∀ y, ∑ z, pushLaw (fun ω : E × E => (sumMap ω, Prod.snd ω)) (prodLaw X) (z, y) =
      X y := by
    intro y
    simp only [pushLaw_shear_apply]
    rw [← sum_mul]
    have : ∑ z, X (z - y) = 1 := by
      rw [← hX.sum_one]
      exact Fintype.sum_equiv (Equiv.subRight y) _ _ (fun z => rfl)
    rw [this, one_mul]
  have := ent_indep_of_entropy_le hJ h₁ h₂
    (by rw [entropyBits_shear_prodLaw hX]; linarith)
  intro z y
  rw [← this z y, pushLaw_shear_apply]

/-- A law that is independent of its sum with an independent copy is, after a translation,
uniform on a subspace. -/
theorem ent_uniform_of_indep (W : Submodule (ZMod 2) E) {X : E → ℝ} (hX : IsLaw X)
    (hW : ∀ x, 0 < X x → x ∈ W)
    (hind : ∀ z y, X (z - y) * X y = convLaw X z * X y) :
    ∃ U : Submodule (ZMod 2) E, U ≤ W ∧
      ∃ x0, (fun u => X (u + x0)) = unifOn (U : Set E) := by
  classical
  obtain ⟨x0, _, hx0'⟩ := exists_ne_zero_of_sum_ne_zero (hX.sum_one.trans_ne one_ne_zero)
  have hx0 : 0 < X x0 := (hX.nonneg x0).lt_of_ne hx0'.symm
  have hS : ∀ y, 0 < X y → ∀ z, X (z - y) = convLaw X z := fun y hy z =>
    mul_right_cancel₀ hy.ne' (hind z y)
  let U : Submodule (ZMod 2) E :=
    { carrier := {g | ∀ u, X (u + g) = X u}
      add_mem' := by
        intro g h hg hh u
        rw [← add_assoc, hh, hg]
      zero_mem' := by
        intro u
        rw [add_zero]
      smul_mem' := by
        intro c g hg
        have hc : c = 0 ∨ c = 1 := by
          revert c
          decide
        rcases hc with rfl | rfl
        · intro u
          rw [zero_smul, add_zero]
        · rw [one_smul]
          exact hg }
  have hmem : ∀ g, g ∈ U ↔ ∀ u, X (u + g) = X u := fun g => Iff.rfl
  have hdiff : ∀ x, 0 < X x → x - x0 ∈ U := by
    intro x hx
    rw [hmem]
    intro u
    have := (hS x0 hx0 (u + x)).trans (hS x hx (u + x)).symm
    rw [add_sub_cancel_right] at this
    rw [← add_sub_assoc]
    exact this
  have hUW : U ≤ W := by
    intro g hg
    have h1 : 0 < X (x0 + g) := by
      rw [(hmem g).1 hg x0]
      exact hx0
    have := W.sub_mem (hW _ h1) (hW _ hx0)
    rw [add_sub_cancel_left] at this
    exact this
  refine ⟨U, hUW, x0, ?_⟩
  have hform : ∀ u, X (u + x0) = if u ∈ (U : Set E) then X x0 else 0 := by
    intro u
    split
    · rename_i hu
      rw [add_comm]
      exact (hmem u).1 hu x0
    · rename_i hu
      by_contra hne
      have hpos : 0 < X (u + x0) := (hX.nonneg _).lt_of_ne (Ne.symm hne)
      have := hdiff _ hpos
      rw [add_sub_cancel_right] at this
      exact hu this
  have hsum1 : ∑ u, X (u + x0) = 1 := by
    rw [← hX.sum_one]
    exact Fintype.sum_equiv (Equiv.addRight x0) _ _ (fun z => rfl)
  have hsum2 : ∑ u, (if u ∈ (U : Set E) then X x0 else 0) = 1 := by
    rw [← hsum1]
    exact sum_congr rfl fun u _ => (hform u).symm
  rw [Finset.sum_ite, sum_const, sum_const_zero, add_zero, grp_card_filter_mem,
    nsmul_eq_mul] at hsum2
  have hc := eq_inv_of_mul_eq_one_right hsum2
  funext u
  rw [hform u]
  unfold unifOn
  rw [hc]

/-- `T` of a translate of the uniform law on a subspace. -/
theorem entT_of_translate_unifOn {X : E → ℝ} {U : Submodule (ZMod 2) E} {x0 : E}
    (h : (fun u => X (u + x0)) = unifOn (U : Set E)) :
    entT L a X = (finrank (ZMod 2) U : ℝ) -
      ∑ j, a j * (finrank (ZMod 2) (U.map (L j)) : ℝ) := by
  classical
  have h0 : entropyBits X = finrank (ZMod 2) U := by
    rw [← entropyBits_unifOn_submodule' U, ← h]
    exact (entropyBits_comp_equiv (Equiv.addRight x0) X).symm
  have hj : ∀ j, entropyBits (pushLaw (L j) X) = finrank (ZMod 2) (U.map (L j)) := by
    intro j
    have hp : pushLaw (L j) (fun u => X (u + x0)) =
        fun v => pushLaw (L j) X (v + L j x0) := by
      funext v
      simp only [ent_pushLaw_apply]
      exact Fintype.sum_equiv (Equiv.addRight x0) _ _ (fun u => by simp [map_add])
    rw [← entropyBits_unifOn_submodule' (U.map (L j)), ← pushLaw_unifOn_submodule, ← h, hp]
    exact (entropyBits_comp_equiv (Equiv.addRight (L j x0)) (pushLaw (L j) X)).symm
  unfold entT
  rw [h0]
  simp only [hj]

/-- The easy direction of (4): the uniform law on a subspace `U ≤ W` is a law supported in
`W` with `T = dim U - ∑ j, a j * dim (L j U)`. -/
theorem entT_unifOn (W U : Submodule (ZMod 2) E) (hU : U ≤ W) :
    IsLaw (unifOn (U : Set E)) ∧ (∀ x, 0 < unifOn (U : Set E) x → x ∈ W) ∧
      entT L a (unifOn (U : Set E)) = (finrank (ZMod 2) U : ℝ) -
        ∑ j, a j * (finrank (ZMod 2) (U.map (L j)) : ℝ) := by
  classical
  refine ⟨unifOn_isLaw ⟨0, U.zero_mem⟩, fun x hx => ?_, ?_⟩
  · unfold unifOn at hx
    split at hx
    · rename_i h
      exact hU h
    · exact absurd hx (lt_irrefl _)
  · exact entT_of_translate_unifOn L a (x0 := 0) (by simp)

/-- A maximizer of `T` of largest entropy has `T = dim U - ∑ j, a j * dim (L j U)` for a
subspace `U ≤ W`. -/
theorem entT_maximizer (ha : ∀ j, 0 ≤ a j) (W : Submodule (ZMod 2) E) {X : E → ℝ}
    (hX : IsLaw X) (hW : ∀ x, 0 < X x → x ∈ W)
    (hmax : ∀ Y : E → ℝ, IsLaw Y → (∀ x, 0 < Y x → x ∈ W) → entT L a Y ≤ entT L a X)
    (hent : ∀ Y : E → ℝ, IsLaw Y → (∀ x, 0 < Y x → x ∈ W) → entT L a Y = entT L a X →
      entropyBits Y ≤ entropyBits X) :
    ∃ U : Submodule (ZMod 2) E, U ≤ W ∧
      entT L a X = (finrank (ZMod 2) U : ℝ) -
        ∑ j, a j * (finrank (ZMod 2) (U.map (L j)) : ℝ) := by
  have hT := ent_conv_isMax L a ha W hX hW hmax
  have hW' : ∀ x, 0 < X x → x ∈ W.toAddSubgroup := hW
  have hH := hent _ (convLaw_isLaw hX) (fun z hz => convLaw_support hX _ hW' hz) hT
  obtain ⟨U, hU, x0, h⟩ := ent_uniform_of_indep W hX hW (ent_conv_indep hX hH)
  exact ⟨U, hU, entT_of_translate_unifOn L a h⟩

theorem continuous_entT : Continuous (entT L a) := by
  unfold entT
  exact continuous_entropyBits.sub (continuous_finsetSum _ fun j _ =>
    continuous_const.mul (continuous_entropyBits.comp (continuous_pushLaw (L j))))

/-- The laws supported in `W` form a compact set. -/
theorem isCompact_laws (W : Submodule (ZMod 2) E) :
    IsCompact {X : E → ℝ | IsLaw X ∧ ∀ x, x ∉ W → X x = 0} := by
  have hset : {X : E → ℝ | IsLaw X ∧ ∀ x, x ∉ W → X x = 0} =
      ({X : E → ℝ | ∀ x, 0 ≤ X x} ∩ {X : E → ℝ | ∑ x, X x = 1}) ∩
        {X : E → ℝ | ∀ x, x ∉ W → X x = 0} := by
    ext X
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1.nonneg, h1.sum_one⟩, h2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h1, h2⟩, h3⟩
  have h1 : IsClosed {X : E → ℝ | ∀ x, 0 ≤ X x} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)
  have h2 : IsClosed {X : E → ℝ | ∑ x, X x = 1} :=
    isClosed_eq (continuous_finsetSum _ fun x _ => continuous_apply x) continuous_const
  have h3 : IsClosed {X : E → ℝ | ∀ x, x ∉ W → X x = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply x) continuous_const
  have hcl : IsClosed {X : E → ℝ | IsLaw X ∧ ∀ x, x ∉ W → X x = 0} := by
    rw [hset]
    exact (h1.inter h2).inter h3
  refine (isCompact_univ_pi fun _ : E => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    hcl ?_
  rintro X ⟨hX, _⟩ x _
  refine ⟨hX.nonneg x, ?_⟩
  rw [← hX.sum_one]
  exact single_le_sum (f := X) (fun y _ => hX.nonneg y) (mem_univ x)

/-- The entropy extremizer identity (4), the nontrivial direction: for every law `X`
supported in `W` there is a subspace `U ≤ W` with
`T(X) ≤ dim U - ∑ j, a j * dim (L j U)`.  (The subspace is in fact the same for all `X`:
see `entropy_extremizer_uniform`.) -/
theorem entropy_extremizer_uniform (ha : ∀ j, 0 ≤ a j) (W : Submodule (ZMod 2) E) :
    ∃ U : Submodule (ZMod 2) E, U ≤ W ∧ ∀ X : E → ℝ, IsLaw X → (∀ x, 0 < X x → x ∈ W) →
      entropyBits X - ∑ j, a j * entropyBits (pushLaw (L j) X) ≤
        (finrank (ZMod 2) U : ℝ) - ∑ j, a j * (finrank (ZMod 2) (U.map (L j)) : ℝ) := by
  classical
  have hmemK : ∀ X : E → ℝ, IsLaw X → (∀ x, 0 < X x → x ∈ W) →
      X ∈ {X : E → ℝ | IsLaw X ∧ ∀ x, x ∉ W → X x = 0} := by
    intro X hX hW
    refine ⟨hX, fun x hx => ?_⟩
    by_contra hne
    exact hx (hW x ((hX.nonneg x).lt_of_ne (Ne.symm hne)))
  have hofK : ∀ X : E → ℝ, X ∈ {X : E → ℝ | IsLaw X ∧ ∀ x, x ∉ W → X x = 0} →
      ∀ x, 0 < X x → x ∈ W := by
    rintro X ⟨_, h⟩ x hx
    by_contra hne
    exact hx.ne' (h x hne)
  have hK := isCompact_laws W
  have hne : {X : E → ℝ | IsLaw X ∧ ∀ x, x ∉ W → X x = 0}.Nonempty :=
    ⟨_, hmemK _ (entT_unifOn L a W ⊥ bot_le).1 (entT_unifOn L a W ⊥ bot_le).2.1⟩
  obtain ⟨X₁, hX₁, hmax₁⟩ := hK.exists_isMaxOn hne (continuous_entT L a).continuousOn
  have hM : IsCompact ({X : E → ℝ | IsLaw X ∧ ∀ x, x ∉ W → X x = 0} ∩
      entT L a ⁻¹' {entT L a X₁}) :=
    hK.inter_right (isClosed_singleton.preimage (continuous_entT L a))
  obtain ⟨X₂, hX₂, hmax₂⟩ := hM.exists_isMaxOn ⟨X₁, hX₁, rfl⟩
    (continuous_entropyBits (Ω := E)).continuousOn
  have hT₂ : entT L a X₂ = entT L a X₁ := hX₂.2
  obtain ⟨U, hU, hTU⟩ := entT_maximizer L a ha W hX₂.1.1 (hofK _ hX₂.1)
    (fun Y hY hYW => by
      rw [hT₂]
      exact hmax₁ (hmemK Y hY hYW))
    (fun Y hY hYW hYT => hmax₂ ⟨hmemK Y hY hYW, hYT.trans hT₂⟩)
  refine ⟨U, hU, fun X hX hW => ?_⟩
  rw [← hTU, hT₂]
  exact hmax₁ (hmemK X hX hW)

/-- The entropy extremizer identity (4), the nontrivial direction. -/
theorem entropy_extremizer {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    {ι : Type*} [Fintype ι] {F : ι → Type*} [∀ j, AddCommGroup (F j)]
    [∀ j, Module (ZMod 2) (F j)]
    [∀ j, Fintype (F j)] (L : ∀ j, E →ₗ[ZMod 2] F j) (a : ι → ℝ) (ha : ∀ j, 0 ≤ a j)
    (W : Submodule (ZMod 2) E) {X : E → ℝ} (hX : IsLaw X) (hW : ∀ x, 0 < X x → x ∈ W) :
    ∃ U : Submodule (ZMod 2) E, U ≤ W ∧
      entropyBits X - ∑ j, a j * entropyBits (pushLaw (L j) X) ≤
        (Module.finrank (ZMod 2) U : ℝ) -
          ∑ j, a j * (Module.finrank (ZMod 2) (U.map (L j)) : ℝ) := by
  obtain ⟨U, hU, h⟩ := entropy_extremizer_uniform L a ha W
  exact ⟨U, hU, h X hX hW⟩

/-- The easy direction of (4): for `U ≤ W` the uniform law on `U` is a law supported in `W`
whose value of `T` is `dim U - ∑ j, a j * dim (L j U)`. -/
theorem entropy_extremizer_converse {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] {ι : Type*} [Fintype ι] {F : ι → Type*} [∀ j, AddCommGroup (F j)]
    [∀ j, Module (ZMod 2) (F j)] [∀ j, Fintype (F j)] (L : ∀ j, E →ₗ[ZMod 2] F j)
    (a : ι → ℝ) (W U : Submodule (ZMod 2) E) (hU : U ≤ W) :
    IsLaw (unifOn (U : Set E)) ∧ (∀ x, 0 < unifOn (U : Set E) x → x ∈ W) ∧
      entropyBits (unifOn (U : Set E)) -
          ∑ j, a j * entropyBits (pushLaw (L j) (unifOn (U : Set E))) =
        (Module.finrank (ZMod 2) U : ℝ) -
          ∑ j, a j * (Module.finrank (ZMod 2) (U.map (L j)) : ℝ) :=
  entT_unifOn L a W U hU

end Main

end AffineMemory

end
