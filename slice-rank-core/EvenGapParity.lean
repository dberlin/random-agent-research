module
public import EvenGapEnvelope
@[expose] public section
noncomputable section
namespace SliceCore.Block.JointKernel.EvenGap
open Classical Module Submodule
variable {F V Z I : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup Z] [Module F Z] [FiniteDimensional F Z] [Fintype I]

/-- Compare against the empty image optimizer without demanding it be greatest.
The transferred kernel subspace is still optimal. -/
theorem intersect_best (K : I → Submodule F V) (L : I → Submodule F Z) (m : ℕ)
    (U : Submodule F V) (hu : Best K 2 m U) (hb : Best L 2 m ⊥)
    (T : V →ₗ[F] Z) (σ : Equiv.Perm I) (h : ∀ y, (K y).map T ≤ L (σ y)) :
    Best K 2 m (U ⊓ T.ker) := by
  let B : Submodule F Z := ⊥
  let A := U ⊓ B.comap T
  let C := B ⊔ U.map T
  have gain : mass K U + mass L B ≤ mass K A + mass L C := by
    unfold mass
    rw [← Equiv.sum_comp σ (fun j => finrank F (L j ⊓ B : Submodule F Z)),
        ← Equiv.sum_comp σ (fun j => finrank F (L j ⊓ C : Submodule F Z)),
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun y _ => inter_gain T U (K y) B (L (σ y)) (h y)
  have dim : finrank F U + finrank F B = finrank F A + finrank F C := transfer_dim T U B
  have cost := congrArg (m * ·) dim
  simp only [Nat.mul_add] at cost
  change Best K 2 m A
  intro D
  have := hu D
  have p := hb C
  unfold B at gain cost
  omega

omit [FiniteDimensional F Z] in
theorem parity (K : I → Submodule F V) (e : ℕ) (pos : e < finrank F V)
    (half : 2 * mass K ⊤ = Fintype.card I * finrank F V + Fintype.card I * e)
    (full : Best K 2 (Fintype.card I) ⊤)
    (close : ∀ U, Best K 2 (Fintype.card I) U → ∀ j, Best K 2 (Fintype.card I) (U ⊓ K j))
    (W : Submodule F V) (dim : finrank F W = e) (sub : ∀ j, W ≤ K j) :
    Even (Fintype.card I) := by
  let P (n : ℕ) := ∃ H : Submodule F V, finrank F H = n ∧ e < n ∧ W ≤ H ∧
    Best K 2 (Fintype.card I) H
  have ex : ∃ n, P n := ⟨_, ⊤, finrank_top F V, pos, le_top, full⟩
  obtain ⟨H,hd,hpos,wh,best⟩ := Nat.find_spec ex
  let S := Finset.univ.filter fun i => H ≤ K i
  let d := finrank F H - e
  have split : finrank F H = d + e := (Nat.sub_add_cancel (hd.symm ▸ hpos.le : e ≤ finrank F H)).symm
  have piece (i : I) : finrank F (K i ⊓ H : Submodule F V) = (if i ∈ S then d else 0) + e := by
    rw [inf_comm]
    split
    next h => rw [inf_eq_left.mpr (Finset.mem_filter.mp h).2, split]
    next h =>
      have le : W ≤ H ⊓ K i := le_inf wh (sub i)
      have bound := finrank_mono le
      by_contra! bad
      have larger : e < finrank F (H ⊓ K i : Submodule F V) := by omega
      have min := Nat.find_min' ex ⟨_,rfl,larger,le,close H best i⟩
      have eq : H ⊓ K i = H := eq_of_le_of_finrank_le inf_le_left (hd.le.trans min)
      exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, inf_eq_left.mp eq⟩)
  have value : mass K H = S.card * d + Fintype.card I * e := by
    unfold mass
    simp_rw [piece]
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter, Finset.sum_const, Finset.sum_const, Finset.card_univ, smul_eq_mul, smul_eq_mul]
  have a := best ⊤
  have b := full H
  rw [finrank_top, value, split, Nat.mul_add (Fintype.card I)] at a b
  refine ⟨S.card, Nat.eq_of_mul_eq_mul_right (show 0 < d by omega) ?_⟩
  rw [Nat.add_mul]
  omega

omit [FiniteDimensional F V] in
theorem mass_top (K : I → Submodule F V) : mass K ⊤ = ∑ j, finrank F (K j) :=
  Finset.sum_congr rfl fun j _ => congrArg (fun A : Submodule F V => finrank F A)
    (show K j ⊓ ⊤ = K j by rw [inf_top_eq])

omit [FiniteDimensional F V] [FiniteDimensional F Z] [Fintype I] in
theorem swap_sample (T : I → V →ₗ[F] Z)
    (tangent : ∀ i j, (LinearMap.ker (T i)).map (T j) ≤ LinearMap.range (T i))
    (j : I) (i : Option I) :
    let S : Option I → V →ₗ[F] Z := fun a => Option.elim a 0 T
    (S i).ker.map (T j) ≤ (S (Equiv.swap none (some j) i)).range := by
  intro S
  cases i with
  | none =>
    rw [Equiv.swap_apply_left]
    exact fun _ ⟨v, _, hv⟩ => ⟨v, hv⟩
  | some i =>
    by_cases same : i = j
    · subst i
      rw [Equiv.swap_apply_right]
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨0, (map_zero _).trans (LinearMap.mem_ker.mp hv).symm⟩
    · rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using same)]
      exact tangent i j

/-- A tangent family attaining the extra-sample comparison with no intermediate
optimal compression has odd cardinality. -/
theorem odd_samples (T : I → V →ₗ[F] Z) (e : ℕ) (pos : e < finrank F V)
    (rigid : ∀ U B, (∀ j, Submodule.map (T j) U ≤ B) → finrank F U ≤ finrank F B + e ∧
      (finrank F U = finrank F B + e → finrank F B = 0 ∨ finrank F U = finrank F V))
    (tangent : ∀ i j, (LinearMap.ker (T i)).map (T j) ≤ LinearMap.range (T i))
    (eq : (Fintype.card I + 1) * (finrank F V - e) =
      2 * ∑ j, finrank F (LinearMap.range (T j))) : Odd (Fintype.card I) := by
  let S : Option I → V →ₗ[F] Z := fun i => Option.elim i 0 T
  let K := fun i => LinearMap.ker (S i)
  let L := fun i => LinearMap.range (S i)
  have swap := swap_sample T tangent
  have cmp : Compare K L e := by
    intro N i U B hu hb tie
    exact rigid U B fun j => carry_best K L N i U B hu hb tie (T j) _ (swap j)
  have total : mass L ⊤ + mass K ⊤ = Fintype.card (Option I) * finrank F V := by
    simp only [mass_top, ← Finset.sum_add_distrib, K, L,
      LinearMap.finrank_range_add_finrank_ker, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have z : L none = ⊥ := LinearMap.range_zero
  have images : mass L ⊤ = ∑ j, finrank F (LinearMap.range (T j)) := by
    rw [mass_top, Fintype.sum_option, z, finrank_bot, Nat.zero_add]
    rfl
  rw [← images, ← Fintype.card_option, Nat.mul_sub] at eq
  have le := Nat.mul_le_mul_left (Fintype.card (Option I)) pos.le
  have half : 2 * mass K ⊤ = Fintype.card (Option I) * finrank F V +
      Fintype.card (Option I) * e := by omega
  obtain ⟨full,empty,W,dim,sub⟩ := middle K L e cmp (by omega) half pos Fintype.card_pos
  have p := parity K e pos half full (by
    intro U hu i
    cases i with
    | none =>
      rw [show K none = ⊤ from LinearMap.ker_zero, inf_top_eq]
      exact hu
    | some j => exact intersect_best K L _ U hu empty (T j) _ (swap j)) W dim sub
  rw [Fintype.card_option] at p
  obtain ⟨n,hn⟩ := p
  exact ⟨n-1,by omega⟩

#check odd_samples
#print axioms odd_samples
end SliceCore.Block.JointKernel.EvenGap
