module
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! A skew subspace bound and its application to the cuts of a shortest word.
The two sides need not have transition matrices of the same size. Only their
common boundary space has fixed dimension. -/

@[expose] public section
namespace QuantumSpaceGap
open Module Finset
noncomputable section

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]

private theorem quotient_injective (U V : Submodule K E) :
    Function.Injective (V.mkQ ∘ₗ U.subtype) ↔ Disjoint U V := by
  rw [← LinearMap.ker_eq_bot, Submodule.disjoint_def]
  constructor
  · intro h x hx hy
    have mem : (⟨x,hx⟩ : U) ∈ LinearMap.ker (V.mkQ ∘ₗ U.subtype) := by
      simpa [LinearMap.mem_ker, Submodule.mkQ_apply] using hy
    rw [h, Submodule.mem_bot] at mem
    exact congrArg Subtype.val mem
  · intro h
    apply eq_bot_iff.mpr
    intro x hx
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at hx
    rw [Submodule.mem_bot]
    exact Subtype.ext (h x x.property hx)

private theorem exterior_zero {F : Type*} [AddCommGroup F] [Module K F]
    [FiniteDimensional K E] (f : E →ₗ[K] F) (bad : ¬ Function.Injective f)
    {r : ℕ} (dim : finrank K E = r) (x : ⋀[K]^r E) : exteriorPower.map r f x = 0 := by
  have hker : f.ker ≠ ⊥ := fun h => bad (LinearMap.ker_eq_bot.mp h)
  have hk : 0 < finrank K f.ker := finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hker)
  have small : finrank K f.range < r := by
    have := f.finrank_range_add_finrank_ker
    omega
  have hzero : Subsingleton (⋀[K]^r f.range) := (finrank_zero_iff (R := K)).mp (by
    rw [exteriorPower.finrank_eq, Nat.choose_eq_zero_of_lt small])
  have van : exteriorPower.map r f.rangeRestrict x = 0 := Subsingleton.elim ..
  have eq := exteriorPower.map_comp (n := r) f.rangeRestrict f.range.subtype
  rw [LinearMap.subtype_comp_rangeRestrict] at eq
  rw [eq, LinearMap.comp_apply, van, map_zero]

variable [FiniteDimensional K E]

/-- Ordered pairs of subspaces, disjoint on the diagonal but meeting for every
strictly earlier left side. No conditions on pairs in the reverse order. -/
theorem skew_bound {m r : ℕ} (U V : Fin m → Submodule K E)
    (dim : ∀ i, finrank K (U i) = r) (diag : ∀ i, Disjoint (U i) (V i))
    (earlier : ∀ i j, i < j → ¬ Disjoint (U i) (V j)) :
    m ≤ (finrank K E).choose r := by
  classical
  have exists_top (i : Fin m) : ∃ x : ⋀[K]^r (U i), x ≠ 0 := by
    have : Nontrivial (⋀[K]^r (U i)) := (finrank_pos_iff (R := K)).mp (by
      rw [exteriorPower.finrank_eq, dim, Nat.choose_self]; exact Nat.zero_lt_one)
    exact exists_ne 0
  choose x hx using exists_top
  let v := fun i => exteriorPower.map r (U i).subtype (x i)
  have indep : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro c eq i
    by_contra hi
    let s := univ.filter fun j => c j ≠ 0
    have hs : s.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    let j := s.max' hs
    have cj : c j ≠ 0 := (mem_filter.mp (s.max'_mem hs)).2
    let π := exteriorPower.map r (V j).mkQ
    have act (k) : π (v k) = exteriorPower.map r ((V j).mkQ ∘ₗ (U k).subtype) (x k) := by
      rw [exteriorPower.map_comp]; rfl
    have h := congrArg π eq
    rw [map_sum, map_zero, sum_eq_single_of_mem j (mem_univ j), map_smul, act] at h
    · have inj := exteriorPower.map_injective_field (n := r)
        ((quotient_injective _ _).mpr (diag j))
      exact hx j (inj ((smul_eq_zero.mp h).resolve_left cj |>.trans (map_zero _).symm))
    · intro k _ ne
      by_cases ck : c k = 0
      · simp [ck]
      have lt : k < j := lt_of_le_of_ne (s.le_max' k (mem_filter.mpr ⟨mem_univ _,ck⟩)) ne
      rw [map_smul, act, exterior_zero _ (mt (quotient_injective _ _).mp (earlier k j lt))
        (dim k), smul_zero]
  simpa only [Fintype.card_fin, exteriorPower.finrank_eq] using indep.fintype_card_le_finrank

/-- A word is detected precisely when the two boundary solution spaces meet
only at zero, provided the halves come from successful cuts. On shorter
splices it suffices to prove the opposite implication. -/
theorem shortest_cut_bound {α : Type*} (w : List α) {r : ℕ}
    (U V : List α → Submodule K E)
    (diag : ∀ x y, x ++ y = w → finrank K (U x) = r ∧ Disjoint (U x) (V y))
    (short : ∀ x y, x <+: w → y <:+ w → x.length + y.length < w.length →
      ¬ Disjoint (U x) (V y)) :
    w.length < (finrank K E).choose r := by
  let x := fun i : Fin (w.length + 1) => w.take i.val
  let y := fun i : Fin (w.length + 1) => w.drop i.val
  have good (i) := diag (x i) (y i) (List.take_append_drop ..)
  apply skew_bound (U ∘ x) (V ∘ y) (fun i => (good i).1) (fun i => (good i).2)
  intro i j lt
  apply short (x i) (y j) (List.take_prefix ..) (List.drop_suffix ..)
  simp only [x, y, List.length_take, List.length_drop]
  omega

end
end QuantumSpaceGap
