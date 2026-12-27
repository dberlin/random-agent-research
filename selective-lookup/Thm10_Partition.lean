module

public import Thm10_Obstruction

/-! Two explicit covers of the parity ball. The same direction-space
calculation works for every block and every prescribed pattern. -/

@[expose] public section
namespace SelectiveLookup.Feedback
open Finset Module
noncomputable section

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Fintype I]

def direction (U : Finset ι) : Submodule (ZMod 2) (Vec ι) where
  carrier := {x | (∀ j ∈ U, x j = 0) ∧ ∑ j, x j = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    exact ⟨fun j hj => by simp [hx j hj, hy j hj], by simp [sum_add_distrib, hx', hy']⟩
  smul_mem' := by
    rintro c x ⟨hx,hx'⟩
    exact ⟨fun j hj => by simp [hx j hj], by simp [← Finset.mul_sum, hx']⟩

theorem direction_dimension (U : Finset ι) (h : U.card < Fintype.card ι) :
    finrank (ZMod 2) (direction U) ≤ Fintype.card ι - 1 - U.card := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < Uᶜ.card by rw [card_compl]; omega)
  let T := Uᶜ.erase a
  let π : direction U →ₗ[ZMod 2] Vec T :=
    { toFun := fun x j => x.1 j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective π := by
    intro x y he
    have ho (j : ι) (hj : j ≠ a) : x.1 j = y.1 j := by
      by_cases hu : j ∈ U
      · exact (x.2.1 j hu).trans (y.2.1 j hu).symm
      · exact congrFun he ⟨j, mem_erase.mpr ⟨hj, mem_compl.mpr hu⟩⟩
    apply Subtype.ext
    funext j
    by_cases hj : j = a
    · subst j
      have heq : ∑ i ∈ univ.erase a, x.1 i = ∑ i ∈ univ.erase a, y.1 i :=
        sum_congr rfl fun i hi => ho i (mem_erase.mp hi).1
      have hs := x.2.2.trans y.2.2.symm
      rw [← add_sum_erase _ _ (mem_univ a), ← add_sum_erase _ y.1 (mem_univ a), heq] at hs
      exact add_right_cancel hs
    · exact ho j hj
  have hπ := LinearMap.finrank_le_finrank_of_injective (f := π) hi
  rw [show finrank (ZMod 2) (Vec T) = T.card by simp [Vec]] at hπ
  unfold T at hπ
  rw [card_erase_of_mem ha, card_compl] at hπ
  omega

private theorem cover_by_patterns {h : ℕ} (hh : h < Fintype.card ι)
    {J : Type} [Fintype J] (block : J → Fin h ↪ ι) (pat : J → Vec (Fin h))
    (hpat : ∀ x : I → ι, ∃ j, ∀ k, oddVec x (block j k) = pat j k) :
    affineCover (Set.range (oddVec : (I → ι) → Vec ι)) (Fintype.card ι - 1 - h) ≤
      Fintype.card J := by
  classical
  let U (j : J) := univ.image (block j)
  have hcard (j : J) : (U j).card = h := by
    unfold U
    rw [card_image_of_injective _ (block j).injective, card_univ, Fintype.card_fin]
  let good (j : J) (x : I → ι) := ∀ k, oddVec x (block j k) = pat j k
  let b (j : J) := if e : ∃ x, good j x then oddVec e.choose else 0
  let e := Fintype.equivFin J
  apply Nat.sInf_le
  change Covered _ _ _
  refine ⟨fun i => (b (e.symm i), direction (U (e.symm i))), ?_, ?_⟩
  · intro i
    simpa only [hcard] using direction_dimension (U (e.symm i)) (by rw [hcard]; exact hh)
  · rintro _ ⟨x,rfl⟩
    obtain ⟨j,hj⟩ := hpat x
    have hg : ∃ y, good j y := ⟨x,hj⟩
    refine ⟨e j, ?_⟩
    simp only [Equiv.symm_apply_apply, b, hg, ↓reduceDIte]
    constructor
    · intro i hi
      obtain ⟨k,_,rfl⟩ := mem_image.mp hi
      rw [Pi.sub_apply, hj k, hg.choose_spec k, sub_self]
    · have hs (y : I → ι) : ∑ i, oddVec y i = ∑ _ : I, (1 : ZMod 2) := by
        simpa [dotProduct] using (sum_lookup_eq y (1 : Vec ι)).symm
      simp only [Pi.sub_apply, sum_sub_distrib, hs, sub_self]

/-- Partition the parity layer by any h coordinates. -/
theorem partition (I : Type) [Fintype I] {h : ℕ} (hh : h < Fintype.card ι) :
    affineCover (Set.range (oddVec : (I → ι) → Vec ι)) (Fintype.card ι - 1 - h) ≤ 2 ^ h := by
  obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le (α := Fin h) (β := ι)
    (by rw [Fintype.card_fin]; exact hh.le)
  have hc := cover_by_patterns (I := I) hh (fun _ : Vec (Fin h) => b) id
    (fun x => ⟨oddVec x ∘ b, fun _ => rfl⟩)
  simpa [Vec, Fintype.card_fun, ZMod.card] using hc

/-- Some block among B+1 disjoint blocks contains no address at all. -/
theorem disjoint_blocks [Nonempty ι] {h : ℕ}
    (hh : (Fintype.card I + 1) * h ≤ Fintype.card ι - 1) :
    affineCover (Set.range (oddVec : (I → ι) → Vec ι)) (Fintype.card ι - 1 - h) ≤
      Fintype.card I + 1 := by
  let J := Fin (Fintype.card I + 1)
  have hJ : Fintype.card J = Fintype.card I + 1 := Fintype.card_fin _
  have h0 := Fintype.card_pos (α := ι)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := J × Fin h) (β := ι)
    (by rw [Fintype.card_prod, hJ, Fintype.card_fin]; omega)
  let block (j : J) : Fin h ↪ ι := ⟨fun k => e (j,k), fun _ _ hk => congrArg Prod.snd (e.injective hk)⟩
  have hlt : h < Fintype.card ι := by rw [add_mul, one_mul] at hh; omega
  refine (cover_by_patterns hlt block (fun _ => 0) ?_).trans hJ.le
  intro x
  have hmiss : ∃ j : J, ∀ i k, x i ≠ e (j,k) := by
    by_contra! hall
    choose i k hk using hall
    have hi : Function.Injective i := by
      intro j l h
      exact congrArg Prod.fst (e.injective ((hk j).symm.trans ((congrArg x h).trans (hk l))))
    have := Fintype.card_le_of_injective i hi
    omega
  obtain ⟨j,hj⟩ := hmiss
  refine ⟨j, fun k => ?_⟩
  have hempty : (univ.filter fun i => x i = e (j,k)) = ∅ := by
    ext i
    simp [hj i k]
  change oddVec x (e (j,k)) = 0
  simp [oddVec, hempty]

/-- Exact count when either matching cover attains the lower obstruction. -/
theorem sharp_count [Nonempty ι] {h : ℕ} (hh : h < Fintype.card ι)
    (hr : 2 ^ h ≤ Fintype.card I + 1 ∨ (Fintype.card I + 1) * h ≤ Fintype.card ι - 1) :
    affineCover (Set.range (oddVec : (I → ι) → Vec ι)) (Fintype.card ι - 1 - h) =
      min (Fintype.card I + 1) (2 ^ h) := by
  have hl := affineCover_lower (ι := ι) I (Fintype.card ι - 1 - h)
  rw [show Fintype.card ι - 1 - (Fintype.card ι - 1 - h) = h by omega] at hl
  refine le_antisymm (le_min ?_ (partition I hh)) hl
  rcases hr with hr | hr
  · exact (partition I hh).trans hr
  · exact disjoint_blocks hr

/-- In particular `h = ⌊log₂ B⌋` attains the partition price. The only
extra condition here is that the feedback budget is positive. -/
theorem exactForward_log_gap (ι I : Type) [Fintype ι] [DecidableEq ι] [Fintype I]
    [Nonempty I] (hM : Nat.log 2 (Fintype.card I) + 2 ≤ Fintype.card ι) :
    exactForward (oddVec : (I → ι) → Vec ι)
        (Fintype.card ι - 1 - Nat.log 2 (Fintype.card I)) =
      1 + Nat.log 2 (Fintype.card I) := by
  let _ : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a,b,hab⟩ := exists_pair_ne ι
  obtain ⟨x,y,hxy⟩ := oddVec_ne (I := I) hab
  have hp : 2 ^ Nat.log 2 (Fintype.card I) ≤ Fintype.card I + 1 :=
    (Nat.pow_log_le_self 2 Fintype.card_pos.ne').trans (Nat.le_succ _)
  rw [exactForward_eq _ hxy (by omega),
    sharp_count (ι := ι) (I := I) (by omega) (Or.inl hp), min_eq_right hp,
    Nat.clog_pow _ _ (by decide)]

end
end SelectiveLookup.Feedback
