import Mathlib
import Groups

/-!
# The wire bound for symmetric and alternating groups

For a finite type `α` with at least five elements, `Hard m d (alternatingGroup α)` and
`Hard m d (Equiv.Perm α)` (`hard_alternating`, `hard_perm`), obtained from `hard_A5` and
`Hard.of_normalClosure`.  `headline_alternating` and `headline_perm` restate them without
`Sees` and `Hard`.
-/

namespace DepthThree

open Equiv Equiv.Perm

/-- `A₅` is perfect. -/
theorem perfect_A5 :
    ⁅(⊤ : Subgroup (alternatingGroup (Fin 5))), (⊤ : Subgroup (alternatingGroup (Fin 5)))⁆ = ⊤ :=
  commutator_alternatingGroup_eq_top (by simp)

section

variable {α : Type} [Fintype α] [DecidableEq α]

/-- A perfect subgroup of `Perm α` lies in the alternating group. -/
theorem le_alternatingGroup_of_perfect (R : Subgroup (Perm α)) (hR : ⁅R, R⁆ = R) :
    R ≤ alternatingGroup α :=
  hR.ge.trans ((Subgroup.commutator_mono le_top le_top).trans
    alternatingGroup.commutator_perm_le)

/-- `A₅` inside `Perm α`, from an embedding of `Fin 5` into `α`. -/
noncomputable def permEmb (ι : Fin 5 ↪ α) : alternatingGroup (Fin 5) →* Perm α :=
  (viaEmbeddingHom ι).comp (alternatingGroup (Fin 5)).subtype

omit [Fintype α] [DecidableEq α] in
theorem permEmb_injective (ι : Fin 5 ↪ α) : Function.Injective (permEmb ι) :=
  (viaEmbeddingHom_injective ι).comp (alternatingGroup (Fin 5)).subtype_injective

theorem permEmb_mem (ι : Fin 5 ↪ α) (g : alternatingGroup (Fin 5)) :
    permEmb ι g ∈ alternatingGroup α := by
  have h : ⁅(permEmb ι).range, (permEmb ι).range⁆ = (permEmb ι).range := by
    rw [MonoidHom.range_eq_map, ← Subgroup.map_commutator, perfect_A5]
  exact le_alternatingGroup_of_perfect _ h ⟨g, rfl⟩

/-- `A₅` inside `alternatingGroup α`. -/
noncomputable def altEmb (ι : Fin 5 ↪ α) : alternatingGroup (Fin 5) →* alternatingGroup α :=
  (permEmb ι).codRestrict (alternatingGroup α) (permEmb_mem ι)

theorem altEmb_injective (ι : Fin 5 ↪ α) : Function.Injective (altEmb ι) := fun _ _ h =>
  permEmb_injective ι (congrArg Subtype.val h)

/-- The normal closure of the copy of `A₅` in `alternatingGroup α` is everything. -/
theorem normalClosure_altEmb (hα : 5 ≤ Fintype.card α) (ι : Fin 5 ↪ α) :
    Subgroup.normalClosure ((altEmb ι).range : Set (alternatingGroup α)) = ⊤ := by
  have hα' : 5 ≤ Nat.card α := by rwa [Nat.card_eq_fintype_card]
  rcases alternatingGroup.normal_subgroup_eq_bot_or_eq_top hα'
    (N := Subgroup.normalClosure ((altEmb ι).range : Set (alternatingGroup α))) with h | h
  · exfalso
    obtain ⟨a, ha⟩ := exists_ne (1 : alternatingGroup (Fin 5))
    have h1 : altEmb ι a ∈ Subgroup.normalClosure ((altEmb ι).range : Set (alternatingGroup α)) :=
      Subgroup.subset_normalClosure ⟨a, rfl⟩
    rw [h, Subgroup.mem_bot] at h1
    exact ha (altEmb_injective ι (h1.trans (map_one _).symm))
  · exact h

/-- **`Hard` for the alternating group on at least five points.** -/
theorem hard_alternating {m d : ℕ} (hm : 2 ≤ m) (hd : 1 ≤ d) (hα : 5 ≤ Fintype.card α) :
    Hard m d (alternatingGroup α) := by
  obtain ⟨ι⟩ : Nonempty (Fin 5 ↪ α) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hα)
  refine (hard_A5 hm hd).of_normalClosure perfect_A5 (altEmb ι) (fun R _ _ => ?_)
  rw [normalClosure_altEmb hα ι]
  exact le_top

/-- **`Hard` for the symmetric group on at least five points.** -/
theorem hard_perm {m d : ℕ} (hm : 2 ≤ m) (hd : 1 ≤ d) (hα : 5 ≤ Fintype.card α) :
    Hard m d (Perm α) := by
  obtain ⟨ι⟩ : Nonempty (Fin 5 ↪ α) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hα)
  refine (hard_A5 hm hd).of_normalClosure perfect_A5 (permEmb ι) (fun R _ hR r hr => ?_)
  have h1 : Subgroup.normalClosure ((altEmb ι).range : Set (alternatingGroup α)) ≤
      (Subgroup.normalClosure ((permEmb ι).range : Set (Perm α))).comap
        (alternatingGroup α).subtype :=
    Subgroup.normalClosure_le_normal (fun x hx => by
      obtain ⟨a, rfl⟩ := hx
      exact Subgroup.subset_normalClosure ⟨a, rfl⟩)
  rw [normalClosure_altEmb hα ι] at h1
  exact h1 (Subgroup.mem_top ⟨r, le_alternatingGroup_of_perfect R hR hr⟩)

/-- For at least five points, a predicate of `Perm α` is seen exactly when it is not constant
on some coset of the alternating group. -/
theorem sees_perm_iff (hα : 5 ≤ Fintype.card α) (f : Perm α → Bool) :
    Sees f ↔ ∃ σ τ : Perm α, Equiv.Perm.sign τ = 1 ∧ f σ ≠ f (σ * τ) := by
  constructor
  · rintro ⟨R, -, hR, t, r, hr, r', hr', hne⟩
    have h1 := mem_alternatingGroup.1 (le_alternatingGroup_of_perfect R hR hr)
    have h2 := mem_alternatingGroup.1 (le_alternatingGroup_of_perfect R hR hr')
    refine ⟨t * r, r⁻¹ * r', by rw [map_mul, map_inv, h1, h2]; rfl, ?_⟩
    rw [mul_assoc, mul_inv_cancel_left]
    exact hne
  · rintro ⟨σ, τ, hτ, hne⟩
    have hα' : 5 ≤ Nat.card α := by rwa [Nat.card_eq_fintype_card]
    refine ⟨alternatingGroup α, inferInstance, commutator_alternatingGroup_eq_self hα', σ, 1,
      one_mem _, τ, mem_alternatingGroup.2 hτ, ?_⟩
    rw [mul_one]
    exact hne

/-- For at least five points, a predicate of `alternatingGroup α` is seen exactly when it is
not constant. -/
theorem sees_alternating_iff (hα : 5 ≤ Fintype.card α) (f : alternatingGroup α → Bool) :
    Sees f ↔ ∃ g g', f g ≠ f g' := by
  refine ⟨Sees.nonconstant, ?_⟩
  rintro ⟨g, g', hne⟩
  have hα' : 5 ≤ Nat.card α := by rwa [Nat.card_eq_fintype_card]
  refine ⟨⊤, inferInstance, commutator_alternatingGroup_eq_top hα', g, 1, Subgroup.mem_top _,
    g⁻¹ * g', Subgroup.mem_top _, ?_⟩
  rw [mul_one, mul_inv_cancel_left]
  exact hne

end

/-- **The nearly quadratic wire bound for the word problem of the symmetric group on at least
five points**: every predicate that is not constant on some coset of the alternating group. -/
theorem headline_perm (m : ℕ) (hm : 2 ≤ m) (d : ℕ) (hd : 1 ≤ d) (α : Type) [Fintype α]
    [DecidableEq α] (hα : 5 ≤ Fintype.card α) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ f : Perm α → Bool,
      (∃ σ τ : Perm α, Equiv.Perm.sign τ = 1 ∧ f σ ≠ f (σ * τ)) →
      ∀ Γ : GCircuit m (Fin n → Perm α), Γ.Local d →
        (∀ w, Γ.out w = f (List.ofFn w).prod) →
        c * (n : ℝ) ^ 2 / (Real.logb 2 n) ^ alpha ≤ (Γ.wires : ℝ) := by
  obtain ⟨c, hc, n₀, h⟩ := hard_perm (α := α) (m := m) (d := d) hm hd hα
  exact ⟨c, hc, n₀, fun n hn f hf Γ hloc hΓ =>
    h n hn f ((sees_perm_iff hα f).2 hf) Γ hloc hΓ⟩

/-- **The nearly quadratic wire bound for the word problem of the alternating group on at least
five points**: every nonconstant predicate. -/
theorem headline_alternating (m : ℕ) (hm : 2 ≤ m) (d : ℕ) (hd : 1 ≤ d) (α : Type) [Fintype α]
    [DecidableEq α] (hα : 5 ≤ Fintype.card α) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ f : alternatingGroup α → Bool,
      (∃ g g', f g ≠ f g') →
      ∀ Γ : GCircuit m (Fin n → alternatingGroup α), Γ.Local d →
        (∀ w, Γ.out w = f (List.ofFn w).prod) →
        c * (n : ℝ) ^ 2 / (Real.logb 2 n) ^ alpha ≤ (Γ.wires : ℝ) := by
  obtain ⟨c, hc, n₀, h⟩ := hard_alternating (α := α) (m := m) (d := d) hm hd hα
  exact ⟨c, hc, n₀, fun n hn f hf Γ hloc hΓ =>
    h n hn f ((sees_alternating_iff hα f).2 hf) Γ hloc hΓ⟩

end DepthThree

#print axioms DepthThree.hard_alternating
#print axioms DepthThree.hard_perm
#print axioms DepthThree.headline_perm
#print axioms DepthThree.headline_alternating
