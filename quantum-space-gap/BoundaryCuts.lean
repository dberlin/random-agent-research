module
public import CutBound

/-! A cut separates two linear systems, each with private variables and a
shared boundary. A successful cut rules out private kernel vectors, so the
boundary alone detects success when halves of successful cuts are spliced. -/

@[expose] public section
namespace QuantumSpaceGap
open Module
noncomputable section

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]

private def projected {n m : ℕ} (A : ((Fin n → K) × E) →ₗ[K] (Fin m → K)) :
    Submodule K E :=
  ((LinearMap.snd K (Fin n → K) E).domRestrict A.ker).range

private theorem mem_projected {n m : ℕ} (A : ((Fin n → K) × E) →ₗ[K] (Fin m → K)) (e : E) :
    e ∈ projected A ↔ ∃ a, A (a, e) = 0 := by
  constructor
  · rintro ⟨⟨⟨a, b⟩, h⟩, rfl⟩
    exact ⟨a, h⟩
  · rintro ⟨a, h⟩
    exact ⟨⟨(a, e), h⟩, rfl⟩

private theorem projected_bound [FiniteDimensional K E] {n m : ℕ}
    (A : ((Fin n → K) × E) →ₗ[K] (Fin m → K))
    (visible : ∀ a, A (a, 0) = 0 → a = 0) :
    n + finrank K E ≤ m + finrank K (projected A) := by
  have inj : Function.Injective ((LinearMap.snd K (Fin n → K) E).domRestrict A.ker) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨⟨a, e⟩, h⟩ he
    change e = 0 at he
    subst e
    exact Subtype.ext (Prod.ext (visible a h) rfl)
  rw [projected, LinearMap.finrank_range_of_inj inj]
  have eq := A.finrank_range_add_finrank_ker
  have le := A.range.finrank_le
  rw [finrank_prod, finrank_pi, Fintype.card_fin] at eq
  rw [finrank_pi, Fintype.card_fin] at le
  exact eq.symm.le.trans (Nat.add_le_add_right le _)

variable {α : Type*} {D : ℕ}
  (L : (x : List α) → ((Fin (x.length * D) → K) × E) →ₗ[K] (Fin (x.length * D + D + 1) → K))
  (R : (y : List α) → ((Fin (y.length * D) → K) × E) →ₗ[K] (Fin (y.length * D + D) → K))

/-- The two systems have no nonzero joint solution with matching boundary data. -/
def good (x y : List α) : Prop :=
  ∀ l r e, L x (l, e) = 0 → R y (r, e) = 0 → l = 0 ∧ r = 0 ∧ e = 0

private theorem good_iff (x y : List α) : good L R x y ↔
    (∀ l, L x (l, 0) = 0 → l = 0) ∧ (∀ r, R y (r, 0) = 0 → r = 0) ∧
      Disjoint (projected (L x)) (projected (R y)) := by
  constructor
  · intro h
    refine ⟨fun l hl => (h l 0 0 hl (map_zero _)).1,
      fun r hr => (h 0 r 0 (map_zero _) hr).2.1, Submodule.disjoint_def.mpr ?_⟩
    intro e he he'
    obtain ⟨l, hl⟩ := (mem_projected _ _).mp he
    obtain ⟨r, hr⟩ := (mem_projected _ _).mp he'
    exact (h l r e hl hr).2.2
  · rintro ⟨left, right, disj⟩ l r e hl hr
    have he := Submodule.disjoint_def.mp disj e ((mem_projected _ _).mpr ⟨l, hl⟩)
      ((mem_projected _ _).mpr ⟨r, hr⟩)
    subst e
    exact ⟨left l hl, right r hr, rfl⟩

/-- If every split detects the language by joint injectivity, then after any
fixed prefix admitting success, fewer than `choose (2*D+1) D` more letters suffice. -/
theorem boundary_continuation (dim : finrank K E = 2 * D + 1) (P : List α → Prop)
    (detect : ∀ x y, P (x ++ y) ↔ good L R x y) (z : List α)
    (success : ∃ w, P (z ++ w)) :
    ∃ w, P (z ++ w) ∧ w.length < (2 * D + 1).choose D := by
  classical
  let _ : FiniteDimensional K E := finite_of_finrank_pos (by omega)
  have lengths : ∃ n, ∃ w, P (z ++ w) ∧ w.length = n := by
    obtain ⟨w, hw⟩ := success
    exact ⟨_, w, hw, rfl⟩
  obtain ⟨w, hw, hwlen⟩ := Nat.find_spec lengths
  have cut (x y : List α) (h : x ++ y = w) :=
    (good_iff L R (z ++ x) y).mp ((detect _ _).mp (by rw [List.append_assoc, h]; exact hw))
  refine ⟨w, hw, ?_⟩
  rw [← dim]
  apply shortest_cut_bound w (fun x => projected (L (z ++ x))) (fun y => projected (R y))
  · intro x y h
    obtain ⟨left, right, disj⟩ := cut x y h
    refine ⟨?_, disj⟩
    have hl := projected_bound _ left
    have hr := projected_bound _ right
    have sum := Submodule.finrank_sup_add_finrank_inf_eq (projected (L (z ++ x))) (projected (R y))
    rw [disj.eq_bot, finrank_bot] at sum
    have upper := (projected (L (z ++ x)) ⊔ projected (R y)).finrank_le
    omega
  · rintro x y ⟨s, hs⟩ ⟨t, ht⟩ lt disj
    have joint := (good_iff L R (z ++ x) y).mpr ⟨(cut x s hs).1, (cut t y ht).2.1, disj⟩
    have shorter := (detect _ _).mpr joint
    rw [List.append_assoc] at shorter
    apply Nat.find_min lengths (m := (x ++ y).length) _ ⟨x ++ y, shorter, rfl⟩
    rwa [List.length_append, ← hwlen]

end
end QuantumSpaceGap
