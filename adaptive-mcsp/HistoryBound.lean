module

public import Carrier
public import ComponentCount

@[expose] public section
namespace AdaptiveMCSP
open Finset Classical
noncomputable section

variable {A G I X : Type} {m q H : ℕ}

/-- Local tests for the root, occurrences and matching of each ordered hole.
The vertex numbers are in preorder. The tests can depend on the tree. -/
structure FragmentRules (A I : Type) (m : ℕ) where
  vertex : Tree m → Fin (m+1) → A × I → Prop
  edge : Tree m → Fin m → A × I → A × I → Prop

namespace FragmentRules
variable (R : FragmentRules A I m)

def Legal (T : Tree m) (s : Finset A) (w : Fin (m+1) → A × I) : Prop :=
  (∀ v, (w v).1 ∈ s ∧ R.vertex T v (w v)) ∧
  ∀ e, R.edge T e (w (T.parent e)) (w e.succ)

/-- Preorder exchanges need not be among the histories selected for counting. -/
theorem exchange {T : Tree m} {s : Finset A} {w z : Fin (m+1) → A × I}
    (hw : R.Legal T s w) (hz : R.Legal T s z) (C : Finset (Fin (m+1)))
    (bd : T.BoundaryEq C w z) : R.Legal T s (C.piecewise w z) := by
  constructor
  · intro v
    by_cases h : v ∈ C
    · rw [piecewise_eq_of_mem _ _ _ h]; exact hw.1 v
    · rw [piecewise_eq_of_notMem _ _ _ h]; exact hz.1 v
  · intro e
    by_cases hp : T.parent e ∈ C <;> by_cases hc : e.succ ∈ C
    · simp only [piecewise_eq_of_mem _ _ _ hp, piecewise_eq_of_mem _ _ _ hc]; exact hw.2 e
    · rw [piecewise_eq_of_mem _ _ _ hp, piecewise_eq_of_notMem _ _ _ hc, ← (bd e).2 hp hc]
      exact hw.2 e
    · rw [piecewise_eq_of_notMem _ _ _ hp, piecewise_eq_of_mem _ _ _ hc, ← (bd e).1 hc hp]
      exact hw.2 e
    · rw [piecewise_eq_of_notMem _ _ _ hp, piecewise_eq_of_notMem _ _ _ hc]; exact hz.2 e

private theorem parent_inj : Function.Injective (@Tree.parent m) := by
  rintro ⟨p,_⟩ ⟨r,_⟩ h
  change p = r at h
  subst r
  rfl

variable [Fintype I] [Fintype X] {f : A → X → Bool} {mask : I → A → Finset X}

/-- The coarse parent-vector charge costs at most `m log (m+1)` bits, already
absorbed by the occurrence budget. No prior common shape is assumed. -/
theorem history_bound [Fintype G] (D : Carrier A G) (s : Finset A)
    (allowed : Finset (X → Bool)) (l : ℕ) (hH : 1 ≤ H) (hc : Clean f mask q s)
    (valid : D.Valid s (m+1))
    (place : ∀ u, D.History s u → ∃ T w, R.Legal T s w ∧ List.ofFn (Prod.fst ∘ w) = u)
    (fill : ∀ T w, R.Legal T s w → ∃ h ∈ allowed,
      Assembly f mask s q H (Prod.fst ∘ w) (Prod.snd ∘ w) h) :
    (s.card - Fintype.card G * l) * l^m ≤ (m+1)^m *
      (allowed.card * (s.card * Fintype.card I)^((m+1)/H) * (H * Fintype.card I)^(m+1)) := by
  obtain ⟨t,sub,loss,words,num,legal⟩ := Carrier.prune_count valid l
  have lift {gs u} (e : D.Expansion t gs u) : D.Expansion s gs u := by
    induction e with
    | nil => exact .nil
    | step ha hg _ ih => exact .step (sub ha) hg ih
  let _ : Fintype (Tree m) := Fintype.ofInjective Tree.parent parent_inj
  have trees : Fintype.card (Tree m) ≤ (m+1)^m := by
    simpa only [Fintype.card_fun, Fintype.card_fin] using
      Fintype.card_le_of_injective (@Tree.parent m) parent_inj
  let runs (T : Tree m) := (Fintype.piFinset (fun _ : Fin (m+1) => s ×ˢ (univ : Finset I))).filter
    (R.Legal T s)
  let out (T : Tree m) := (runs T).image (fun w => List.ofFn (Prod.fst ∘ w))
  have cover : words ⊆ univ.biUnion out := by
    intro u hu
    have h : D.History s u := by
      cases (legal u hu).2 with
      | root ha e => exact .root (sub ha) (lift e)
    obtain ⟨T,w,hw,rfl⟩ := place u h
    refine mem_biUnion.mpr ⟨T,mem_univ _,mem_image.mpr ⟨w,mem_filter.mpr ⟨?_,hw⟩,rfl⟩⟩
    exact Fintype.mem_piFinset.mpr fun v => mem_product.mpr ⟨(hw.1 v).1,mem_univ _⟩
  have bound (T : Tree m) (_ : T ∈ univ) : (out T).card ≤
      allowed.card * (s.card * Fintype.card I)^((m+1)/H) * (H * Fintype.card I)^(m+1) := by
    have ok (w) (hw : w ∈ runs T) := (mem_filter.mp hw).2
    apply card_image_le.trans
    apply component_count T s (runs T) allowed hH hc (fun w hw => fill T w (ok w hw))
    intro w hw z hz C bd
    obtain ⟨h,_,mix⟩ := fill T _ (R.exchange (ok w hw) (ok z hz) C bd)
    exact ⟨h,mix⟩
  have retained : s.card - Fintype.card G * l ≤ t.card := by omega
  rw [Nat.add_sub_cancel] at num
  apply (Nat.mul_le_mul_right _ retained).trans
  apply num.trans
  apply (card_le_card cover).trans
  apply card_biUnion_le.trans
  apply (sum_le_sum bound).trans
  rw [sum_const, card_univ, nsmul_eq_mul]
  exact Nat.mul_le_mul_right _ trees

#check exchange
#check history_bound
#print axioms exchange
#print axioms history_bound
end FragmentRules
end
end AdaptiveMCSP
