module

public import Orbit
public import Mathlib.Data.Fintype.Sum

@[expose] public section

namespace GeodesicConsensus
open Finset
open scoped Classical
noncomputable section

abbrev Slot (b s : ℕ) := (Fin b × Bool) ⊕ Fin s

variable {b s : ℕ}

def slotOwner : Slot b s → Option (Fin b)
  | .inl p => some p.1
  | .inr _ => none

def slotRead (surplus : Bool) (x : Word (Fin b)) : Slot b s → Bool
  | .inl (i,side) => if side then !x i else x i
  | .inr _ => surplus

variable {J : Type} [Fintype J] [DecidableEq J] {f : Word J → Bool} {K T w : ℕ} {c : ℝ}

omit [DecidableEq J] in
lemma paired_chart (e : J ≃ Slot b s) (z : Bool) :
    Chart (slotOwner ∘ e) univ (fun x => slotRead z x ∘ e) := by
  constructor
  · intro i _ j hj x y
    cases h : e j with
    | inr _ => simp [h,slotOwner] at hj
    | inl p =>
      obtain ⟨k,side⟩ := p
      have kp : k = i := by simpa [h,slotOwner] using hj
      cases side <;> simp [h,slotRead,kp]
  · intro j hj x y
    cases h : e j with
    | inr _ => simp [h,slotRead]
    | inl p =>
      have own : (slotOwner ∘ e) j = some p.1 := by simp [h,slotOwner]
      exact False.elim (hj ((Slice.owned own _).mpr (mem_univ _)))

omit [DecidableEq J] in
lemma slot_weight (e : J ≃ Slot b s) (z : Bool) (x : Word (Fin b)) :
    ones (slotRead z x ∘ e) = b+s*z.toNat := by
  have pair (i : Fin b) : (∑ t : Bool, (slotRead (s := s) z x (.inl (i,t))).toNat) = 1 := by
    rw [Fintype.sum_bool]; cases h : x i <;> simp [slotRead,h]
  unfold ones
  rw [show (∑ j, ((slotRead z x ∘ e) j).toNat) = ∑ p : Slot b s, (slotRead z x p).toNat from
    Equiv.sum_comp e (fun p => (slotRead z x p).toNat),Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp_rw [pair]; simp [slotRead]

lemma paired_defeat (e : J ≃ Slot b s) (z d : Bool) (near : 2*s ≤ T)
    (P : Finset (Fin b)) (a : Word (Fin b)) (small : 4*P.card ≤ T) :
    dissent (fun j => if j ∈ bits (slotOwner ∘ e) Pᶜ then !d else (slotRead z a ∘ e) j) (!d) ≤ T := by
  let allowed : Finset (Slot b s) :=
    ((P ×ˢ (univ : Finset Bool)).image Sum.inl) ∪ (univ.image Sum.inr)
  have size : allowed.card ≤ P.card*2+s := by
    unfold allowed
    refine (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans ?_)
    simp
  unfold dissent
  rw [← card_image_of_injective _ e.injective]
  refine le_trans (card_le_card (t := allowed) ?_) (by omega)
  intro p hp
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
  cases h : e j with
  | inr i => exact mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
  | inl p =>
    have hi : p.1 ∈ P := by
      by_contra absent
      have own : (slotOwner ∘ e) j = some p.1 := by simp [h,slotOwner]
      have pin := (Slice.owned own Pᶜ).mpr (mem_compl.mpr absent)
      exact (mem_filter.mp hj).2 (ite_eq_left pin)
    exact mem_union_left _ (mem_image.mpr ⟨p,mem_product.mpr ⟨hi,mem_univ _⟩,rfl⟩)

lemma one_pairing (h : Consensus f T) (hc : c ∈ Set.Ioc (0:ℝ) 1)
    (small : bill K c ≤ (2:ℝ)^(-142:ℤ)*T) (e : J ≃ Slot b s) (z : Bool) (near : 2*s ≤ T) :
    density {x | W f (slotRead z x ∘ e) ≤ K} < c := by
  refine (paired_chart e z).low_tail (f := f) hc small ?_
  intro d
  refine ⟨fun _ => !d,?_⟩
  intro P a hp
  have result := h _ (!d) (paired_defeat e z d near P a hp)
  exact fun eq => Bool.not_ne_self d (result.symm.trans eq)

lemma paired_tail (h : Consensus f T) (hc : c ∈ Set.Ioc (0:ℝ) 1)
    (small : bill K c ≤ (2:ℝ)^(-142:ℤ)*T) (e : J ≃ Slot b s) (z : Bool) (near : 2*s ≤ T) :
    layerMean (b+s*z.toNat) (fun x => bit (W f x ≤ K)) < c := by
  refine layer_transfer (fun x => slotRead z x ∘ e) (slot_weight e z) _ ?_
  intro σ
  have eq (x : Word (Fin b)) : (slotRead z x ∘ e) ∘ σ = slotRead z x ∘ (σ.trans e) := rfl
  simp_rw [eq]
  exact one_pairing h hc small (σ.trans e) z near

/-- Uniform on the actual weight-w layer. The two natural-number differences
sum to |N-2w|; neither direction of the surplus is excluded. -/
theorem Consensus.layer_tail (h : Consensus f T) (hc : c ∈ Set.Ioc (0:ℝ) 1)
    (small : bill K c ≤ (2:ℝ)^(-142:ℤ)*T) (hw : w ≤ Fintype.card J)
    (near : 2*((Fintype.card J-2*w)+(2*w-Fintype.card J)) ≤ T) :
    layerMean w (fun x => bit (W f x ≤ K)) < c := by
  let N := Fintype.card J
  let b := min w (N-w)
  let s := (N-2*w)+(2*w-N)
  have split : Fintype.card J = Fintype.card (Slot b s) := by
    simp [Slot,b,s,N]; omega
  let e : J ≃ Slot b s := Fintype.equivOfCardEq split
  by_cases lo : 2*w ≤ N
  · have eq : b+s*Bool.toNat false = w := by simp [b]; omega
    rw [← eq]; exact paired_tail h hc small e false near
  · have eq : b+s*Bool.toNat true = w := by simp [b,s]; unfold N at *; omega
    rw [← eq]; exact paired_tail h hc small e true near

end
end GeodesicConsensus
