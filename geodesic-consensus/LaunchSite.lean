module

public import LayoutMean
public import BufferLaunch

@[expose] public section
namespace GeodesicConsensus.Reference.LaunchSite
open Finset Equiv Settings Buffer Switch
open scoped Classical
noncomputable section

variable {I B E K : Type} [DecidableEq I] (w : (I ⊕ B) ⊕ E ≃ K) (q : I)

abbrev Rest (q : I) (E : Type) := {i : I // i ≠ q} ⊕ E

/-- Expose the marked active coordinate as `none` next to the buffer. -/
def union : Option B ⊕ Rest q E ≃ K :=
  Equiv.trans {
    toFun := fun z => match z with
      | .inl none => .inl (.inl q)
      | .inl (some b) => .inl (.inr b)
      | .inr (.inl i) => .inl (.inl i.val)
      | .inr (.inr e) => .inr e
    invFun := fun z => match z with
      | .inl (.inl i) => if h : i = q then .inl none else .inr (.inl ⟨i,h⟩)
      | .inl (.inr b) => .inl (some b)
      | .inr e => .inr (.inr e)
    left_inv := by
      rintro ((_ | b) | (i | e))
      · simp
      · rfl
      · simp [i.property]
      · rfl
    right_inv := by
      rintro ((i|b)|e)
      · by_cases h : i = q <;> simp [h]
      · rfl
      · rfl
  } w

def outside (x : Word I) (v : Word E) : Word (Rest q E) := Sum.elim (fun i => x i.val) v

private lemma install (x : Word I) (v : Word E) (z : Word (Option B)) (b : Word B)
    (bit : z none = x q) (bits : ∀ j, z (some j) = b j) :
    Sum.elim z (outside q x v) ∘ (union w q).symm = Packet.assemble w v b x := by
  funext y
  obtain ⟨y,rfl⟩ := (union w q).surjective y
  rw [Function.comp_apply,Equiv.symm_apply_apply,Packet.assemble,Function.comp_apply,
    union,Equiv.trans_apply,Equiv.symm_apply_apply]
  rcases y with ((_ | j) | (i | e))
  · exact bit
  · exact bits j
  · rfl
  · rfl

variable [Fintype I] [Fintype B] [DecidableEq B] [Fintype E] [Fintype K] [DecidableEq K]
  (F : Word K → Bool) {a H j r s : ℕ}

omit [Fintype I] [Fintype B] [DecidableEq B] [Fintype E] [Fintype K] [DecidableEq K] in
lemma lower_word (x : Word I) (v : Word E) (b : Word B) (zero : x q = false) :
    Sum.elim (lower (Equiv.refl (Option B)) b) (outside q x v) ∘ (union w q).symm =
      Packet.assemble w v b x := install w q x v _ b zero.symm (fun _ => rfl)

omit [Fintype I] [Fintype B] [Fintype E] [Fintype K] [DecidableEq K] in
lemma upper_word (x : Word I) (v : Word E) (b : Word B) (zero : x q = false) :
    Sum.elim (flip (lower (Equiv.refl (Option B)) b) none) (outside q x v) ∘ (union w q).symm =
      Packet.assemble w v b (flip x q) := by
  have eq : outside q x v = outside q (flip x q) v := by
    funext i; cases i with
    | inl i => simp [outside,flip,i.property]
    | inr e => rfl
  rw [eq]
  exact install w q _ v _ b (by simp [flip,zero,lower]) (fun j => by simp [flip,lower])

omit [Fintype I] [Fintype E] [Fintype K] [DecidableEq K] in
theorem event (size : Fintype.card B = 2*a) (width : 2 ≤ H) (room : 2*H ≤ a)
    (j : ℕ) (x : Word I) (v : Word E) (zero : x q = false) (σ : Perm K) :
    (physical (fun z => F (Sum.elim z v ∘ w.symm ∘ σ)) size width room j).event x q =
      changesAt (restricted F (union w q) (outside q x v) σ) (Equiv.refl (Option B)) H := by
  apply filter_congr
  intro t _
  simp only [restricted,Equiv.refl_apply,← Function.comp_assoc,lower_word w q x v t.2 zero,
    upper_word w q x v t.2 zero,Packet.assemble]

omit [Fintype I] [Fintype B] [DecidableEq B] [Fintype E] [Fintype K] [DecidableEq K] in
lemma original (x : Word I) (u : Word E) (b : Word B) :
    Packet.assemble w u b x (union w q (.inl none)) = x q ∧
    (fun i => Packet.assemble w u b x (union w q (.inl (some i)))) = b := by
  simp [Packet.assemble,union]

omit [DecidableEq K] [DecidableEq B] in
lemma exterior (x : Word I) (v : Word E) (b : Word B) (zero : x q = false)
    (balanced : ones b = a) (weight : ones (Packet.assemble w v b x) = r+j) :
    ones (outside q x v) = r+j-a := by
  have h : ones (Packet.assemble w v b x) = ones (lower (Equiv.refl (Option B)) b) +
      ones (outside q x v) := by
    rw [← lower_word w q x v b zero]
    simp only [ones,Function.comp_apply]
    rw [Equiv.sum_comp (union w q).symm (fun i => (Sum.elim (lower (Equiv.refl (Option B)) b)
      (outside q x v) i).toNat),Fintype.sum_sum_type]
    rfl
  rw [weight,lower_ones,balanced] at h
  omega

/-- The estimate conditions on the original word, not the current oriented one. -/
theorem price (band : Band F r s) (size : Fintype.card B = 2*a) (room : 2*(s+2) ≤ a)
    (fit : a ≤ r) (offset : j ≤ s) (S x : Word I) (u v : Word E) (b : Word B)
    (orig : S q = false) (zero : x q = false) (balanced : ones b = a)
    (weight : ones (Packet.assemble w v b x) = r+j) (y : Word K)
    (hy : ones y = ones (Packet.assemble w u b S)) :
    conditional (Packet.assemble w u b S) (fun σ =>
      law (base (a-j-1) (s+2)) ((physical (fun z => F (Sum.elim z v ∘ w.symm ∘ σ))
        size (show 2 ≤ s+2 by omega) room j).event x q) (s+2 : ℕ) none) y <
      64*((s:ℝ)+2)^2 / (a+1) := by
  obtain ⟨z,bal⟩ := original w q S u b
  simp_rw [event w q F size (show 2 ≤ s+2 by omega) room j x v zero]
  exact balanced_launch F band _ (union w q) (outside q x v) size room fit offset
    (exterior w q x v b zero balanced weight) (z.trans orig) (by rw [bal]; exact balanced) y hy

end
end GeodesicConsensus.Reference.LaunchSite
