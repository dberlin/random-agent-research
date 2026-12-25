module
public import LinkedNextMarks
public import LinkedNextRank
public import LinkedNextGuard
public import RigidForceLift
@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList.Linked.Next
open Classical Finset Rectangular
attribute [local instance] axisEq

abbrev volume (k : ℕ) := (t k+k)^2 * (t k*k+1) * ((t k)^2+1) * ((t k)^3+1)

/-- The explicit two-list obstruction before choosing the threshold. The
output alphabet includes separate marker rows in each of the `s` copies;
only the primary rows are charged in the lower bound. -/
theorem linked_six (F : Type) [Field F] (k s : ℕ) (hk : 2 ≤ k) (hs : 0 < s) :
    ∃ (T : Fin s → (∀ i, X k (Fin s) i) → F) (l m : ℕ)
      (first : Fin l → Pattern I) (second : Fin m → Pattern I),
      l = Fintype.card (A k)-1 + (Fintype.card (B k)-1) + (t k-1) ∧ m = 17*t k+1 ∧
      l < 18*t k ∧ m < 18*t k ∧
      (∀ j, (first j).parts.card = 2) ∧ (∀ j, (second j).parts.card = 2) ∧
      (∀ j, ¬ Rectangular.Realizes (T j) first) ∧
      ∀ S, (∀ j, Extends S (T j) first) → (∀ j, Extends S (T j) second) →
        (∀ i, i ≠ o → S i = univ) ∧ s * volume k ≤ (S o).card := by
  have pos : 0 < t k := Nat.mul_pos (by omega) (by omega)
  let : NeZero s := ⟨hs.ne'⟩
  let : NeZero (t k+k) := ⟨by omega⟩
  let base : Out k (Fin s) := Classical.arbitrary _
  obtain ⟨L⟩ := labels hk
  let G := L.guard base pos
  let e : X k (Fin s) o ≃ Fin s × (P k ⊕ G.Mark) := Equiv.refl _
  obtain ⟨cuts,R,early,dep,rich,supp,sys⟩ := marked base F hk L pos
  refine ⟨G.data e R,_,_,patterns G.first,patterns cuts,?_,(length hk).1,guard_budget hk,
    (length hk).2,fun _ => Cut.two _,fun _ => Cut.two _,G.guard_impossible e R dep rich,?_⟩
  · simp only [Guard.Slot,PairSlot,Except,Fintype.card_sum,Fintype.card_fin]
  · intro S h₁ h₂
    have full := G.inputs e R dep rich supp 0 (h₁ 0)
    refine ⟨fun i hi => eq_univ_of_forall (full i hi),?_⟩
    have need := G.output e R dep early sys full h₂
    rw [Fintype.card_fin,(sizes k).2.2.2] at need
    exact need

/-- Explicit floor and integer inequalities for the half-integral power. -/
theorem scale {q : ℕ} (hq : 72 ≤ q) :
    let k := Nat.sqrt (q/18)
    2 ≤ k ∧ 18*t k ≤ q ∧ ∀ s : ℕ, s^2 * q^17 ≤ 72^17 * (s * volume k)^2 := by
  intro k
  have lo : k*k ≤ q/18 := Nat.sqrt_le _
  have hi : q/18 < (k+1)*(k+1) := Nat.lt_succ_sqrt _
  have hk : 2 ≤ k := by
    by_contra! bad
    have := Nat.mul_le_mul (show k+1 ≤ 2 by omega) (show k+1 ≤ 2 by omega)
    omega
  have qk : q ≤ 72*(k*k) := by
    have bound := Nat.mul_le_mul (show k+1 ≤ 2*k by omega) (show k+1 ≤ 2*k by omega)
    nlinarith [show q < 18*((k+1)*(k+1)) by omega]
  refine ⟨hk,by unfold t; omega,fun s => ?_⟩
  have lower : k^17 ≤ volume k := by
    calc
      k^17 = (t k)^2 * (t k*k) * (t k)^2 * (t k)^3 := by unfold t; ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.pow_le_pow_left (Nat.le_add_right _ _) 2) (Nat.le_succ _)) (Nat.le_succ _)) (Nat.le_succ _)
  calc
    s^2 * q^17 ≤ s^2 * (72*(k*k))^17 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left qk 17)
    _ = 72^17 * (s * k^17)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ lower) 2)

/-- Theorem 16, lower bound for arbitrary competing boxes over any field.
It already holds for the two extension tests on individual family members,
and hence also with prescribed-value transport by any competing sections. -/
theorem linked_six_lower (F : Type) [Field F] (s q : ℕ) (hs : 0 < s) (hq : 72 ≤ q) :
    let k := Nat.sqrt (q/18)
    ∃ (T : Fin s → (∀ i, X k (Fin s) i) → F) (l m : ℕ)
      (first : Fin l → Pattern I) (second : Fin m → Pattern I),
      l < q ∧ m < q ∧ (∀ j, (first j).parts.card = 2) ∧ (∀ j, (second j).parts.card = 2) ∧
      let need := fun S : ∀ i, Finset (X k (Fin s) i) =>
        (∀ i, i ≠ o → S i = univ) ∧ s * volume k ≤ (S o).card ∧
          s^2 * q^17 ≤ 72^17 * (S o).card^2
      (∀ S, (∀ j, Extends S (T j) first) → (∀ j, Extends S (T j) second) → need S) ∧
      (∀ B, (∀ j, ReverseRigid B (T j) first) → (∀ j, ReverseRigid B (T j) second) → need B.letters) ∧
      (∀ B, RigidPreserves T q B → need B.letters) := by
  intro k
  obtain ⟨hk,short,power⟩ := scale hq
  obtain ⟨T,l,m,p,r,_,_,len₁,len₂,two₁,two₂,_,force⟩ := linked_six F k s hk hs
  have hl := lt_of_lt_of_le len₁ short
  have hm := lt_of_lt_of_le len₂ short
  refine ⟨T,l,m,p,r,hl,hm,two₁,two₂,?_⟩
  intro need
  have both (S) (u : ∀ j, Extends S (T j) p) (v : ∀ j, Extends S (T j) r) : need S := by
    obtain ⟨full,size⟩ := force S u v
    exact ⟨full,size,(power s).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size 2))⟩
  exact ⟨both,fun B u v => both B.letters (fun j => (u j).extendsList) (fun j => (v j).extendsList),
    fun B h => both B.letters (fun j => (h.reverse j hl _).extendsList)
      (fun j => (h.reverse j hm _).extendsList)⟩

#check linked_six
#print axioms linked_six
#check scale
#print axioms scale
#check linked_six_lower
#print axioms linked_six_lower
end SliceCore.Block.Joint.TwoList.Linked.Next
