module
public import Breakers

@[expose] public section
namespace Adjacent.Buckets
open Finset Layout Hash Adjacent.Uniform Portfolio
open scoped Classical
noncomputable section
variable {s i : ℕ}

def unique (h : i ≤ height s) (P : Word s → Prop) (t : Trial s i) :=
  ∃ x, P x ∧ survives h x t ∧ ∀ y, P y → survives h y t → y = x

def exclusive (h : i ≤ height s) (P : Word s → Prop) (x : Word s) (t : Trial s i) :=
  P x ∧ survives h x t ∧ ∀ y, P y → survives h y t → y = x

theorem weighted_cover {J X : Type} [Fintype J] [Fintype X] (P : X → Prop)
    (Q : J → X → Prop) (h : ∀ x, P x → ∃ j, Q j x) (k u : ℕ)
    (bounds : ∀ j, count (Q j)*k ≤ u) : count P*k ≤ Fintype.card J*u := by
  have sub : univ.filter P ⊆ univ.biUnion (fun j => univ.filter (Q j)) := by
    intro x hx
    obtain ⟨j,hj⟩ := h _ (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  apply (Nat.mul_le_mul_right k ((card_le_card sub).trans card_biUnion_le)).trans
  rw [sum_mul]
  exact (sum_le_sum (s := univ) (fun j _ => bounds j)).trans (by simp)

theorem exclusive_mass (h : i ≤ height s) (P : Word s → Prop) (x : Word s) (px : P x) :
    Fintype.card (Pair s) * 2^i ≤ count (exclusive h P x) * 2^i + count P * Fintype.card (Pair s) := by
  let clash := fun t => ∃ y, P y ∧ y ≠ x ∧ survives h x t ∧ survives h y t
  have cover : count (survives h x) ≤ count (exclusive h P x) + count clash := by
    apply count_cover
    intro t good
    by_cases bad : clash t
    · exact Or.inr bad
    exact Or.inl ⟨px,good,fun y py hy => Classical.byContradiction fun ne =>
      bad ⟨y,py,ne,good,hy⟩⟩
  rw [marginal] at cover
  have pairs : count clash * 2^i ≤ count P * Fintype.card (Pair s) := by
    let D := univ.filter P
    let hit := fun y : ↥D => fun t => y.val ≠ x ∧ survives h x t ∧ survives h y.val t
    have each (y : ↥D) : count (hit y) * 2^i ≤ Fintype.card (Pair s) := by
      by_cases e : y.val = x
      · simp [hit,e,count]
      have eq : count (hit y) ≤ count (fun t => survives h x t ∧ survives h y.val t) :=
        count_le fun _ u => u.2
      exact (Nat.mul_le_mul_right _ eq).trans (joint h (Ne.symm e))
    have covers : ∀ t, clash t → ∃ y, hit y t := by
      rintro t ⟨y,py,hy⟩
      have hyD : y ∈ D := mem_filter.mpr ⟨mem_univ _,py⟩
      exact ⟨⟨y,hyD⟩,hy⟩
    have all := weighted_cover clash hit covers _ _ each
    rw [Fintype.card_coe] at all
    exact all
  apply (Nat.mul_le_mul_right _ cover).trans
  rw [Nat.add_mul]; exact Nat.add_le_add_left pairs _

theorem exclusive_sum (h : i ≤ height s) (P : Word s → Prop) :
    ∑ x ∈ univ.filter P, count (exclusive h P x) ≤ count (unique h P) := by
  simp_rw [sum_count]
  rw [sum_comm]
  apply sum_le_sum
  intro t _
  by_cases good : unique h P t
  · obtain ⟨x,hx,hxt,alone⟩ := good
    rw [ite_eq_left (show unique h P t from ⟨x,hx,hxt,alone⟩)]
    apply le_trans (sum_le_sum (g := fun y => if y = x then 1 else 0) ?_)
    · simp [hx]
    intro y _
    by_cases hy : exclusive h P y t
    · rw [ite_eq_left hy,ite_eq_left (alone _ hy.1 hy.2.1)]
    simp [hy]
  rw [ite_eq_right good]
  have none (x : Word s) : ¬exclusive h P x t := fun h => good ⟨x,h⟩
  simp [none]

theorem unique_mass (h : i ≤ height s) (P : Word s → Prop)
    (lo : 2 * count P ≤ 2^i) (hi : 2^i ≤ 4 * count P) :
    Fintype.card (Trial s i) ≤ 8 * count (unique h P) := by
  let D := univ.filter P
  have row (x : Word s) (hx : x ∈ D) :
      Fintype.card (Pair s) ≤ 2 * count (exclusive h P x) := by
    have all := exclusive_mass h P x (mem_filter.mp hx).2
    have drop := Nat.mul_le_mul_right (Fintype.card (Pair s)) lo
    rw [Nat.mul_comm (2^i),Nat.mul_assoc] at drop
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^i)
    rw [Nat.mul_assoc 2]; omega
  have total := sum_le_sum row
  rw [sum_const_nat (m := Fintype.card (Pair s)) (fun _ _ => rfl),← mul_sum] at total
  have bound : count P * Fintype.card (Pair s) ≤ 2 * count (unique h P) :=
    total.trans (Nat.mul_le_mul_left _ (exclusive_sum h P))
  have card : Fintype.card (Trial s i) = 2^i*Fintype.card (Pair s) := by
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.mul_comm]
  rw [card]
  apply (Nat.mul_le_mul_right _ hi).trans
  rw [Nat.mul_assoc]; omega

def asks (P : Word s → Prop) (t : Raw s) (i : Fin (height s+1)) (j : Fin s) :=
  let h := Nat.le_of_lt_succ i.isLt
  ∃ w, P w ∧ survives h w (trim h t).1 ∧ w j = true

def wins (P : Word s → Prop) (t : Raw s) (A : Fin (height s+1) → Word s) :=
  (∃ i, P (A i)) ∨ ∃ i j, ¬(A i j = true ↔ asks P t i j)

theorem unique_decides (P : Word s → Prop) (h : i ≤ height s) (t : Raw s)
    (a : Fin (height s+1) → Word s) (good : unique h P (trim h t).1) : wins P t a := by
  let k : Fin (height s+1) := ⟨i,Nat.lt_succ_of_le h⟩
  obtain ⟨x,hx,hxt,alone⟩ := good
  by_cases bad : ∃ i j, ¬(a i j = true ↔ asks P t i j)
  · exact Or.inr bad
  have eq : a k = x := by
    funext j
    have correct := Classical.byContradiction (fun e => bad ⟨k,j,e⟩)
    rw [Bool.eq_iff_iff,correct]
    constructor
    · rintro ⟨w,pw,hw,hj⟩
      rwa [← alone w pw hw]
    exact fun hj => ⟨x,hx,hxt,hj⟩
  exact Or.inl ⟨k,eq.symm ▸ hx⟩

/-- The unknown good level is used only in the proof. All proposed
witnesses are just the nonadaptive decision bits at their own level. -/
theorem decision_reconstruction (P : Word s → Prop) (yes : ∃ x, P x)
    (A : Raw s → Fin (height s+1) → Word s) :
    Fintype.card (Raw s) ≤ 8 * count (fun t => wins P t (A t)) := by
  obtain ⟨x,hx⟩ := yes
  have pos := count_pos_of _ x hx
  let k := Nat.log 2 (count P)
  have hi : 2^k ≤ count P := Nat.pow_log_le_self _ pos
  have lo : count P < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
  have up : count P ≤ 2^s := (card_le_univ _).trans (by simp [Word])
  have logBound : k ≤ s := Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow pos (up.trans_lt
    (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _))))
  have extra : 2 ≤ Nat.clog 2 (64*(s+2)) := by
    by_contra! bad
    have e := Nat.le_pow_clog (by decide : 1 < 2) (64*(s+2))
    have u := Nat.pow_le_pow_right (by decide : 0 < 2) (show Nat.clog 2 (64*(s+2)) ≤ 1 by omega)
    omega
  have h : k+2 ≤ height s := Nat.add_le_add logBound extra
  have mass := unique_mass h P (by rw [pow_succ]; omega) (by rw [pow_add]; omega)
  have sub : count (fun t => unique h P (trim h t).1) ≤ count (fun t => wins P t (A t)) :=
    count_le fun t hz => unique_decides P h t (A t) hz
  rw [sampled_first] at sub
  rw [Fintype.card_congr (trim h),Fintype.card_prod]
  apply (Nat.mul_le_mul_right _ mass).trans
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ sub

#print axioms unique_mass
#print axioms decision_reconstruction
end
end Adjacent.Buckets
