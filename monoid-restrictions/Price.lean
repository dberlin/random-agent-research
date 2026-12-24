module

public import Words

@[expose] public section
namespace MonoidRestrictions.Physical
open Finset Components RankScale
noncomputable section

private theorem majority {I : Type} (x : I → Bool) (T : Finset I) :
    ∃ U ⊆ T, T.card ≤ 2*U.card ∧ ∃ b, ∀ i ∈ U, x i = b := by
  have size := card_filter_add_card_filter_not (s := T) (fun i => x i = true)
  by_cases h : T.card ≤ 2*(T.filter fun i => x i = true).card
  · exact ⟨_,filter_subset _ _,h,true,fun _ hi => (mem_filter.mp hi).2⟩
  · refine ⟨T.filter fun i => ¬x i = true,filter_subset _ _,by omega,false,?_⟩
    intro i hi
    simpa using (mem_filter.mp hi).2

/-- `p` counts parents, not lists. Every parent, including a padding-only
one, may spend the entire per-parent allowance. -/
private theorem account {R D t L m q p s v : ℕ}
    (ht : 0 < t) (hd : 0 < D) (hl : 0 < L) (hq : 0 < q)
    (base : 144*L*q*t^2*q^t ≤ R) (pack : p*(R*D) ≤ 2*t*m)
    (sparse : m ≤ 18*t*D*s) (price : s ≤ p*q + q^t*(2*v)) :
    m ≤ 48*t*D*q^t*v ∧ L*(p*q) ≤ v := by
  have pins : 72*t*D*q^t*(L*(p*q)) ≤ m := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*t by omega)
    calc
      _ = p*((144*L*q*t^2*q^t)*D) := by ring
      _ ≤ p*(R*D) := Nat.mul_le_mul_left p (Nat.mul_le_mul_right D base)
      _ ≤ _ := pack
  have loss : 72*t*D*(p*q) ≤ m := by
    apply le_trans _ pins
    rw [mul_assoc (72*t*D), ← mul_assoc (q^t)]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity))
  have size : m ≤ 48*t*D*q^t*v := by
    have hi := sparse.trans (Nat.mul_le_mul_left _ price)
    have sum : 4*m ≤ m + 3*(48*t*D*q^t*v) := by
      calc
        _ ≤ 4*(18*t*D*(p*q + q^t*(2*v))) := Nat.mul_le_mul_left 4 hi
        _ = 72*t*D*(p*q) + 3*(48*t*D*q^t*v) := by ring
        _ ≤ _ := Nat.add_le_add_right loss _
    omega
  refine ⟨size,Nat.le_of_mul_le_mul_left ?_ (show 0 < 48*t*D*q^t by positivity)⟩
  apply le_trans _ (pins.trans size)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (by decide : 48 ≤ 72))))

variable {I P M : Type} [DecidableEq I] [Fintype P] [Monoid M] [Fintype M] [DecidableEq M]
  {D R t L m : ℕ} {S : Finset I} {loc : I → Finset ℕ} {owner : ℕ → I}
  {active : ℕ → Prop} [DecidablePred active] {a : P → ℕ}

/-- All words assembled out of the parents are fixed by the same replies.
The free sites have one common baseline bit, with at least L per cyclic sum. -/
theorem priced (u : ℕ → Bool → M) (x : I → Bool) {n e : ℕ} (law : ∀ y : M, y^(n+e) = y^n)
    (ht : 0 < t) (hd : 0 < D) (hl : 0 < L)
    (base : 144*L*Fintype.card M*t^2*Fintype.card M^t ≤ R)
    (pack : Fintype.card P*(R*D) ≤ 2*t*m) (sparse : m ≤ 18*t*D*S.card)
    (positions : ∀ i j, j ∈ loc i ↔ active j ∧ owner j = i)
    (separate : ∀ p q, ∀ j, a p ≤ j → j < a p + R*D → a q ≤ j → j < a q + R*D → p = q)
    (light : ∀ i, (loc i).card ≤ t)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (padded (loc i) D (R*D)) (padded (loc j) D (R*D)))
    (inside : ∀ p i j, locHit S loc (a p) D R i j → 0 < j ∧ j+1 < R)
    (tests : ∀ p, Tests R (locHit S loc (a p) D R) (childValue owner active u (a p) D)) :
    ∃ (U : Finset I) (Q : Finset (ℕ × Finset I)), U ⊆ S ∧ (∃ b, ∀ i ∈ U, x i = b) ∧
      m ≤ 48*t*D*Fintype.card M^t*U.card ∧ L*Q.card ≤ U.card ∧
      Q.card ≤ Fintype.card P * Fintype.card M ∧
      (∀ q ∈ Q, 0 < q.1 ∧ q.1 ∣ e ∧ q.2 ⊆ U) ∧
      ∀ B ⊆ U, ∀ C ⊆ U, (∀ q ∈ Q, reading q B = reading q C) → ∀ ps : List P,
        (ps.map fun p => piece (siteFactor owner active u) B (a p) (a p + R*D)).prod =
        (ps.map fun p => piece (siteFactor owner active u) C (a p) (a p + R*D)).prod := by
  obtain ⟨T,Q,sub,cost,num,ord,dec⟩ := words u law hd positions separate light sep inside tests
  obtain ⟨U,su,big,flat⟩ := majority x T
  obtain ⟨size,bill⟩ := account ht hd hl Fintype.card_pos base pack sparse
    (cost.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ big) _))
  let trim := fun q : ℕ × Finset I => (q.1,q.2 ∩ U)
  refine ⟨U,Q.image trim,su.trans sub,flat,size,
    (Nat.mul_le_mul_left L (card_image_le.trans num)).trans bill,card_image_le.trans num,?_,?_⟩
  · intro r hr
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hr
    exact ⟨(ord q hq).1,(ord q hq).2.1,inter_subset_right⟩
  intro B hb C hc same ps
  have eq (q) (hq : q ∈ Q) : reading q B = reading q C := by
    have restrict (A : Finset I) (ha : A ⊆ U) : reading (trim q) A = reading q A := by
      unfold reading trim
      simp only [← inter_assoc,inter_eq_left.mpr (inter_subset_left.trans ha : A ∩ q.2 ⊆ U)]
    rw [← restrict B hb,← restrict C hc]
    exact same _ (mem_image_of_mem trim hq)
  exact congrArg List.prod (List.map_congr_left fun p _ => dec B (hb.trans su) C (hc.trans su) eq p)

#print axioms priced
end
end MonoidRestrictions.Physical
