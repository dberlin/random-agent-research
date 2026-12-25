module

public import Gates
public import Witness

@[expose] public section
namespace AdaptiveMCSP
open Finset

variable {D I : Type} {S : Bank D}

/-- XOR uses a disjunction, a conjunction, a negation and a conjunction. -/
theorem payload_xor_cost {a b : Wire D} (ha : a ∈ S) (hb : b ∈ S) :
    Cost S 4 {fun x => a x ^^ b x} := by
  have e : (fun x => a x ^^ b x) = (fun x => (a x || b x) && !(a x && b x)) := by
    funext x
    cases a x <;> cases b x <;> rfl
  rw [e]
  have hn := (Step.conj ha hb).cost.trans (Step.neg (Set.mem_singleton _)).cost
  exact ((Step.disj ha hb).cost.join hn).trans
    (Step.conj (Or.inl (Set.mem_singleton _)) (Or.inr (Set.mem_singleton _))).cost

def wireParity (f : I → Wire D) (s : Finset I) : Wire D :=
  fun x => decide ((∏ i ∈ s, sign (f i x)) ≠ 1)

private theorem wireParity_insert [DecidableEq I] (f : I → Wire D) (s : Finset I)
    (i : I) (hi : i ∉ s) :
    wireParity f (insert i s) = fun x => f i x ^^ wireParity f s x := by
  funext x
  have h : (∏ j ∈ s, sign (f j x)) = 1 ∨ (∏ j ∈ s, sign (f j x)) = -1 := by
    clear hi
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [prod_insert hj]
      rcases ih with h | h <;> rw [h] <;> cases f j x <;> simp [sign]
  unfold wireParity
  rw [prod_insert hi]
  rcases h with h | h <;> rw [h] <;> cases f i x <;> simp [sign]

theorem wireParity_cost (f : I → Wire D) (s : Finset I) (hz : (fun _ => false) ∈ S)
    (hf : ∀ i, f i ∈ S) : Cost S (4 * s.card) {wireParity f s} := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have he : wireParity f ∅ = (fun _ => false) := by ext; simp [wireParity]
    rw [he]
    exact .free (Set.singleton_subset_iff.mpr hz)
  | @insert i s hi ih =>
    rw [wireParity_insert f s i hi, card_insert_of_notMem hi, Nat.mul_succ]
    exact ih.keep.trans (payload_xor_cost (Or.inl (hf i)) (Or.inr (Set.mem_singleton _)))

/-- Extend the whole bank by one coordinate: each old subset supplies exactly
one new XOR, and is also retained for the subsets not using that coordinate. -/
theorem shared_parities_cost (f : I → Wire D) (s : Finset I) (hz : (fun _ => false) ∈ S)
    (hf : ∀ i, f i ∈ S) :
    Cost S ((2 ^ s.card - 1) * 4) (wireParity f '' (s.powerset : Set (Finset I))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have he : wireParity f ∅ = (fun _ => false) := by ext; simp [wireParity]
    exact .free (by simpa [he] using hz)
  | @insert i s hi ih =>
    let T := S ∪ wireParity f '' (s.powerset : Set (Finset I))
    have new : Cost T (s.powerset.card * 4)
        ((fun t => wireParity f (insert i t)) '' (s.powerset : Set (Finset I))) := by
      apply Cost.each
      intro t ht
      rw [wireParity_insert f t i (fun hit => hi (mem_powerset.mp ht hit))]
      exact payload_xor_cost (Or.inl (hf i)) (Or.inr ⟨t, ht, rfl⟩)
    apply (ih.keep.trans new.keep).mono Set.Subset.rfl
    · rw [card_powerset, card_insert_of_notMem hi, pow_succ]
      have : 0 < 2 ^ s.card := Nat.pow_pos (by decide)
      omega
    · rintro _ ⟨t, ht, rfl⟩
      have ht' := subset_insert_iff.mp (mem_powerset.mp ht)
      by_cases h : i ∈ t
      · exact Or.inr ⟨t.erase i, mem_powerset.mpr ht', congrArg (wireParity f) (insert_erase h)⟩
      · rw [erase_eq_of_notMem h] at ht'
        exact Or.inl (Or.inr ⟨t, mem_powerset.mpr ht', rfl⟩)

variable {G L r h X Y t R : ℕ}

/-- A comparison to a fixed position, including every possible literal negation. -/
theorem decode_cost (code : Fin L ↪ (Fin t → Bool)) (j : D → Fin L) (l : Fin L)
    (ho : (fun _ => true) ∈ S) (hj : ∀ i, (fun x => code (j x) i) ∈ S) :
    Cost S (2 * t) {fun x => decide (j x = l)} := by
  let test (s : Finset (Fin t)) : Wire D := fun x => decide (∀ i ∈ s, code (j x) i = code l i)
  have aux (s : Finset (Fin t)) : Cost S (2 * s.card) {test s} := by
    induction s using Finset.induction_on with
    | empty =>
      have he : test ∅ = (fun _ => true) := by ext; simp [test]
      rw [he]
      exact .free (Set.singleton_subset_iff.mpr ho)
    | @insert i s hi ih =>
      let lit : Wire D := fun x => decide (code (j x) i = code l i)
      have hl : Cost S 1 {lit} := by
        cases e : code l i
        · simpa [lit, e] using (Step.neg (hj i)).cost
        · simpa [lit, e] using (Cost.free (n := 1) (Set.singleton_subset_iff.mpr (hj i)))
      have he : test (insert i s) = fun x => lit x && test s x := by
        ext; simp [test, lit]
      rw [he, card_insert_of_notMem hi, Nat.mul_succ]
      exact (ih.join hl).trans
        (Step.conj (Or.inr (Set.mem_singleton _)) (Or.inl (Set.mem_singleton _))).cost
  have he : test univ = fun x => decide (j x = l) := by
    ext x
    simp [test]
    exact funext_iff.symm.trans code.injective.eq_iff
  simpa [he] using aux univ

/-- The shared signal indexed by group, position and possible block. -/
def payloadSignal (s : ColumnSelector G L h Y) (y : D → Fin Y)
    (p : Fin G × Fin L × ColumnWord h) : Wire D := fun x =>
  decide ((s (y x) p.1).1 = p.2.1) && columnParity p.2.2 (s (y x) p.1).2

theorem payloadSignals_cost (s : ColumnSelector G L h Y) (y : D → Fin Y)
    (code : Fin L ↪ (Fin t → Bool)) (hz : (fun _ => false) ∈ S) (ho : (fun _ => true) ∈ S)
    (hj : ∀ g i, (fun x => code (s (y x) g).1 i) ∈ S)
    (hw : ∀ g i, (fun x => (s (y x) g).2 i) ∈ S) :
    Cost S (G * ((2 ^ h - 1) * 4) + G * L * (2 * t) + G * (L * 2 ^ h))
      (Set.range (payloadSignal s y)) := by
  let f (g : Fin G) (i : Fin h) : Wire D := fun x => (s (y x) g).2 i
  let bank (g : Fin G) := wireParity (f g) '' ((univ : Finset (Fin h)).powerset : Set _)
  have hp (u : Finset (Fin G)) : Cost S (u.card * ((2 ^ h - 1) * 4)) (⋃ g ∈ u, bank g) := by
    induction u using Finset.induction_on with
    | empty => exact .free (by simp)
    | @insert g u hg ih =>
      have hk : Cost S ((2 ^ h - 1) * 4) (bank g) := by
        simpa only [card_univ, Fintype.card_fin] using shared_parities_cost (f g) univ hz (hw g)
      rw [card_insert_of_notMem hg, Nat.succ_mul]
      exact (ih.join hk).mono Set.Subset.rfl le_rfl (by simp [Set.union_comm])
  let dec (p : Fin G × Fin L) : Wire D := fun x => decide ((s (y x) p.1).1 = p.2)
  have hd := Cost.all dec (fun p => decode_cost code (fun x => (s (y x) p.1).1) p.2 ho (hj p.1))
  have base := (hp univ).join hd
  simp only [card_univ, Fintype.card_fin, Fintype.card_prod] at base
  apply base.trans
  have hc : Fintype.card (Fin G × Fin L × ColumnWord h) * 1 = G * (L * 2 ^ h) := by
    simp [ColumnWord]
  rw [← hc]
  apply Cost.all
  rintro ⟨g, l, a⟩
  apply Step.cost
  apply Step.conj (Or.inr (Set.mem_range_self (f := dec) (g,l)))
  left
  refine Set.mem_iUnion₂.mpr ⟨g, mem_univ _, univ.filter (fun i => a i),
    mem_powerset.mpr (subset_univ _), ?_⟩
  funext x
  simp only [wireParity, prod_filter, f, columnParity, columnSign]

#check payloadSignals_cost
#print axioms payloadSignals_cost
#print axioms wireParity_cost

end AdaptiveMCSP
