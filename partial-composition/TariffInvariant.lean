module

public import TariffConvolution

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.ParityPrice.Tariff
open LocalRead Finset
variable {N t : ℕ} {l : List ℕ} {p : Table N} {P : Price N}

private lemma insert_ticket (S : Finset (Group N)) (F : Group N → Ticket N)
    (x : Group N) (hx : x ∉ S) (a : Ticket N) :
    ∑ i ∈ insert x S, (Function.update F x a i).2 = a.2 + ∑ i ∈ S, (F i).2 := by
  rw [sum_insert hx,Function.update_self]
  refine congrArg (_ + ·) (sum_congr rfl fun i hi => ?_)
  rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hx)]

/-- In row n the key records exactly the residual parity on the slot;
    no assumption is made about reachability of the parent address. -/
theorem row_iff (rep : Represents N p P) (S : Finset (Group N)) (s : Key N l) (d : ℕ) :
    row (scatter N t l p) S.card s ≤ (d : Cost) ↔
    ∃ F, Carries N t l P S s F ∧ (∑ j ∈ S, (F j).2) ≤ d := by
  induction S using Finset.induction_on generalizing s d with
  | empty =>
    rw [card_empty,row,origin]
    constructor
    · intro h
      have eq : s = blank _ := by
        split at h
        · assumption
        · simp at h
      refine ⟨fun _ => (unit _,0),⟨by simp,?_⟩,by simp⟩
      simp only [prod_empty]
      exact (blank_iff s).mp eq
    · rintro ⟨F,⟨_,a⟩,_⟩
      simp only [prod_empty] at a
      rw [ite_eq_left ((blank_iff s).mpr a)]
      exact WithTop.coe_le_coe.mpr (Nat.zero_le _)
  | @insert x S hx ih =>
    rw [card_insert_of_notMem hx,one_step rep]
    constructor
    · rintro ⟨u,c,r,h,le,prev⟩
      obtain ⟨F,⟨ok,eq⟩,sum⟩ := (ih _ _).mp prev
      let G := Function.update F x (decode u,c)
      refine ⟨G,⟨?_,?_⟩,?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · simpa only [G,Function.update_self] using h
        · unfold G
          rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hx)]
          exact ok j hj
      · intro z
        unfold G
        rw [prod_insert hx,Function.update_self]
        have e := (toggled (t:=t) u s (fun w => ∏ j ∈ S, slot (N:=N) t l (F j).1 w)).mp eq z
        refine Eq.trans ?_ e
        apply congrArg (_ * ·)
        refine prod_congr rfl fun j hj => ?_
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hx)]
      · unfold G
        rw [insert_ticket _ _ _ hx]
        exact (Nat.add_le_add_left sum c).trans le
    · rintro ⟨F,⟨ok,eq⟩,le⟩
      rw [sum_insert hx] at le
      refine ⟨encode (F x).1,(F x).2,_,by rw [roundtrip]; exact ok x (mem_insert_self ..),le,?_⟩
      apply (ih _ _).mpr
      refine ⟨F,⟨fun j hj => ok j (mem_insert_of_mem hj),?_⟩,le_rfl⟩
      apply (toggled (t:=t) _ _ _).mpr
      intro z
      rw [roundtrip]
      simpa only [prod_insert hx] using eq z

lemma active_iff (rep : Represents N p P) (S : Finset (Group N)) (d : ℕ) :
    row (scatter N t l p) S.card (blank _) ≤ (d : Cost) ↔
    ∃ F, bundle N t l P S F ∧ (∑ j ∈ S, (F j).2) ≤ d := by
  rw [row_iff rep]
  simp only [Carries,bundle,blank_value]

end PartialComposition.Secret.Linear.ParityPrice.Tariff
