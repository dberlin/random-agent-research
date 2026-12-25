module
public import SlotHalf

@[expose] public section
namespace PartialComposition.Secret.Linear.Slot
open Unbounded
open scoped Classical
noncomputable section
variable {N u v t : ℕ} {l p : List ℕ}

/-- All tests use the same physical budget with different initial restrictions. -/
inductive Test (N : ℕ) where
  | sign
  | half (space : Plenty N)
  | approx (ε : ℝ) (admissible : regime N ε)

def Test.hard {I : Type} [Fintype I] (test : Test N) (w : ℕ) (f : Promise (Cube I)) : Prop :=
  match test with
  | .sign => 2*w ≤ 11*sdeg (ordinary _) f
  | .half _ => w ≤ 2*sdeg (ordinary _) f
  | .approx ε _ => w ≤ 2*udeg (ordinary _) f ε

private theorem base_case (large : 32 ≤ depth N) (a : Valid N) (fit : Fits N [v])
    (base : budget N ≤ 32*u) (e : plan N = p ++ [u,v]) (test : Test N) :
    ∃ (I : Type) (_ : Fintype I) (f : Promise (Cube I)) (_ : Rails a [u,v] f),
      Fintype.card I ≤ 2^bill N [] ∧ test.hard (groups N ^ 2) f := by
  cases test with
  | approx ε he => exact approx_second large a fit base he
  | half space => exact half_second large a fit base (space _ _ _ e)
  | sign =>
    obtain ⟨I,inst,f,r,size,low⟩ := second (by omega) a u v fit
    refine ⟨I,inst,f,r,?_,low⟩
    rw [size,groups,← pow_mul,show 4 = (2:ℕ)^2 by decide,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    simp only [bill,List.length_nil,List.map_nil,List.sum_nil]; omega

private theorem keep {I : Type} [Fintype I] {w : ℕ} {test : Test N}
    {f : Promise (Cube I)} (h : test.hard w f) (t : ℕ) :
    test.hard (w * groups N) (fun x : Cube (I × Fin (pools N t) × Group N × Fin (symbols N t)) =>
      composition f (fun _ : I => gate (Fin (pools N t)) (Group N) (Fin (symbols N t)))
        (fun i j => x (i,j))) := by
  have price := full_price N t
  cases test with
  | sign =>
    have step := lift_sign f _ (show 0 < groups N by unfold groups; positivity) price
    simp only [Test.hard] at h ⊢
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ h).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left 11 step)
  | half space =>
    have step := lift_sign f _ (show 0 < groups N by unfold groups; positivity) price
    exact (Nat.mul_le_mul_right _ (show w ≤ 2*sdeg (ordinary _) f from h)).trans
      (by rw [mul_assoc]; exact Nat.mul_le_mul_left 2 step)
  | approx ε he =>
    have price' : Fintype.card (Group N) ≤ sdeg (ordinary _)
        (gate (Fin (pools N t)) (Group N) (Fin (symbols N t))) := by
      rw [Fintype.card_fin]; exact price
    have step := multiply he.1 f price'
    rw [Fintype.card_fin] at step
    simp only [Test.hard] at h ⊢
    exact (Nat.mul_le_mul_right _ h).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left 2 step)

/-- `p` is the not-yet-expanded part of the schedule, stored in reverse
    order. Its length is included when checking the actual slot capacity. -/
private theorem iterate (large : 32 ≤ depth N) (a : Valid N) (test : Test N)
    (e : plan N = p ++ l ++ [u,v]) (ord : (p ++ l).Pairwise (· < ·))
    (base : budget N ≤ 32*u) (fit : Fits N (l ++ [u,v]))
    (chain : (l ++ [u,v]).IsChain (fun t s => 2*s+1 ≤ 3*t)) :
    ∃ (I : Type) (_ : Fintype I) (f : Promise (Cube I)) (r : Rails a (l ++ [u,v]) f),
      Fintype.card I ≤ 2^bill N l ∧ test.hard (groups N ^ (l ++ [u,v]).length) f ∧
      (l ≠ [] → ∀ i, InRows N (2^bill N l) (l ++ [u,v]) (r.wire i)) := by
  induction l generalizing p with
  | nil =>
    obtain ⟨I,inst,f,r,size,low⟩ := base_case large a (u:=u) (v:=v) (p:=p)
      (Fits.tail fit).1 base (by simpa using e) test
    exact ⟨I,inst,f,r,size,low,fun h => (h rfl).elim⟩
  | cons t l ih =>
    have back : (p ++ [t]) ++ l = p ++ (t::l) := by simp
    obtain ⟨I,inst,f,r,size,low,_⟩ := ih (p:=p ++ [t]) (by rwa [back]) (by rwa [back])
      (Fits.tail fit).1 chain.tail
    have slots := capacity large e ord base
    have room := label_room (by omega : 16 ≤ depth N) (Fits.tail fit).1 chain.tail
    obtain ⟨next,packed⟩ := step_slots (t:=t) (S:=Fin (pools N t)) (A:=Fin (symbols N t)) r room
      (by rw [Fintype.card_fin]; exact (Nat.mul_le_mul_right _ size).trans slots)
      (by rw [Fintype.card_fin]; exact letters N t)
    have cost := (Nat.mul_le_mul_right (pools N t) size)
    have count := bill_step N t l
    refine ⟨_,inferInstance,_,next,?_,?_,?_⟩
    · simp only [Fintype.card_prod,Fintype.card_fin]
      rw [← mul_assoc]
      exact (Nat.mul_le_mul_right _ cost).trans count
    · rw [List.cons_append,List.length_cons,pow_succ]
      exact keep low t
    · intro _ i
      obtain ⟨s,j,z,hs,h⟩ := packed i
      rw [Fintype.card_fin] at hs
      have pad := Nat.le_mul_of_pos_right (2^bill N l * pools N t)
        (show 0 < groups N * symbols N t by unfold groups symbols; positivity)
      have final := Nat.le_mul_of_pos_right (2^bill N (t::l))
        (show 0 < groups N ^ (l ++ [u,v]).length by unfold groups; positivity)
      exact ⟨s,j,z,hs.trans_le (cost.trans (pad.trans (count.trans final))),h⟩

def rows (N : ℕ) := 2^(3 * budget N / 4)

theorem packed (large : 32 ≤ depth N) (a : Valid N) (test : Test N) :
    ∃ (I : Type) (_ : Fintype I) (f : Promise (Cube I)) (r : Rails a (plan N) f),
      test.hard (groups N ^ (plan N).length) f ∧ ∀ i, InRows N (rows N) (plan N) (r.wire i) := by
  obtain ⟨l,u,v,e,ne,ord,base⟩ := plan_shape large
  obtain ⟨_,_,_,low,chain,total,_⟩ := plan_spec (N:=N) (by omega)
  rw [e] at low chain total ⊢
  obtain ⟨I,inst,f,r,_,h,pack⟩ := iterate large a test (p:=[]) (l:=l) (u:=u) (v:=v)
    e ord base total.le chain
  have size : 2^bill N l ≤ rows N := Nat.pow_le_pow_right (by decide)
    (small_bill large (p:=[]) (l:=l) (u:=u) (v:=v) e ord (fun i hi => low i (List.mem_append_left _ hi)))
  refine ⟨I,inst,f,r,h,?_⟩
  cases l with
  | nil => contradiction
  | cons t l =>
    intro i
    obtain ⟨s,j,z,hs,eq⟩ := pack ne i
    exact ⟨s,j,z,hs.trans_le (Nat.mul_le_mul_right _ size),eq⟩

#check packed
#print axioms packed
end
end PartialComposition.Secret.Linear.Slot
