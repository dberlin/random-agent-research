module
public import ParitySignal

@[expose] public section
namespace PartialComposition.Secret.Linear.ParityPrice
open Finset LocalRead Signal
open scoped Classical

theorem delta_iff {N t c e : ℕ} {l : List ℕ} (v : Valid N)
    (room : inputs N (t::l) < 2^labels N) (inc : StrictMono (amount c e))
    (eq : base N t l (menu N c e) = amount c e (price v (t::l))) :
    delta N t l (menu N c e) = 0 ↔ neutral v t l := by
  constructor
  · intro hz
    obtain ⟨S,F,odd,b,cost⟩ := (total_minima (P:=menu N c e) room (fun _ => ⟨_,rfl⟩)).2
    refine ⟨S,fun j => (F j).1,odd,?_,b.2⟩
    intro j hj
    have pay := b.1 j hj
    refine ⟨(reads_cons _).mpr pay.2,inc.injective ?_⟩
    have free := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp (cost.trans hz) j hj
    exact pay.1.symm.trans (((Nat.sub_eq_zero_iff_le.mp free).antisymm (base_le pay)).trans eq)
  · rintro ⟨S,f,odd,b,slots⟩
    apply Nat.eq_zero_of_le_zero
    apply Nat.sInf_le (s := oddBills N t l (menu N c e))
    refine ⟨S,fun j => (f j,base N t l (menu N c e)),odd,⟨?_,slots⟩,?_⟩
    · intro j hj
      exact ⟨eq.trans (congrArg (amount c e) (b j hj).2.symm),(reads_cons _).mp (b j hj).1⟩
    · exact sum_eq_zero fun _ _ => Nat.sub_self _

theorem empty_neutral {N t : ℕ} (v : Valid N) {g : Mask (labels N)}
    (h : readsBit N [t] g) (opt : (active N g).card = price v [t]) : neutral v t [] := by
  refine ⟨{first N},fun _ => g,by simp,fun _ _ => ⟨h,opt⟩,fun s => ?_⟩
  have zero : finish t [] (first N) s 0 false = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [finish_bit,weightBits,Nat.add_zero]
    split_ifs <;> simp [first, *]
  rw [prod_singleton,slot,zero,g.zero]

#check delta_iff
#print axioms delta_iff
#check empty_neutral
#print axioms empty_neutral
end PartialComposition.Secret.Linear.ParityPrice
