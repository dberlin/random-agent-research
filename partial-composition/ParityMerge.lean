module
public import ParityFields

@[expose] public section
namespace PartialComposition.Secret.Linear.ParityPrice
open Finset LocalRead
open scoped Classical
noncomputable section
variable {N m t : ℕ} {l : List ℕ} {P : Price N}

def joinMask (f g : Mask m) : Mask m where
  val x := f.val x * g.val x
  zero := by rw [f.zero, g.zero, one_mul]
  add x y := by rw [f.add, g.add]; ac_rfl
  trunc x := by rw [f.trunc, g.trunc]

/-- Merging two parity witnesses cannot increase the sum of their probe counts. -/
structure Closed (N : ℕ) (P : Price N) : Prop where
  free : P (unit _) 0
  merge : ∀ f g a b, P f a → P g b → ∃ c ≤ a+b, P (joinMask f g) c

theorem leaf_closed (N : ℕ) : Closed N (leaf N) := by
  refine ⟨Or.inr ⟨rfl, fun _ => rfl⟩, ?_⟩
  intro f g a b fa gb
  by_cases pos : 1 ≤ a+b
  · exact ⟨1,pos,Or.inl rfl⟩
  rcases fa with h | ⟨_,hf⟩
  · omega
  rcases gb with h | ⟨_,hg⟩
  · omega
  exact ⟨0,Nat.zero_le _,Or.inr ⟨rfl, fun x => by simp [joinMask,hf,hg]⟩⟩

theorem Closed.step_closed (cl : Closed N P) (v : Valid N) (t : ℕ) (l : List ℕ) :
    Closed N (step v t l P) := by
  constructor
  · refine ⟨fun _ => unit _, fun _ => 0, 1, fun _ => cl.free, by simp, one_mul _, ?_⟩
    intro x a
    simp [row,unit]
  · rintro f g a b ⟨u,c,s,hc,rfl,ss,hu⟩ ⟨w,d,r,hd,rfl,rr,hw⟩
    choose e bound paid using fun j => cl.merge _ _ _ _ (hc j) (hd j)
    refine ⟨∑ j, e j, ?_, fun j => joinMask (u j) (w j), e, s*r, paid, rfl, ?_, ?_⟩
    · rw [← sum_add_distrib]
      exact sum_le_sum fun j _ => bound j
    · rw [mul_mul_mul_comm, ss, rr, one_mul]
    · intro x y
      simp only [row,joinMask,prod_mul_distrib]
      exact (congrArg₂ (· * ·) (hu x y) (hw x y)).trans (mul_mul_mul_comm _ _ _ _)

theorem Closed.fold (cl : Closed N P) {ι : Type} (S : Finset ι)
    (f : ι → Mask (labels N)) (c : ι → ℕ) (paid : ∀ j, P (f j) (c j)) :
    ∃ g d, P g d ∧ d ≤ ∑ j ∈ S, c j ∧ ∀ x, g.val x = ∏ j ∈ S, (f j).val x := by
  induction S using Finset.induction_on with
  | empty => exact ⟨unit _,0,cl.free,Nat.zero_le _,fun _ => (prod_empty).symm⟩
  | @insert i S hi ih =>
    obtain ⟨g,d,hg,hd,eq⟩ := ih
    obtain ⟨e,he,hp⟩ := cl.merge _ _ _ _ (paid i) hg
    refine ⟨_,e,hp,?_,fun x => ?_⟩
    · rw [sum_insert hi]; exact he.trans (Nat.add_le_add_left hd _)
    · rw [prod_insert hi, ← eq]; rfl

/-- Reading only the half bit is feasible even with all slot coefficients zero. -/
def single (i : ℕ) (h : i < m) : Mask m where
  val x := if x.testBit i then -1 else 1
  zero := by simp
  add x y := by rw [Nat.testBit_xor]; cases x.testBit i <;> cases y.testBit i <;> norm_num
  trunc x := by simp [Nat.testBit_mod_two_pow,h]

theorem pure_signal (room : inputs N (t::l) < 2^labels N) :
    ∃ f : Mask (labels N), clean (N:=N) t l f ∧ half (N:=N) t l f = -1 ∧
      ∀ s, slot (N:=N) t l f s = 1 := by
  let p := Signal.origin N (t::l)
  have low := (Signal.node_lt (t::l) p true 0 0).trans room
  have hi := Signal.node_bit (t::l) p true 0 0
  have bit : 2*t+23 < labels N := by
    by_contra! bad
    rw [← Nat.mod_eq_of_lt low, Nat.testBit_mod_two_pow] at hi
    simp [RecoveryBound.target, Nat.not_lt.mpr bad] at hi
  refine ⟨single _ bit, ?_, ?_, ?_⟩ <;>
    simp [clean,half,slot,single,finish_bit]

#check Closed.step_closed
#print axioms Closed.step_closed
#check Closed.fold
#print axioms Closed.fold
#check pure_signal
#print axioms pure_signal
end
end PartialComposition.Secret.Linear.ParityPrice
