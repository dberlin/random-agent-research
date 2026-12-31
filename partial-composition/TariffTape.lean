module

public import TariffBound

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.ParityPrice.Tariff
open LocalRead Sweep.SequentialSweep.Routing.Uniform
variable {N : ℕ}

structure Counters where
  mark : ℕ
  degree : ℕ
  next : ℕ
  stages : List ℕ
  widths : List ℕ

def accept (a : ℕ) (z : Counters) (bit : Bool) : Counters :=
  if bit then {z with mark := z.mark+1}
  else
    let d := z.degree + a + z.mark
    ⟨0,d,3+2*(z.mark+12)+d,z.mark::z.stages,z.next::z.widths⟩

def widthsFor (a : ℕ) : List ℕ → List ℕ
  | [] => []
  | _::l => weightBits a l :: widthsFor a l

def parse (a : ℕ) (tape : List Bool) := tape.foldl (accept a) ⟨0,0,0,[],[]⟩

private lemma mark_run (a t : ℕ) (z : Counters) :
    (List.replicate t true).foldl (accept a) z = {z with mark := z.mark+t} := by
  induction t generalizing z with
  | zero => simp
  | succ t ih =>
    rw [List.replicate_succ,List.foldl_cons,ih]
    simp only [accept,ite_true,show z.mark+1+t = z.mark+(t+1) by omega]

private lemma read_all (a : ℕ) (l : List ℕ) (ys : List Bool) :
    parse a (Sweep.SequentialSweep.Routing.Uniform.pack l ys) = ys.foldl (accept a)
      ⟨0,l.length*a + l.sum,weightBits a l,l,widthsFor a l⟩ := by
  induction l generalizing ys with
  | nil => simp [parse,Sweep.SequentialSweep.Routing.Uniform.pack,widthsFor,weightBits]
  | cons t l ih =>
    rw [Sweep.SequentialSweep.Routing.Uniform.pack,ih,List.foldl_append,mark_run,List.foldl_cons]
    have d : l.length*a + l.sum + a + t = (l.length+1)*a+(t+l.sum) := by
      rw [Nat.succ_mul]; omega
    simp only [accept,ite_false,Bool.false_eq_true,Nat.zero_add,d,List.length_cons,List.sum_cons,
      weightBits,widthsFor]

theorem parse_tape (a : ℕ) (l : List ℕ) :
    parse a (Sweep.SequentialSweep.Routing.Uniform.pack l []) = ⟨0,l.length*a+l.sum,weightBits a l,l,widthsFor a l⟩ := read_all a l []

lemma tape_length (l : List ℕ) (ys : List Bool) : (Sweep.SequentialSweep.Routing.Uniform.pack l ys).length = l.sum + l.length + ys.length := by
  induction l generalizing ys with
  | nil => simp [Sweep.SequentialSweep.Routing.Uniform.pack]
  | cons t l ih =>
    rw [Sweep.SequentialSweep.Routing.Uniform.pack,ih,List.length_append,List.length_cons,List.length_replicate,List.sum_cons,List.length_cons]
    omega

/-- Each mark or delimiter takes a fixed number of counter, stack and
    conversion operations. Even a fresh scan of the tape per stage fits
    in the setup reserve, using k-bit address and payload fields. -/
lemma tape_cost (large : 16 ≤ depth N) :
    visit (groups N) * ((Sweep.SequentialSweep.Routing.Uniform.pack (plan N) []).length * (plan N).length) ≤ 256*N^3 := by
  obtain ⟨_,_,_,_,_,total,_⟩ := plan_spec large
  have bk : 1 ≤ bits N := by
    by_contra! bad
    have hk := (group_bound large).2.1
    rw [groups,show bits N = 0 by omega,pow_zero] at hk
    omega
  have len := Nat.le_mul_of_pos_right (plan N).length bk
  have b : budget N ≤ N := (Nat.sub_le _ _).trans (Nat.log_le_self _ _)
  have lt : (Sweep.SequentialSweep.Routing.Uniform.pack (plan N) []).length ≤ N := by rw [tape_length,List.length_nil]; omega
  have gn : groups N ≤ N := (Nat.le_mul_of_pos_left _ (by decide : 0 < 2^51)).trans (scale large).1
  rw [show visit (groups N) = 256*groups N by unfold visit; ring]
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left 256 gn) (Nat.mul_le_mul lt (show (plan N).length ≤ N by omega))).trans_eq
    (by ring)

end PartialComposition.Secret.Linear.ParityPrice.Tariff
