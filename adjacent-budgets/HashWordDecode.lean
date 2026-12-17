module
public import StackCode

@[expose] public section
namespace Adjacent.StackCode.HashWord

/-- The low component records how many bits have been consumed. Reducing
at each step keeps even intermediate unary accumulators small. -/
def step (w : Bits) (m z : ℕ) :=
  Nat.pair (z.unpair.1 + 1)
    ((2*z.unpair.2 + (w[z.unpair.1]?.getD false).toNat) % m)

private theorem step_iter (w : Bits) (m i : ℕ) (hi : i ≤ w.length) :
    (step w m)^[i] 0 = Nat.pair i
      (((w.take i).foldl (fun a b => 2*a + b.toNat) 0) % m) := by
  induction i with
  | zero => simp [Nat.pair]
  | succ i ih =>
    have h : i < w.length := hi
    rw [Function.iterate_succ_apply',ih h.le,step,Nat.unpair_pair,
      List.take_succ_eq_append_getElem h,List.foldl_append]
    simp only [List.getElem?_eq_getElem h,Option.getD_some,List.foldl_cons,List.foldl_nil]
    rw [← Nat.mod_add_mod (2 * (_ % m)),Nat.mul_mod_mod,Nat.mod_add_mod]

theorem decoded {m : ℕ} (x : Word (Nat.clog 2 m)) :
    ((step (List.ofFn x) m)^[Nat.clog 2 m] 0).unpair.2 = Hash.choose x m := by
  rw [step_iter _ _ _ (by simp),Nat.unpair_pair,List.take_of_length_le (by simp)]
  rfl

theorem decode_bound {m : ℕ} (x : Word (Nat.clog 2 m)) (i : ℕ) (hi : i ≤ Nat.clog 2 m) :
    (step (List.ofFn x) m)^[i] 0 ≤ Nat.pair (Nat.clog 2 m) m := by
  by_cases hz : m = 0
  · subst m
    have : i = 0 := by simpa using hi
    rw [this,Function.iterate_zero_apply]
    exact Nat.zero_le _
  rw [step_iter _ _ _ (by simpa using hi)]
  suffices ∀ b, Nat.pair i (b % m) ≤ Nat.pair (Nat.clog 2 m) m from this _
  intro b
  refine le_trans ?_ (Nat.pair_lt_pair_right (Nat.clog 2 m) (Nat.mod_lt b (Nat.pos_of_ne_zero hz))).le
  rcases hi.eq_or_lt with he|hl
  · rw [he]
  · exact (Nat.pair_lt_pair_left _ hl).le

#print axioms decoded
#print axioms decode_bound
end Adjacent.StackCode.HashWord
