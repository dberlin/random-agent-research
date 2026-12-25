module
public import LinearRadix
public import LinearPlan

@[expose] public section
namespace PartialComposition.Secret.Linear

/-- Upper bound on the logarithm of the unfiltered candidate count per literal. -/
def rate : List ℕ → ℕ
  | [] => 1
  | t :: _ => 4*t + 64

variable {N t : ℕ} {l : List ℕ}

private theorem size_step (large : 16 ≤ depth N) (h : Fits N (t :: l))
    (chain : (t :: l).IsChain (fun t u => 2*u+1 ≤ 3*t))
    (P : Printed (inputs N l)) (S : Slot N t)
    (size : P.size ≤ 2^(rate l * P.width)) :
    (expand P S (weight (bits N) l)).size ≤
      2^(rate (t :: l) * (expand P S (weight (bits N) l)).width) := by
  have prev : rate l ≤ 6*t+64 := by
    cases l with
    | nil => rw [rate]; omega
    | cons u l => have := (List.isChain_cons_cons.mp chain).1; rw [rate]; omega
  obtain ⟨bound, big, _⟩ := group_bound large
  have slots : weight (bits N) l ≤ 2^groups N := by
    have n := base_size large
    exact (slots_bound large h.tail.1).trans ((Nat.pow_le_pow_right (by omega : 0 < N)
      (by decide : 6 ≤ 8)).trans ((label_bound N).trans (Nat.pow_le_pow_right (by decide) (by omega))))
  rw [size_expand, width_expand]
  apply le_trans (Nat.mul_le_mul size (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ slots) _))
  rw [alphabet, ← pow_mul, ← pow_add, ← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have b : rate l + (groups N + 2*(t+12)*groups N) ≤ rate (t :: l)*groups N := by
    rw [rate]; nlinarith
  rw [← add_mul, mul_comm P.width, ← mul_assoc]
  exact Nat.mul_le_mul_right _ b

/-- There is no transfer assumption on the previous list: the recursion ends
    at the two opposite literals and uses one slot law for each actual stage. -/
theorem iterate (large : 16 ≤ depth N) (h : Fits N l)
    (chain : l.IsChain (fun t u => 2*u+1 ≤ 3*t))
    (laws : ∀ t ∈ l, ∃ S : Slot N t, Ready S) :
    ∃ P : Printed (inputs N l), P.width = groups N ^ l.length ∧
      P.size ≤ 2^(rate l * P.width) ∧ P.family.Hard (weight (bits N) l) (degree (bits N) l) (1/3) ∧
      Circuit (N^2054) (3*l.length) (Outputs P.family) ∧ Nonempty (Access N l P) := by
  induction l with
  | nil =>
    refine ⟨Printed.seed, ?_, ?_, ?_, seed_circuit _, ⟨Access.seed⟩⟩
    · rw [List.length_nil, pow_zero]; exact Fintype.card_unit
    · change Fintype.card Bool ≤ 2^(1 * Fintype.card Unit)
      simp
    · simp only [degree, List.length_nil, List.sum_nil, zero_mul, zero_add, pow_zero]
      exact Printed.seed_hard (n:=1) Nat.one_pos
  | cons t l ih =>
    obtain ⟨S, ready⟩ := laws t List.mem_cons_self
    obtain ⟨P, w, sz, hard, circuit, ⟨access⟩⟩ := ih h.tail.1 chain.tail
      (fun u hu => laws u (List.mem_cons_of_mem _ hu))
    have le : labels N ≤ groups N := by have := (group_bound large).1; omega
    refine ⟨expand P S (weight (bits N) l), ?_, size_step large h chain P S sz,
      expand_hard large h chain S P hard, ?_, ⟨access.step S ready le⟩⟩
    · exact (width_expand P S (weight (bits N) l)).trans (by rw [w, List.length_cons, pow_succ])
    · rw [List.length_cons, Nat.mul_succ]
      exact expand_circuit large h chain P S (directory ready).binary circuit

private theorem padded {i d θ : ℕ} (P : Printed i) (le : i ≤ N)
    (hard : P.family.Hard θ d (1/3)) (low : N < 2^68 * d) :
    N < 2^68 * bdeg (P.pad le).family.promise :=
  low.trans_le (Nat.mul_le_mul_left _ (Family.full _
    (Family.remap_hard _ hard (Fin.castLEEmb le) le_rfl)))

private theorem last_fits (a b c : ℕ) (h : 2 * (a * b * c) ≤ N) : c * (a * b) ≤ N := by
  rw [mul_comm]
  exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans h

private theorem terminal (large : 16 ≤ depth N) (head : l.head? = some 4)
    (chain : l.IsChain (fun t u => 2*u+1 ≤ 3*t))
    (total : l.length * bits N + l.sum = budget N) :
    inputs N l ≤ N ∧ rate l = 80 ∧ N < 2^68 * degree (bits N) l := by
  cases l with
  | nil => simp at head
  | cons t l =>
    simp only [List.head?_cons, Option.some.injEq] at head
    subst t
    obtain ⟨fit, low⟩ := final_bounds large chain total
    refine ⟨?_, rfl, low⟩
    rw [inputs, groups]
    exact last_fits _ _ _ fit
/-- Reduction of the list and degree assertions to one-slot estimates. The
    size estimate is for all candidates, before even applying the filter. -/
theorem certificates (large : 16 ≤ depth N)
    (laws : ∀ t, 4 ≤ t → t ≤ budget N → ∃ S : Slot N t, Ready S)
    (len : l.length ≤ 1 + 4*(depth N+1)) (head : l.head? = some 4)
    (lb : ∀ t ∈ l, 4 ≤ t) (chain : l.IsChain (fun t u => 2*u+1 ≤ 3*t))
    (total : l.length * bits N + l.sum = budget N) :
    ∃ P : Printed N, P.width ≤ 2^((depth N + 11)*(1 + 4*(depth N+1))) ∧
      P.size ≤ 2^(80 * P.width) ∧ N < 2^68 * bdeg P.family.promise ∧
      Deg (ordinary (Fin N)).coord P.width P.signedList ∧
      (∀ x b, P.family.promise x = some b → P.signedList x = sgn b) ∧
      (∃ d ≤ 3*(1+4*(depth N+1))+1, Circuit (N^2054) d (Outputs P.family)) ∧
      Nonempty (Access N l P) := by
  have existsSlot : ∀ u ∈ l, ∃ S : Slot N u, Ready S := by
    intro u hu
    have : u ≤ l.sum := List.le_sum_of_mem hu
    exact laws u (lb u hu) (this.trans ((Nat.le_add_left _ _).trans total.le))
  obtain ⟨P, w, sz, hard, circuit, ⟨access⟩⟩ := iterate large total.le chain existsSlot
  obtain ⟨le, price, low⟩ := terminal large head chain total
  rw [price] at sz
  obtain ⟨deg, sign⟩ := Printed.exact_signed (P.pad le)
  have width : N ≤ N^2054 := by
    have pos : 0 < (2054 : ℕ) := by decide
    generalize 2054 = e at pos ⊢
    exact Nat.le_self_pow pos.ne' N
  refine ⟨P.pad le, ?_, sz, padded P le hard low, deg, sign,
    ⟨3*l.length+1, Nat.add_le_add_right (Nat.mul_le_mul_left 3 len) 1,
      pad_circuit P le (le.trans width) circuit⟩,
    ⟨access.pad le⟩⟩
  change P.width ≤ _
  rw [w, groups, ← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul (bits_bound N) len)

#check iterate
#print axioms iterate
#check certificates
#print axioms certificates
end PartialComposition.Secret.Linear
