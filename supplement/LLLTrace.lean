import LLLRegisters

namespace NoisyRecovery.LLL
open NRLLL NRLLL.LLL Matrix Finset

variable {d : ℕ} {A : Mat d} {x y : State d × ℕ}

/-- Reachability over actual pass boundaries. This includes *all* finite
prefixes of a run, not only the terminal state. -/
abbrev Path (A : Mat d) (x : State d × ℕ) := Relation.ReflTransGen Pass (init (gram A),1) x

theorem path_valid (ha : A.det ≠ 0) (p : Path A x) :
    Reached (gram A) x ∧ Sized (gram A) (2 ^ beta d (bits A)) x := by
  have hg := gram_int A ha
  induction p with
  | refl => rw [init_eq]; exact ⟨reached_start, hg.sized_start⟩
  | tail _ pass ih => exact ⟨ih.1.pass hg.posDef pass, hg.sized pass ih.1.occurs ih.1.situation ih.2⟩

theorem path_small (ha : A.det ≠ 0) (p : Path A x) : Small (width d (bits A)) x.1 := by
  obtain ⟨hx,sz⟩ := path_valid ha p
  exact state_small ha hx.occurs ((gram_int A ha).tame_of_sized hx.occurs sz)

/-- Every materialized state: at a pass boundary, following the single
pre-test reduction, or after any prefix of the descending sweep. Exchange
outputs are already pass boundaries. -/
inductive Table (A : Mat d) : State d → Prop
  | boundary {x : State d × ℕ} : Path A x → Table A x.1
  | sweeping {s : State d} {p k : Fin d} {v : List (Fin d)} : Path A (s,k.val) →
      k.val = p.val+1 → v <+: below d p.val → Table A (sweep (store (s.reduce k p)) k v)

theorem Table.small {s : State d} (h : Table A s) (ha : A.det ≠ 0) : Small (width d (bits A)) s := by
  cases h with
  | boundary p => exact path_small ha p
  | @sweeping s p k v hx next pref =>
    obtain ⟨hr,sz⟩ := path_valid ha hx
    rw [store_eq,sweep_eq]
    have len : v.length ≤ p.val := pref.length_le.trans (by simp [below])
    apply (pass_small ha hr sz next v _ len).2
    intro l hl
    have := lt_of_mem_below (pref.subset hl)
    omega

/-- Actual recursive calls are represented in `Path`; fuel exhaustion is
ruled out independently by `loop_spec`. -/
theorem path_loop (n : ℕ) (p : Path A x) : Path A (loop n x).1 := by
  induction n generalizing x with
  | zero => exact p
  | succ n ih =>
    rw [loop]
    split
    next h => exact ih (p.tail (step_spec x.1 h).1)
    next => exact p

theorem path_step (p : Path A x) (h : x.2 < d) : Path A (step x.1 x.2 h).1 :=
  p.tail (step_spec x.1 h).1

theorem output_table (A : Mat d) : Table A (reduce A).1.1 := by
  simp only [reduce,dense_eq]
  exact .boundary (path_loop _ (Relation.ReflTransGen.refl))

/-- All lookups of the two arrays in the descent, including tests before
a swap. A prefix is usable before the next `foldl` step as well as after. -/
theorem prefix_table {s : State d} {p k : Fin d} (hx : Path A (s,k.val))
    (next : k.val = p.val+1) {v t : List (Fin d)} (he : below d p.val = v ++ t) :
    Table A (sweep (store (s.reduce k p)) k v) :=
  .sweeping hx next ⟨t,he.symm⟩

/-- The selected first-row dot products can be summed in any order. -/
theorem projection_bits (ha : A.det ≠ 0) (i j : Fin d) (s : Finset (Fin d)) :
    (∑ k ∈ s, A i k * (reduce A).1.1.b j k).natAbs ≤
      2^(d+(bits A+width d (bits A))) := by
  obtain ⟨hb,_,_⟩ := (output_table A).small ha
  refine (Int.natAbs_sum_le _ _).trans ?_
  rw [pow_add, pow_add]
  refine (sum_le_card_nsmul s _ (2 ^ bits A * 2 ^ width d (bits A)) (fun k _ => ?_)).trans ?_
  · rw [Int.natAbs_mul]; exact Nat.mul_le_mul (entry A i k) (hb j k)
  · rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((show s.card ≤ d by simpa using s.card_le_univ).trans Nat.lt_two_pow_self.le)

/-- A verified instruction layout for one row operation. Arity is counted
with no common-subexpression sharing: arithmetic gives one scalar output,
loads and constants give one input each. -/
inductive Formula where
  | atom (x : ℚ)
  | add (a b : Formula)
  | sub (a b : Formula)
  | mul (a b : Formula)
  | div (a b : Formula)
  | nearest (a : Formula)

namespace Formula

def val : Formula → ℚ
  | atom x => x
  | add a b => a.val + b.val
  | sub a b => a.val - b.val
  | mul a b => a.val * b.val
  | div a b => a.val / b.val
  | nearest a => round a.val

def size : Formula → ℕ
  | atom _ => 1
  | add a b | sub a b | mul a b | div a b => a.size+b.size+1
  | nearest a => a.size+3

def depth : Formula → ℕ
  | atom _ => 0
  | add a b | sub a b | mul a b | div a b => max a.depth b.depth + 1
  | nearest a => a.depth+1

def valid (w : ℕ) : Formula → Prop
  | atom x => Fits w x
  | add a b | sub a b | mul a b | div a b => valid w a ∧ valid w b
  | nearest a => valid w a

theorem cert {w} (f : Formula) (h : f.valid w) : Wire w f.val f.depth := by
  induction f with
  | atom x => exact .load h
  | add a b ia ib => exact .plus (ia h.1) (ib h.2)
  | sub a b ia ib => exact .minus (ia h.1) (ib h.2)
  | mul a b ia ib => exact .times (ia h.1) (ib h.2)
  | div a b ia ib => exact .divide (ia h.1) (ib h.2)
  | nearest a ia => exact .nearest (ia h)

open Cogentic.BinaryRational

/-- The executable gate charge of this tree, using the project's verified
normalized binary arithmetic circuits at each internal node. A nearest
integer is a half-shift followed by signed Euclidean division. -/
def gates (W : ℕ) : Formula → ℕ
  | atom _ => Runtime.unitCost W
  | add a b => gates W a + gates W b + (binaryAdd a.val b.val).2
  | sub a b => gates W a + gates W b + (binarySub a.val b.val).2
  | mul a b => gates W a + gates W b + (binaryMul a.val b.val).2
  | div a b => gates W a + gates W b + (binaryDiv a.val b.val).2
  | nearest a => gates W a + 3*Runtime.unitCost W

theorem gate_bound {w W} (f : Formula) (h : f.valid w) (hd : f.depth ≤ 16)
    (hw : 2^16*(w+1) ≤ W) : f.gates W ≤ f.size * Runtime.unitCost W := by
  induction f with
  | atom x => simp [gates,size]
  | nearest a ih =>
    simp only [gates,size,add_mul]
    exact Nat.add_le_add_right (ih h (by simp [depth] at hd; omega)) _
  | add a b ia ib =>
    simp only [depth] at hd
    have ha : a.depth ≤ 16 := by omega
    have hb : b.depth ≤ 16 := by omega
    simp only [gates,size,add_mul,one_mul]
    exact Nat.add_le_add (Nat.add_le_add (ia h.1 ha) (ib h.2 hb))
      (binaryAdd_spec _ _ W (((a.cert h.1).bits ha).trans hw) (((b.cert h.2).bits hb).trans hw)).2
  | sub a b ia ib =>
    simp only [depth] at hd
    have ha : a.depth ≤ 16 := by omega
    have hb : b.depth ≤ 16 := by omega
    simp only [gates,size,add_mul,one_mul]
    exact Nat.add_le_add (Nat.add_le_add (ia h.1 ha) (ib h.2 hb))
      (binarySub_spec _ _ W (((a.cert h.1).bits ha).trans hw) (((b.cert h.2).bits hb).trans hw)).2
  | mul a b ia ib =>
    simp only [depth] at hd
    have ha : a.depth ≤ 16 := by omega
    have hb : b.depth ≤ 16 := by omega
    simp only [gates,size,add_mul,one_mul]
    exact Nat.add_le_add (Nat.add_le_add (ia h.1 ha) (ib h.2 hb))
      (binaryMul_spec _ _ W (((a.cert h.1).bits ha).trans hw) (((b.cert h.2).bits hb).trans hw)).2
  | div a b ia ib =>
    simp only [depth] at hd
    have ha : a.depth ≤ 16 := by omega
    have hb : b.depth ≤ 16 := by omega
    simp only [gates,size,add_mul,one_mul]
    exact Nat.add_le_add (Nat.add_le_add (ia h.1 ha) (ib h.2 hb))
      (binaryDiv_spec _ _ W (((a.cert h.1).bits ha).trans hw) (((b.cert h.2).bits hb).trans hw)).2

end Formula
end NoisyRecovery.LLL

#print axioms NoisyRecovery.LLL.Table.small
#print axioms NoisyRecovery.LLL.projection_bits
#print axioms NoisyRecovery.LLL.Formula.gate_bound
