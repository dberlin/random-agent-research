module
public import SystemBank
public import SystemSweep
public import SystemInverse

@[expose] public section
namespace PartialComposition.Secret.Linear.Systematic
open PrefixRank OrderedFiber LocalRead
variable {N : ℕ}

/-- Positive sign indices are complements of the binary columns. -/
theorem early (v : Valid N) (i : ℕ) (hi : i < labels N) :
    (sample N (2^i)).val = (2^labels N-1) ^^^ (if i = 0 then 0 else 2^(i-1)) := by
  let j : Group N := ⟨i,hi.trans_le v.le⟩
  have e : (Sweep.columns N)[i]'(hi.trans_le v.le) = sample N (2^i) := by
    rw [Sweep.columns_eq]; exact column_eq j
  rw [← e]
  simp only [Sweep.columns, Vector.getElem_ofFn]
  change (Sweep.join 0 (Sweep.run (labels N) (groups N)).2[j.val]).val = _
  simp only [Sweep.join, Fin.val_zero, Nat.zero_xor, first_index j hi]
  exact Nat.xor_comm _ _

/-- Invert the low block by toggling wire zero and one new wire at a time. -/
theorem low_inverse (large : 16 ≤ depth N) : Low N (inverse (labels N-1)) := by
  have n : 2 ≤ N := (by decide : 2 ≤ 2^51).trans (base_size large)
  have pos : 0 < labels N := Nat.clog_pos (by decide)
    (lt_of_lt_of_le (by decide : 1 < 2^8) (Nat.pow_le_pow_left n 8))
  have v := valid large
  have eq : labels N - 1 + 1 = labels N := by omega
  intro s hs
  have h := inverse_spec (n:=labels N-1) (fun x => (sample N x).val)
  rw [eq] at h
  refine h ?_ ?_ ?_ ?_ hs
  · simp [sample_zero]
  · intro x y hx hy
    have cap := Nat.pow_le_pow_right (by decide : 0 < 2) v.le
    exact sample_xor N x y (hx.trans_le cap) (hy.trans_le cap)
  · simpa using early v 0 pos
  · intro i hi
    simpa using early v (i+1) (by omega)

def directory (N : ℕ) : Bank N := bank N (inverse (labels N-1))

theorem directory_eq (large : 16 ≤ depth N) :
    full (directory N) (valid large).le = table (valid large) :=
  bank_eq _ (low_inverse large)

theorem rank_wires (large : 16 ≤ depth N) (s : Label N) (r : ℕ)
    (hr : r < 2^(groups N-labels N)) (j : ℕ) :
    (bucket (valid large) s.val r).testBit (labels N+j) = r.testBit j :=
  high_bit _ s r hr (low_inverse large) j

def emit (large : 16 ≤ depth N) (b : Fin (indexBits N (plan N)) → Bool) :=
  expandBits (full (directory N) (valid large).le) (plan N) (extend b)

theorem emit_spec (large : 16 ≤ depth N) (b : Fin (indexBits N (plan N)) → Bool) :
    let out := emit large b
    let term := emitTerm N large (bitIndex N (plan N) b)
    out.1 = term.1 ∧ out.2.1 = term.2.1 ∧ out.2.2 = term.2.2 * groups N ∧
    out.2.2 ≤ 2 * groups N ^ (plan N).length * groups N := by
  rw [emit, directory_eq large]
  exact shared_expansion large b

#check early
#print axioms early
#check low_inverse
#print axioms low_inverse
#check directory_eq
#print axioms directory_eq
#check rank_wires
#print axioms rank_wires
#check emit_spec
#print axioms emit_spec
end PartialComposition.Secret.Linear.Systematic
