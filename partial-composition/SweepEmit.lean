module
public import SweepPass
public import SweepScale
public import SweepToggle

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep
open Finset Systematic LocalRead
variable {N : ℕ}

/-- A word operation is charged its full width, including transfers. Reserve
    eight word operations per column for reading, complementing, forming a
    unit vector, selecting, writing and loop control. The fixed toggle network
    inside each column is charged separately by its number of XOR gates. -/
def prepare (N : ℕ) : Bank N × ℕ :=
  let k := groups N
  let m := labels N
  let w := 2*k+1
  let data := passes m w k
  let cols := Vector.ofFn fun j : Group N =>
    toggle (m-1) (if j.val < m then 2^j.val else (join 0 data.2.1[j.val]).val)
  (cols.map fun p => Fin.ofNat _ p.1,
    (data.2.2 + 8*k)*w + ∑ j : Group N, cols[j.val].2)

theorem prepare_spec (N : ℕ) : prepare N =
    (Systematic.directory N, (4*2^labels N + groups N*(14*2^labels N+8) + 8*groups N)*
      (2*groups N+1) + groups N*(2*(labels N-1))) := by
  simp only [prepare, passes_spec (le_refl (groups N)) (m:=labels N), Systematic.directory, bank, columns,
    Vector.getElem_ofFn]
  refine Prod.ext ?_ ?_
  · apply Vector.ext
    intro i hi
    simp only [Vector.getElem_map, Vector.getElem_ofFn, toggle_spec]
  · simp only [toggle_spec, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

private theorem charge {m k : ℕ} (mk : m ≤ k) (hk : 1 ≤ k) :
    (4*2^m + k*(14*2^m+8) + 8*k)*(2*k+1) + k*(2*(m-1)) ≤ 128*k^2*2^m := by
  have hm : 1 ≤ 2^m := Nat.two_pow_pos _
  have a : 2^m ≤ k*2^m := Nat.le_mul_of_pos_left _ hk
  have b : k ≤ k*2^m := Nat.le_mul_of_pos_right _ hm
  have c : 4*2^m + k*(14*2^m+8) + 8*k ≤ 34*(k*2^m) := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm k 14, Nat.mul_assoc, Nat.mul_comm k 8]
    omega
  calc
    _ ≤ 34*(k*2^m)*(3*k) + k*(2*(k*2^m)) := Nat.add_le_add
      (Nat.mul_le_mul c (by omega)) (Nat.mul_le_mul_left _ (by omega))
    _ = 104*k^2*2^m := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

/-- A fresh sweep and compact inverse followed by the fixed field wiring.
    The final counter includes both AND and XOR for every accumulated bit.
    This model charges data operations, not synthesis of the wiring. -/
def indexed (large : 16 ≤ depth N) (b : Fin (indexBits N (plan N)) → Bool) :=
  let init := prepare N
  let out := expandBits (full init.1 (valid large).le) (plan N) (extend b)
  (out.1, out.2.1, init.2 + 2*out.2.2)

theorem indexed_spec (large : 16 ≤ depth N) (b : Fin (indexBits N (plan N)) → Bool) :
    let out := indexed large b
    let term := emitTerm N large (bitIndex N (plan N) b)
    out.1 = term.1 ∧ out.2.1 = term.2.1 ∧
    out.2.2 ≤ 2^31 * N^8 * (Nat.log 2 N+1)^2 := by
  have same : (prepare N).1 = Systematic.directory N := congrArg Prod.fst (prepare_spec N)
  have cost : (prepare N).2 ≤ 128 * groups N ^ 2 * 2^labels N := by
    rw [prepare_spec]
    exact charge (valid large).le ((show 1 ≤ 128 by decide).trans (group_bound large).2.1)
  obtain ⟨color,term,_,bound⟩ := emit_spec large b
  unfold indexed
  simp only [same]
  refine ⟨color,term,le_trans (Nat.add_le_add cost (Nat.mul_le_mul_left 2 bound)) ?_⟩
  rw [show 2 * (2 * groups N ^ (plan N).length * groups N) =
      4 * groups N ^ (plan N).length * groups N by ring]
  exact bit_budget large

#check prepare_spec
#print axioms prepare_spec
#check indexed_spec
#print axioms indexed_spec
end PartialComposition.Secret.Linear.Sweep
