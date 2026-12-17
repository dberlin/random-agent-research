import BooleanBound

/-! Direct connection algorithm for the quintic XOR-of-AND circuit.
The two loops use comparisons, addition, and truncated subtraction. The
first computes the field layout; the second never forms an exponential
power. Gate addresses are five counters, not an exponentially large table. -/
namespace BooleanTransfer.Uniform
open Finset
variable {n : ℕ}

def grow (m h : ℕ) := if 2*h < 11*m then 3*h else h

def half (n : ℕ) := (grow (n/70))^[n] 1

def cut (M x : ℕ) := if x < M then x else x-M

def twice (h a : ℕ) := cut (3*h) (2*a)

def bitAt (n i b k q l : ℕ) : Bit :=
  let h := half n
  let a := (twice h)^[k] l
  residueBit h (cut (3*h) (2*i+b+a)) q

private theorem growing (m t : ℕ) :
    (grow m)^[t] 1 = 3 ^ min t (Nat.clog 3 ((11*m+1)/2)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    by_cases ht : t < Nat.clog 3 ((11*m+1)/2)
    · have h : ¬((11*m+1)/2 ≤ 3^t) :=
        mt (Nat.clog_le_iff_le_pow (by decide : 1 < 3)).mpr (not_le.mpr ht)
      rw [min_eq_left ht.le,min_eq_left ht,grow,ite_eq_left (by omega),pow_succ,mul_comm]
    · have h := Nat.le_pow_clog (by decide : 1 < 3) ((11*m+1)/2)
      rw [min_eq_right (by omega),min_eq_right (by omega),grow,ite_eq_right (by omega)]

theorem layout_loop (hn : 70 ≤ n) : 2*half n = width (n/70) := by
  have h : Nat.clog 3 ((11*(n/70)+1)/2) ≤ n := by
    rw [Nat.clog_le_iff_le_pow (by decide)]
    exact le_trans (by omega : (11*(n/70)+1)/2 ≤ n) (Nat.lt_pow_self (by decide : 1 < 3)).le
  rw [half,growing,min_eq_right h,width]

private theorem cut_eq {M x : ℕ} (h : x < 2*M) : cut M x = x % M := by
  unfold cut
  split
  · exact (Nat.mod_eq_of_lt ‹_›).symm
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]

private theorem residue_loop {h l : ℕ} (hl : l < 2*h) (t : ℕ) :
    (twice h)^[t] l = doubleMod (3*h) l t := by
  induction t with
  | zero => simp [doubleMod,Nat.mod_eq_of_lt (by omega : l < 3*h)]
  | succ t ih =>
    have hd := doubleMod_lt (by omega : 3*h > 0) l t
    rw [Function.iterate_succ_apply',ih,twice,cut_eq (by omega),doubleMod,mul_comm 2]

/-- Direct connection: an AND gate is present exactly for coefficient one.
The five ports of the gate address the three data bits and the two seed bits. -/
theorem connection (hn : 70 ≤ n) (i b k : Fin (n/70)) (q l : Fin (width (n/70))) :
    bitAt n i b k q l = coefficient (3^Nat.clog 3 ((11*(n/70)+1)/2)) i b k q l := by
  have hw := layout_loop hn
  have h0 : half n = 3^Nat.clog 3 ((11*(n/70)+1)/2) := by unfold width at hw; omega
  have hlo := (width_bounds (layout hn).1).1
  have hl : l.val < 2*half n := by omega
  have ha := doubleMod_lt (by omega : 3*half n > 0) l k
  dsimp only [bitAt,coefficient]
  rw [← h0,residue_loop hl,cut_eq (by omega)]

/-- XOR of the enabled AND gates and the padding wires. Constants and
repeated input ports are allowed. There is no advice string. -/
def circuit (x : Input (n/70) (width (n/70)) (padding n)) : Bit :=
  (∑ i, ∑ b, ∑ k, ∑ q, ∑ l,
    x.1 i * (x.1 b * (x.1 k * (x.2.1.1 q * (x.2.1.2 l * bitAt n i b k q l))))) +
    ∑ r, x.2.2 r

theorem circuit_eq (hn : 70 ≤ n) : circuit (n := n) = largeFamily hn := by
  funext x
  unfold circuit largeFamily
  simp only [connection hn]
  exact (generated _ _).symm

theorem gate_bound (hn : 70 ≤ n) :
    (n/70)^3 * (width (n/70))^2 + padding n + 1 ≤ n^5 + n + 1 := by
  have hl := (layout hn).2.2.2
  rw [show (5:ℕ) = 3+2 from rfl,pow_add]
  gcongr <;> omega

/-- Five gate coordinates, input length, data length, loop counter, layout
accumulator, residue accumulator and arithmetic scratch fit in eleven words.
All intermediate operands (not just reduced residues) are included. -/
def words (n : ℕ) := Nat.clog 2 n + 4

def fits (n : ℕ) (x : ℕ) := x < 2^words n

theorem workspace (hn : 70 ≤ n) (i b k : Fin (n/70)) (q l : Fin (width (n/70))) :
    11 * words n ≤ 55 * Nat.clog 2 n ∧
    fits n n ∧ fits n (n/70) ∧ fits n i ∧ fits n b ∧ fits n k ∧ fits n q ∧ fits n l ∧
    fits n (11*(n/70)) ∧ fits n (n/70+2*width (n/70)) ∧
    (∀ t ≤ n, let h := (grow (n/70))^[t] 1
              fits n t ∧ fits n h ∧ fits n (2*h) ∧ fits n (3*h)) ∧
    (∀ t ≤ k.val, let a := (twice (half n))^[t] l
                  fits n t ∧ fits n a ∧ fits n (2*a) ∧ fits n (2*i.val+b.val+a) ∧
                  fits n (cut (3*half n) (2*i.val+b.val+a))) := by
  have hw := layout_loop hn
  have hwl := (layout hn).2.2.2
  have hl : l.val < 2*half n := by omega
  have hp := Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < n)
  have maxword : 16*n ≤ 2^words n := by
    rw [words,pow_add,mul_comm]
    exact Nat.mul_le_mul_right 16 (Nat.le_pow_clog (by decide) n)
  have fit {v : ℕ} (hv : v < 16*n) : fits n v := lt_of_lt_of_le hv maxword
  refine ⟨by unfold words; omega,fit (by omega),fit (by omega),fit (by omega),
    fit (by omega),fit (by omega),fit (by omega),fit (by omega),fit (by omega),fit (by omega),?_,?_⟩
  · intro t ht
    have h : (grow (n/70))^[t] 1 ≤ half n := by
      rw [half,growing,growing]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    dsimp only
    exact ⟨fit (by omega),fit (by omega),fit (by omega),fit (by omega)⟩
  · intro t ht
    have ha := doubleMod_lt (by omega : 3*half n > 0) l t
    dsimp only
    rw [residue_loop hl]
    refine ⟨fit (by omega),fit (by omega),fit (by omega),fit (by omega),fit ?_⟩
    unfold cut
    split <;> omega

#print axioms connection
#print axioms circuit_eq
#print axioms gate_bound
#print axioms workspace
end BooleanTransfer.Uniform
