module
public import CircuitPayload
public import SweepScale
public import SequentialArithmetic

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.CircuitPrint
open BitTime
variable {N t : ℕ} {l : List ℕ}

/-- The register template is obtained by writing a fixed number of
    marks per input bit. The polynomial R is *only* a proof bound. -/
def width (N : ℕ) := 4096*(Nat.log 2 N+1)
def limit (N : ℕ) := N^2054

theorem registers (large : 16 ≤ depth N) :
    N ≤ limit N ∧ limit N < 2^width N ∧ width N < 2^width N := by
  have sz : N ≠ 0 := by have := base_size large; omega
  have d := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  have lower : N ≤ limit N := by
    have le : 1 ≤ (2054 : ℕ) := by decide
    unfold limit
    generalize 2054 = e at le ⊢
    exact (pow_one N).ge.trans (Nat.pow_le_pow_right (Nat.pos_of_ne_zero sz) le)
  refine ⟨lower,?_,Nat.lt_two_pow_self⟩
  unfold limit width
  have lo : 0 < (2054 : ℕ) := by decide
  have up : (2054 : ℕ) ≤ 4096 := by decide
  generalize 2054 = e at lo up ⊢
  have hi : N^e < (2^(Nat.log 2 N+1))^e := Nat.pow_lt_pow_left d (by omega)
  refine hi.trans_le ?_
  rw [← pow_mul,Nat.mul_comm 4096]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ up)

/-- All operands of the numeric recurrence. In particular, q, k*q and
    2^k fit before multiplying by the old slot count. No circuit-size
    number, product of matrix dimensions or address into the output is
    ever a loop register. -/
structure SafeStage (p : Data) (s : State) (t R : ℕ) : Prop where
  arity : s.arity ≤ R
  label : 2^p.m ≤ R
  patterns : 2^p.k ≤ R
  groups : p.k ≤ R
  positive : 1 ≤ p.k
  exponent : p.a ≤ R
  digit : 2*(t+12) ≤ R
  letter : 2^(2*(t+12)) ≤ R
  slots : 2^s.slot ≤ R
  addressStride : p.k*2^(2*(t+12)) ≤ R
  rowStride : p.k*2 ≤ R
  first : 2^s.slot*(p.k*2) ≤ R
  middle : 2^s.slot*2^p.k ≤ R
  next : (advance p s t).arity ≤ R
  nextDegree : s.degree+p.a+t ≤ R
  nextSlot : 3+2*(t+12)+(s.degree+p.a+t) ≤ R

theorem at_most (large : 16 ≤ depth N) {a : ℕ} (le : a ≤ 2054) : N^a ≤ limit N := by
  have := base_size large
  unfold limit
  generalize 2054 = e at le ⊢
  exact Nat.pow_le_pow_right (by omega) le

theorem safe_stage (large : 16 ≤ depth N) (fit : Fits N (t::l))
    (chain : (t::l).IsChain (fun t u => 2*u+1 ≤ 3*t)) :
    SafeStage (data N) (assemble (data N) l) t (limit N) := by
  rw [assemble_eq]
  have sz := base_size large
  have kn : groups N ≤ N := (Nat.le_mul_of_pos_left _ (by decide : 0 < 2^51)).trans (scale large).1
  have pos : 1 ≤ groups N := Nat.two_pow_pos _
  have slot : 1 ≤ weight (bits N) l := by rw [weight_dyadic]; exact Nat.two_pow_pos _
  have m := (candidate_bound large).trans (at_most large (by decide))
  have k := (pattern_bound large).trans (at_most large (by decide))
  have n := (input_bound large fit chain).trans (at_most large (by decide))
  have stride : groups N*alphabet t ≤ limit N := (Nat.le_mul_of_pos_left _ slot).trans n
  have q : alphabet t ≤ limit N := (Nat.le_mul_of_pos_left _ pos).trans stride
  have b : 2*(t+12) ≤ limit N := Nat.lt_two_pow_self.le.trans q
  have s := (slots_bound large fit.tail.1).trans (at_most large (by decide))
  obtain ⟨low,mid,old⟩ := circuit_width large fit chain
  have row : groups N*2 ≤ limit N := (Nat.le_mul_of_pos_left _ slot).trans low
  have deg : l.length*bits N+l.sum+bits N+t ≤ budget N := by
    unfold Fits at fit
    rw [List.length_cons,List.sum_cons,Nat.succ_mul] at fit; omega
  have small : budget N ≤ N := (Nat.sub_le _ _).trans (Nat.log_le_self _ _)
  have nn := (registers large).1
  have high := at_most large (a:=2) (by decide)
  have big : 8*N ≤ N^2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
  have top : 3+2*(t+12)+(l.length*bits N+l.sum+bits N+t) ≤ limit N := by omega
  have ak : bits N ≤ groups N := Nat.lt_two_pow_self.le
  refine ⟨old,m,k,kn.trans nn,pos,ak.trans (kn.trans nn),b,q,?_,stride,row,?_,?_,?_,deg.trans
    (small.trans nn),top⟩
  · exact (weight_dyadic (bits N) l).ge.trans s
  · change 2^weightBits (bits N) l * (groups N*2) ≤ _
    rw [← weight_dyadic]; exact low
  · change 2^weightBits (bits N) l * 2^groups N ≤ _
    rw [← weight_dyadic]; exact mid
  · rw [advance_eq]; exact n

/-- Bit indices of the pattern predicate and all proper prefixes of the
    syndrome computation stay within their allocated fields. -/
theorem row_index {k : ℕ} (hk : 1 ≤ k) (x : ℕ) : (rowKey k x).2.1 < k := by
  change x%(k*2)/2 < k
  exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (Nat.mod_lt _ (by omega))

theorem column_fit (N : ℕ) : (data N).columns.length = groups N ∧
    ∀ z ∈ (data N).columns, z < 2^labels N := by
  simp only [data,collect_eq,List.length_map,Vector.length_toList,true_and]
  intro z hz
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
  exact x.isLt

theorem partial_fit (N : ℕ) (j x : ℕ) (hj : j ≤ groups N) :
    applyColumns (fun z => (data N).columns[z]?.getD 0) j x < 2^labels N := by
  induction j with
  | zero => exact Nat.two_pow_pos _
  | succ j ih =>
    rw [applyColumns]
    refine Nat.xor_lt_two_pow (ih (Nat.le_of_succ_le hj)) ?_
    split
    · have hit : j < (data N).columns.length := by rw [(column_fit N).1]; exact hj
      rw [List.getElem?_eq_getElem hit]
      exact (column_fit N).2 _ (List.getElem_mem hit)
    · exact Nat.two_pow_pos _

/-- Each binary register is long enough for *all* scalar operands. The
    power-of-two divisors permit splitting by a scan, not long division. -/
theorem field_fit (large : 16 ≤ depth N) (fit : Fits N (t::l))
    (chain : (t::l).IsChain (fun t u => 2*u+1 ≤ 3*t)) :
    let p := data N
    let s := assemble p l
    let b := 2*(t+12)
    p.k*2 = 2^(p.a+1) ∧ p.k*2^b = 2^(p.a+b) ∧ (2^b : ℕ)/2 = 2^(b-1) ∧
    p.a+1 < width N ∧ p.a+b < width N ∧ p.k < width N ∧ p.m < width N ∧
      s.slot < width N ∧ b < width N := by
  intro p s b
  have h := safe_stage large fit chain
  have room := (registers large).2.1
  have pair : p.k*2 = 2^(p.a+1) := (pow_succ 2 p.a).symm
  have addr : p.k*2^b = 2^(p.a+b) := (pow_add 2 p.a b).symm
  have half : (2^b : ℕ)/2 = 2^(b-1) := by
    have e : b = b-1+1 := by unfold b; omega
    conv => lhs; rw [e,pow_succ,Nat.mul_div_cancel _ (by decide : 0 < 2)]
  have lt {x : ℕ} (hx : 2^x ≤ limit N) : x < width N := by
    by_contra! hn
    exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide) hn)) (hx.trans_lt room)
  exact ⟨pair,addr,half,lt (pair.ge.trans h.rowStride),lt (addr.ge.trans h.addressStride),
    lt h.patterns,lt h.label,lt h.slots,lt h.letter⟩

end PartialComposition.Secret.Linear.Sweep.CircuitPrint
