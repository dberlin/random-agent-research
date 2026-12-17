module
public import FiniteMaps

@[expose] public section
namespace Adjacent.ProductLift
open Finset Filter Layout Protocol Product Adjacent.Uniform Hash Machine Adjacent.Runtime
set_option synthInstance.maxSize 512

/-- Copy *all* raw header bits of each block, including the unused matrix rows.
The seed of another block never participates in the simulation. -/
def eval (s : ℕ) (z : Word (inputBits s)) : Word (outputBits s) :=
  (blocks (s^9) (header s)).symm (generate universal s ∘ blocks (s^9) (seedWidth s) z)

theorem eval_eq : eval = productMap universal := rfl

theorem block_eq (s : ℕ) (z : Word (inputBits s)) (j : Fin (s^9)) :
    queryParts s (blocks (s^9) (header s) (eval s z) j) =
      let p := Hash.split (fieldWidth s) s (blocks (s^9) (seedWidth s) z j)
      (p.1,target universal p.1 p.2) := by
  simp only [eval,Equiv.apply_symm_apply,Function.comp_apply,Hash.generate]

abbrev Inv (e : ℕ) := ∀ n, List Bool → Word (clock e n) → List Bool

def wins (e : ℕ) (I : Inv e) (n : ℕ) (z : Word (clock e n) × Word (inputBits n)) :=
  ∃ u, List.ofFn u = I n (List.ofFn (eval n z.2)) z.1 ∧ eval n u = eval n z.2

/-- Test at most k+1 cells, so even a malformed answer cannot require an
unbounded traversal. A substitute word still has to pass verification. -/
def readReply (k : ℕ) (xs : List Bool) : Word k :=
  let reply := xs.take (k+1)
  if reply.length = k then fun i => reply[i.val]?.getD false else fun _ => false

theorem readReply_ok {k : ℕ} (w : Word k) : readReply k (List.ofFn w) = w := by
  funext i
  simp [readReply,List.take_of_length_le (show (List.ofFn w).length ≤ k+1 by simp)]

theorem readReply_malformed {k : ℕ} {xs : List Bool} (h : xs.length ≠ k) :
    readReply k xs = fun _ => false := by
  have bad : (xs.take (k+1)).length ≠ k := by rw [List.length_take]; omega
  simp only [readReply,ite_eq_right bad]

def normalize (e : ℕ) (I : Inv e) : Inverter (clock e) := fun s y r =>
  readReply (inputBits s) (I s (List.ofFn y) r)

theorem normalized_success {s c e : ℕ} (I : Inv e) (win : NotSmall s c (wins e I s)) :
    NotSmall s c (productSuccess universal (normalize e I) s) := by
  let E := Equiv.prodComm (Word (clock e s)) (Word (inputBits s))
  unfold NotSmall
  rw [← Fintype.card_congr E]
  apply (show _ ≤ _ from win).trans
  apply Nat.mul_le_mul_left
  apply change_tape E
  rintro ⟨r,x⟩ ⟨u,hu,eq⟩
  change eval s (readReply (inputBits s) (I s (List.ofFn (eval s x)) r)) = eval s x
  rw [← hu,readReply_ok,eq]

def coins (e c : ℕ) := finderCoins (clock e) c

/-- An attempt consumes a fresh background and inverter tape. Within it
all positions share those tapes, just as in the finite product theorem. -/
def candidate (e c : ℕ) (I : Inv e) (s : ℕ) (y : Query s) (u : Word (coins e c s))
    (i : Fin (attempts s c)) (j : Fin (s^9)) : Seed s :=
  proposed (generate universal s) (answerProduct (normalize e I) s) y
    (parseTape (coins := clock e) s c u i) j

def check (s : ℕ) (y : Query s) (z : Seed s) : Decidable (Hash.inverse universal s y z) := by
  unfold Hash.inverse
  infer_instance

def finder (e c : ℕ) (I : Inv e) : Uniform.Finder (coins e c) := fun s _ y u =>
  letI := check s y
  let tr := candidate e c I s y u
  pad (Scan.pick (fun i => ∃ j, Hash.inverse universal s y (tr i j))
    (fun i => Scan.pick (fun j => Hash.inverse universal s y (tr i j)) (tr i)))

theorem finder_eq (e c : ℕ) (I : Inv e) :
    finder e c I = findInverse universal (normalize e I) c := by
  funext s d y u
  unfold finder
  dsimp only
  rw [Scan.pick_eq]
  have eq (i : Fin (attempts s c)) := Scan.pick_eq
    (fun j => Hash.inverse universal s y (candidate e c I s y u i j)) (candidate e c I s y u i)
      (D := fun _ => check s y _)
  simp only [eq]
  rfl

theorem accurate (e c : ℕ) (I : Inv e) (kind : Frequency)
    (win : kind.lengths (fun n => NotSmall n c (wins e I n))) :
    kind.lengths (Uniform.accurate Compute.policy (finder e c I) 1) := by
  rw [finder_eq]
  refine Frequency.transfer win ?_
  filter_upwards [beats_power (c+1),eventually_ge_atTop 3] with s hg hs
  intro good
  apply uniform_inverse_error universal Compute.accept _ hs _ (normalized_success I good)
  apply lt_of_lt_of_le _ hg
  apply Nat.mul_lt_mul_of_pos_left _ (by decide)
  exact lt_of_le_of_lt (Nat.pow_le_pow_left (by omega : s ≤ s+1) c)
    (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self c))

local infixl:65 " ⊕ₚ " => poly_add
local infixl:70 " ⊗ₚ " => poly_mul

theorem poly_seed : PolyLength seedWidth := by
  have h := poly_height poly_id
  have m := h ⊗ₚ poly_id
  exact poly_const 2 ⊗ₚ poly_clog poly_id ⊕ₚ poly_clog (h ⊕ₚ poly_const 1) ⊕ₚ (m ⊕ₚ m) ⊕ₚ poly_id

theorem poly_header : PolyLength header := by
  have h := poly_height poly_id
  have two := poly_const 2
  exact two ⊗ₚ poly_clog poly_id ⊕ₚ poly_clog (h ⊕ₚ poly_const 1) ⊕ₚ
    h ⊗ₚ (two ⊗ₚ poly_id ⊕ₚ poly_const 1)

theorem poly_input : PolyLength inputBits := poly_pow 9 poly_id ⊗ₚ poly_seed

theorem poly_output : PolyLength outputBits := poly_pow 9 poly_id ⊗ₚ poly_header

theorem poly_attempts (c : ℕ) : PolyLength (fun s => attempts s c) :=
  poly_pow 8 poly_id ⊗ₚ (poly_const 2 ⊗ₚ poly_pow c poly_id ⊗ₚ poly_pow 9 poly_id)

theorem poly_coins (e c : ℕ) : PolyLength (coins e c) :=
  poly_attempts c ⊗ₚ (poly_input ⊕ₚ poly_pow e (poly_id ⊕ₚ poly_const 2))

/-- Charge the full header copy, addressing, and a comparison pass even
when the block is only generated. Each target row has its own level scan;
each right-matrix parity may re-run the simulator once per bit. -/
def blockWork (s : ℕ) (z : Seed s) :=
  let p := Hash.split (fieldWidth s) s z
  64*(1+seedWidth s+header s)^2 +
    ∑ j : Fin (height s), (32*(1+Nat.clog 2 (height s+1)) +
      s*(64 + if j.val < level p.1 then 0 else bitWork p.1 p.2))

def blockCap (s : ℕ) := 64*(1+seedWidth s+header s)^2 + verifyCap s

theorem block_bound {s : ℕ} (hs : 0 < s) (z : Seed s) : blockWork s z ≤ blockCap s := by
  unfold blockWork blockCap verifyCap
  apply Nat.add_le_add_left
  apply le_trans _ (Nat.le_add_right ..)
  apply sum_cap
  intro j
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_left
  split
  · exact Nat.zero_le _
  exact bit_bound hs _ _

theorem poly_block : PolyLength blockCap :=
  poly_const 64 ⊗ₚ poly_pow 2 (poly_const 1 ⊕ₚ poly_seed ⊕ₚ poly_header) ⊕ₚ policy_poly

/-- Include unary input and length scans, the three binary ceiling logs,
the fixed powers, and traversals of both flattened product words. -/
def setup (s : ℕ) :=
  128*(1+s+64*(s+2)+height s+seedWidth s+header s+inputBits s+outputBits s)

theorem poly_setup : PolyLength setup :=
  poly_const 128 ⊗ₚ (poly_const 1 ⊕ₚ poly_id ⊕ₚ poly_const 64 ⊗ₚ (poly_id ⊕ₚ poly_const 2)
    ⊕ₚ poly_height poly_id ⊕ₚ poly_seed ⊕ₚ poly_header ⊕ₚ poly_input ⊕ₚ poly_output)

def evalWork (s : ℕ) (z : Word (inputBits s)) :=
  setup s + ∑ j : Fin (s^9), blockWork s (blocks (s^9) (seedWidth s) z j)

def evalCap (s : ℕ) := setup s + s^9*blockCap s

theorem positive_size {s : ℕ} (j : Fin (s^9)) : 0 < s := by
  by_contra! h
  have := j.isLt
  simp [Nat.eq_zero_of_le_zero h] at this

theorem eval_bound (s : ℕ) (z : Word (inputBits s)) : evalWork s z ≤ evalCap s :=
  Nat.add_le_add_left (sum_cap fun j => block_bound (positive_size j) _) _

theorem poly_eval : PolyLength evalCap :=
  poly_setup ⊕ₚ poly_pow 9 poly_id ⊗ₚ poly_block

/-- The same background as the tape parser in `candidate`, before
substitution of the public query in one coordinate. -/
def background (e c s : ℕ) (u : Word (coins e c s)) (i : Fin (attempts s c)) :=
  (Hash.split (inputBits s) (clock e s)
    (blocks (attempts s c) (inputBits s + clock e s) u i)).1

theorem background_eq (e c s : ℕ) (u : Word (coins e c s)) (i : Fin (attempts s c)) :
    blocks (s^9) (seedWidth s) (background e c s u i) =
      (parseTape (coins := clock e) s c u i).1 := rfl

/-- A call to the supplied subroutine is charged its full clock. The
remaining charge covers insertion, writing its finite argument, slicing
its tape and traversing the truncated reply even once per accessed bit. -/
def callWork (e s : ℕ) :=
  clock e s + 64*(1+inputBits s+outputBits s+clock e s)^2

def trialWork (e c : ℕ) (I : Inv e) (s : ℕ) (y : Query s) (u : Word (coins e c s))
    (i : Fin (attempts s c)) (j : Fin (s^9)) :=
  evalWork s (background e c s u i) + callWork e s +
    blockWork s (candidate e c I s y u i j)

def trialCap (e s : ℕ) := evalCap s + callWork e s + blockCap s

theorem poly_trial (e : ℕ) : PolyLength (trialCap e) := by
  have clk := poly_pow e (poly_id ⊕ₚ poly_const 2)
  exact poly_eval ⊕ₚ (clk ⊕ₚ poly_const 64 ⊗ₚ poly_pow 2
    (poly_const 1 ⊕ₚ poly_input ⊕ₚ poly_output ⊕ₚ clk)) ⊕ₚ poly_block

/-- Reserve the two nested minimum scans, tape addressing, padding,
and computing both exponent-dependent loop bounds even if no trial hits. -/
def scanWork (e c s : ℕ) :=
  setup s + 128*(1+e+c+coins e c s+attempts s c+s^9+clock e s)^2

/-- A full pass for the outer filter, a fresh pass for the inner filter,
and another evaluation for the returned candidate. -/
def work (e c : ℕ) (I : Inv e) (s : ℕ) (y : Query s) (u : Word (coins e c s)) :=
  scanWork e c s + 3 * ∑ i : Fin (attempts s c), ∑ j : Fin (s^9), trialWork e c I s y u i j

def workCap (e c s : ℕ) := scanWork e c s + 3*(attempts s c*(s^9*trialCap e s))

theorem work_bound (e c : ℕ) (I : Inv e) (s : ℕ) (y : Query s) (u : Word (coins e c s)) :
    work e c I s y u ≤ workCap e c s := by
  unfold work workCap
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  apply sum_cap
  intro i
  apply sum_cap
  intro j
  exact Nat.add_le_add (Nat.add_le_add_right (eval_bound ..) _)
    (block_bound (positive_size j) _)

theorem poly_work (e c : ℕ) : PolyLength (workCap e c) := by
  have q := poly_pow 9 poly_id
  have a := poly_attempts c
  have clk := poly_pow e (poly_id ⊕ₚ poly_const 2)
  have scan := poly_setup ⊕ₚ poly_const 128 ⊗ₚ poly_pow 2
    (poly_const (1+e+c) ⊕ₚ poly_coins e c ⊕ₚ a ⊕ₚ q ⊕ₚ clk)
  exact scan ⊕ₚ poly_const 3 ⊗ₚ (a ⊗ₚ (q ⊗ₚ poly_trial e))

/-- The one clock bounds both work and tape, with no dependence on the
particular inputs, replies or the frequency of successful lengths. -/
theorem bounded (e c : ℕ) :
    ∃ d, ∀ s, coins e c s ≤ clock d s ∧
      ∀ (I : Inv e) y u, work e c I s y u ≤ clock d s := by
  obtain ⟨d,hd⟩ := poly_add (poly_coins e c) (poly_work e c)
  exact ⟨d,fun s => ⟨(Nat.le_add_right ..).trans (hd s),fun I y u =>
    (work_bound e c I s y u).trans ((Nat.le_add_left ..).trans (hd s))⟩⟩

/-- Interface for a four-stack presentation. The scan proofs alone are
not a compilation theorem for the four-stack instruction set. -/
def package (p d : ℕ) (hi : ComputableLength inputBits) (ho : ComputableLength outputBits)
    (run : ∀ n x, Machine.output p n (List.ofFn x) (fun _ => false) (clock d n) =
      some (List.ofFn (eval n x))) : FiniteMaps.Map :=
  ⟨inputBits,outputBits,eval,poly_input,poly_output,hi,ho,p,d,run⟩

#print axioms eval_bound
#print axioms poly_eval
#print axioms background_eq
#print axioms work_bound
#print axioms poly_work
#print axioms bounded
#print axioms eval_eq
#print axioms block_eq
#print axioms readReply_malformed
#print axioms normalized_success
#print axioms finder_eq
#print axioms accurate
#print axioms poly_coins
end Adjacent.ProductLift
