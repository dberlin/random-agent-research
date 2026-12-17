module
public import Compute

@[expose] public section
namespace Adjacent.Runtime
open Finset Layout Protocol Adjacent.Uniform Machine
variable {N b s k p n : ℕ}


/-- The size of the control word bounds every label in its paired list. -/
theorem entry_bound (p i : ℕ) : entry p i ≤ p := by
  have drop : ((fun z : ℕ => z.unpair.2)^[i] p) ≤ p := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact le_trans (Nat.unpair_right_le _) ih
  exact le_trans (Nat.unpair_left_le _) drop

theorem state_input (p n : ℕ) (input : List Bool) (tape : ℕ → Bool) (t : ℕ) :
    let z := execute p n input tape t
    z.pc ≤ p+1 ∧ z.used ≤ t ∧ ∀ i, (z.stack i).length ≤ n+input.length+t := by
  refine ⟨?_,usage ..,?_⟩
  · induction t with
    | zero => exact Nat.succ_le_succ (Nat.zero_le _)
    | succ t ih =>
      change ((step p tape)^[t+1] _).pc ≤ _
      rw [Function.iterate_succ_apply']
      change (step p tape (execute p n input tape t)).pc ≤ _
      generalize execute p n input tape t = z at ih ⊢
      have h := (Nat.unpair_right_le _).trans (entry_bound p (z.pc-1))
      have a := (Nat.unpair_left_le _).trans h
      have b := (Nat.unpair_right_le _).trans h
      simp only [step]
      split
      · exact ih
      split <;> dsimp <;> (try split_ifs) <;> omega
  · induction t with
    | zero => intro i; simp [execute,start]; split_ifs <;> simp
    | succ t ih =>
      intro i
      change (((step p tape)^[t+1] _).stack i).length ≤ _
      rw [Function.iterate_succ_apply']
      change ((step p tape (execute p n input tape t)).stack i).length ≤ _
      generalize execute p n input tape t = z at ih ⊢
      have hi := ih i
      simp only [step]
      split
      · omega
      split <;> simp only [Function.update_apply] <;> (try split_ifs) <;>
        first | omega | (simp only [List.length_cons,List.length_tail]; grind)

theorem state_bound (p n : ℕ) (tape : ℕ → Bool) (t : ℕ) :
    let z := execute p n [] tape t
    z.pc ≤ p+1 ∧ z.used ≤ t ∧ ∀ i, (z.stack i).length ≤ n+t := by
  simpa using state_input p n [] tape t

/-- One `unpair` per skipped instruction, followed by three for the entry,
opcode and branch labels. Halting is absorbing. -/
def decodes (p n : ℕ) (tape : ℕ → Bool) (t : ℕ) (input : List Bool := []) :=
  ∑ i ∈ range t, let z := execute p n input tape i
                 if z.pc = 0 then 0 else z.pc - 1 + 3

theorem decode_work (p n : ℕ) (tape : ℕ → Bool) (t : ℕ) (input : List Bool := []) :
    decodes p n tape t input ≤ t * (p+3) := by
  have bound : ∀ i ∈ range t, (let z := execute p n input tape i
    if z.pc = 0 then 0 else z.pc-1+3) ≤ p+3 := by
    intro i _; dsimp only
    have h := (state_input p n input tape i).1
    split <;> omega
  exact (sum_le_sum bound).trans (by simp)

theorem decode_fields {s : ℕ} (hs : 0 < s) (H : Hash.Field s) (x : Word s) :
    let fields := (Hash.params s H).1
    let p := Hash.choose fields.1 s
    let n := Hash.choose fields.2 s + 1
    let tape := tapeOf x
    p < s ∧ n ≤ s ∧ decodes p n tape s ≤ s*(s+3) ∧
      ∀ t ≤ s, let z := execute p n [] tape t
               z.pc ≤ s ∧ z.used ≤ s ∧ ∀ i, (z.stack i).length ≤ 2*s := by
  intro fields p n tape
  have hp : p < s := Nat.mod_lt _ hs
  have hn : n ≤ s := Nat.mod_lt _ hs
  refine ⟨hp,hn,(decode_work p n tape s).trans (Nat.mul_le_mul_left _ (by omega)),?_⟩
  intro t ht
  obtain ⟨a,b,c⟩ := state_bound p n tape t
  exact ⟨by omega,b.trans ht,fun i => (c i).trans (by omega)⟩

open Compute

theorem unary_size {xs ys : List Bool} {m : ℕ}
    (e : unary xs k = some (m,ys)) : m + ys.length + 1 = k + xs.length := by
  induction xs generalizing k with
  | nil => simp [unary] at e
  | cons c xs ih =>
    cases c
    · simp [unary] at e
      rcases e with ⟨rfl,rfl⟩; simp; omega
    have h := ih (k := k+1) e
    rw [List.length_cons]; omega

/-- A parser operation is a stack action, token dispatch, unary-token bit or
one traversal of a list cell when reading a variable assignment. -/
def parserWork (a : List Bool) : ℕ → List Bool → List Bool → ℕ
  | _,[],[_] => 1
  | t+1,false :: op :: xs,x :: y :: st =>
    5 + parserWork a t xs ((if op then x || y else x && y) :: st)
  | t+1,true :: false :: xs,x :: st => 4 + parserWork a t xs ((!x) :: st)
  | t+1,true :: true :: xs,st =>
    match unary xs 0 with
    | none => 2 + xs.length
    | some (i,ys) =>
      match a[i]? with
      | none => 3 + i + a.length
      | some v => 5 + i + i + parserWork a t ys (v :: st)
  | _,_,_ => 1

theorem parser_bound (a : List Bool) (t : ℕ) (xs st : List Bool) :
    parserWork a t xs st ≤ 1 + t * (5 + xs.length + a.length) := by
  induction t generalizing xs st with
  | zero => unfold parserWork; split <;> first | contradiction | simp
  | succ t ih =>
    rw [Nat.succ_mul]
    unfold parserWork
    split
    · omega
    · rename_i t' b ys x y l e
      have et := Nat.succ.inj e
      subst t'
      have h := ih ys ((if b then x || y else x && y) :: l)
      simp only [List.length_cons]; nlinarith
    · rename_i t' ys x l e
      have et := Nat.succ.inj e
      subst t'
      have h := ih ys ((!x) :: l)
      simp only [List.length_cons]; nlinarith
    · rename_i l _ _ _ t' zs he
      have et := Nat.succ.inj he
      subst t'
      split
      · simp; omega
      rename_i i ys e
      have h := unary_size e
      split
      · simp; omega
      rename_i v hv
      have e' := List.getElem?_eq_some_iff.mp hv
      have lt := e'.choose
      have h' := ih ys (v :: l)
      have mul : t * ys.length ≤ t * zs.length := Nat.mul_le_mul_left _ (by omega)
      simp only [List.length_cons]; nlinarith
    · omega

def satWork (y w : Word s) :=
  let formula := (((List.ofFn y).reverse.dropWhile (!·)).drop 1).reverse
  8*s+1 + match unary formula 0 with
  | none => 0
  | some (k,xs) => parserWork ((List.ofFn w).take k) s xs []

theorem sat_bound (y w : Word s) : satWork y w ≤ 8*s+1 + (1+s*(5+s+s)) := by
  unfold satWork
  let l := (List.ofFn y).reverse
  have drop (a : List Bool) : (a.dropWhile (!·)).length ≤ a.length := by
    induction a with
    | nil => simp
    | cons c xs ih => cases c <;> simp [List.dropWhile]; omega
  have hl : (l.dropWhile (!·)).length ≤ s := (drop l).trans (by simp [l])
  dsimp only
  apply Nat.add_le_add_left
  split
  · exact Nat.zero_le _
  rename_i k xs e
  have h := unary_size e
  simp only [List.length_reverse,List.length_drop] at h
  have hx : xs.length ≤ s := by unfold l at hl; omega
  apply (parser_bound ..).trans
  have hw : ((List.ofFn w).take k).length ≤ s := by simp
  gcongr

def dispatchDecodes (s p n : ℕ) (x : Word s) :=
  let prog := p.unpair.2
  match p.unpair.1 with
  | 0 => decodes prog n (tapeOf x) s
  | 1 =>
    let z := (n-1).unpair
    if z.2 ≤ s then decodes prog z.1 (fun _ => false) s (List.ofFn (front z.2 (tapeOf x)))
    else 0
  | v+2 => decodes prog n (tapeOf x) (s/2) + decodes v n (fun _ => false) (s/2)

theorem dispatch_bound (s p n : ℕ) (x : Word s) :
    dispatchDecodes s p n x ≤ s*(p+3) := by
  have code := Nat.unpair_right_le p
  have label := Nat.unpair_left_le p
  have le (i : ℕ) (hi : i ≤ p) (m : ℕ) (t : ℕ → Bool) (k : ℕ) (u : List Bool) :
      decodes i m t k u ≤ k*(p+3) :=
    (decode_work i m t k u).trans (Nat.mul_le_mul_left _ (by omega))
  unfold dispatchDecodes
  dsimp only
  split
  · exact le _ code ..
  · split
    · exact le _ code ..
    exact Nat.zero_le _
  rename_i v e
  exact (Nat.add_le_add (le _ code _ _ _ _) (le v (by omega) _ _ _ _)).trans
    (by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega))

/-- Word operations for one call returning a bit of the tagged simulation.
Stack push/pop are unit-cost, with a complete scan allowed to access the
returned output. Pairing uses the integer square-root word operation. -/
def bitWork (H : Hash.Field s) (x : Word s) :=
  let p := (Hash.params s H).1
  dispatchDecodes s (Hash.choose p.1 s) (Hash.choose p.2 s+1) x +
    128*(1 + Nat.clog 2 s + s + 2*s)

def bitCap (s : ℕ) := s*(s+3) + 128*(1 + Nat.clog 2 s + s + 2*s)

theorem bit_bound (hs : 0 < s) (H : Hash.Field s) (x : Word s) :
    bitWork H x ≤ bitCap s := by
  have hp := (decode_fields hs H x).1
  exact Nat.add_le_add ((dispatch_bound ..).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right hp.le 3))) le_rfl

/-- Include the complete target comparison even on early rejection. Each
matrix parity reads s bits. The left half does not run the simulator. -/
def verifyWork (tag : Fin 2) (q : Query s) (w : Witness s) :=
  let H := (Hash.queryParts s q).1
  let a := Hash.witnessParts s w
  let y := Hash.run Machine.universal H a.1
  let one := bitWork H a.1
  (∑ j : Fin (height s), (32*(1+Nat.clog 2 (height s+1)) +
    s * (64 + if j.val < Hash.level H then 0 else one))) +
    (if tag = 1 then 4*s else s * one + satWork y a.2)

def verifyCap (s : ℕ) := height s * (32*(1+Nat.clog 2 (height s+1)) + s*(64+bitCap s)) +
  (4*s+s*bitCap s+(8*s+1+(1+s*(5+s+s))))

theorem sum_cap {f : Fin n → ℕ} {u : ℕ} (h : ∀ i, f i ≤ u) :
    ∑ i, f i ≤ n*u := (sum_le_sum (s := univ) fun i _ => h i).trans (by simp)

theorem verify_bound (hs : 0 < s) (tag : Fin 2) (q : Query s) (w : Witness s) :
    verifyWork tag q w ≤ verifyCap s := by
  unfold verifyWork verifyCap
  dsimp only
  apply Nat.add_le_add
  · apply sum_cap
    intro j
    apply Nat.add_le_add_left
    apply Nat.mul_le_mul_left
    apply Nat.add_le_add_left
    split
    · exact Nat.zero_le _
    exact bit_bound hs _ _
  split
  · omega
  · exact Nat.add_le_add (le_trans (Nat.mul_le_mul_left _ (bit_bound hs _ _))
      (Nat.le_add_left _ _)) (sat_bound ..)

/-- The two calls on a comparison are the proposed and challenge words.
Charging a full literal scan per bit use also covers a nonmemoized display. -/
def halfWork (h : Active b N) (x : Word N) (tag : Fin 2) (u z : Answers b N) :=
  ∑ i : Fin ((index b N)^6),
    (let q := get (position h tag) x i
     (verifyWork tag q (u i) + verifyWork tag q (z i)) * (1+64*stageM b N))

def halfCap (s m : ℕ) := s^6*((verifyCap s + verifyCap s)*(1+64*m))

theorem half_bound (h : Active b N) (x : Word N) (tag : Fin 2) (u z : Answers b N) :
    halfWork h x tag u z ≤ halfCap (index b N) (stageM b N) := by
  have hs : 0 < index b N := lt_of_lt_of_le (by decide) (shape h).1
  apply sum_cap
  intro i
  exact Nat.mul_le_mul_right _ (Nat.add_le_add (verify_bound hs ..) (verify_bound hs ..))

def rowWork (h : Active b N) (x : Word N) (j : Fin (stageM b N+1)) :=
  let row := (splitBits (placement h) x).rows j
  let := (fields (placement h) x).rows j
  letI := has row
  let w : Word (stageW b N) := fun i => decide (Has row i true)
  let z : Word (stageW b N) := fun i => decide (row (i,none))
  halfWork h x (if j = 0 then 1 else 0) (leftBatch w) (leftBatch z) +
    halfWork h x 1 (rightBatch w) (rightBatch z)

/-- Physical scan schedule for both evaluation and selector together.
`units` counts all disjoint physical fields. One mask lookup may recompute
the chosen row's literal indices and scan a quadratic-size image construction.
Charge these even in branches where no row is accessed. -/
def units (p g a m n : ℕ) := p + (g + a*m + (2*m+1)*((m+1)*n))

def scanWork (N p g a m n : ℕ) :=
  let u := units p g a m n
  let fieldPass := 64*(u+1)
  let selectRow := (m+1)*(1+n*(1+2*m))
  let imageWork := (2*n+1)*(2*n+1) + (2*n+1)*(m+1)
  let membership := u+1
  16*fieldPass + (N+1)*(fieldPass + 64*(selectRow + imageWork + membership)) + N*(N+1)

/-- One threshold comparison at 2000 and the two descending findGreatest
scans. Each evaluates two fixed powers, the b-th power, and three binary
ceiling logs. `L` includes every candidate, even when the stage is inactive. -/
def lookupWork (b N : ℕ) :=
  let L := N+2000
  (1 + 2*(N+1)) * (64 + b + 64*(L+2) + L + (height L+1))

def totalWork (b N : ℕ) (x : Word N) :=
  lookupWork b N + N + if h : Active b N then
    let m := stageM b N
    scanWork N (stageP b N) (stageG b N) (stageA b N) m (stageW b N) +
      3 * ∑ j : Fin (m+1), rowWork h x j
    else 0

theorem dimensions (h : Active b N) :
    index b N ≤ N ∧ stageM b N ≤ N ∧ stageP b N ≤ N ∧ stageG b N ≤ N ∧
    stageA b N ≤ N ∧ stageW b N ≤ N ∧
    units (stageP b N) (stageG b N) (stageA b N) (stageM b N) (stageW b N) = N := by
  obtain ⟨_,hm,he⟩ := shape h
  have eq : units (stageP b N) (stageG b N) (stageA b N) (stageM b N) (stageW b N) = N := he
  refine ⟨Nat.findGreatest_le _,Nat.findGreatest_le _,?_,?_,?_,?_,eq⟩ <;> unfold units at eq
  · omega
  · omega
  · have := Nat.le_mul_of_pos_right (stageA b N) hm
    omega
  have h₁ := Nat.le_mul_of_pos_left (stageW b N) (Nat.succ_pos (stageM b N))
  have h₂ := Nat.le_mul_of_pos_left ((stageM b N+1)*stageW b N) (Nat.succ_pos (2*stageM b N))
  apply (h₁.trans h₂).trans
  exact le_trans (Nat.le_add_left ..) (le_trans (Nat.le_add_left ..) eq.le)

theorem cap_mono {t : ℕ} (h : s ≤ t) : verifyCap s ≤ verifyCap t := by
  have a : height s ≤ height t := Nat.add_le_add h (Nat.clog_mono_right _ (by omega))
  have c := Nat.clog_mono_right 2 h
  have e := Nat.clog_mono_right 2 (Nat.add_le_add_right a 1)
  unfold verifyCap bitCap
  gcongr

def workCap (b N : ℕ) :=
  lookupWork b N + N + (scanWork N N N N N N + 3*((N+1)*(halfCap N N + halfCap N N)))

theorem total_bound (b N : ℕ) (x : Word N) : totalWork b N x ≤ workCap b N := by
  unfold totalWork workCap
  apply Nat.add_le_add_left
  split
  · rename_i h
    obtain ⟨hs,hm,hp,hg,ha,hw,_⟩ := dimensions h
    dsimp only
    apply Nat.add_le_add
    · dsimp only [scanWork,units]
      gcongr
    apply Nat.mul_le_mul_left
    have hc : halfCap (index b N) (stageM b N) ≤ halfCap N N := by
      have := cap_mono hs
      unfold halfCap
      gcongr
    apply le_trans _ (Nat.mul_le_mul_right _ (Nat.add_le_add_right hm 1))
    apply sum_cap
    intro i
    unfold rowWork
    exact Nat.add_le_add ((half_bound ..).trans hc) ((half_bound ..).trans hc)
  exact Nat.zero_le _

theorem poly_id : PolyLength (fun n => n) := ⟨1,fun n => by simp [clock]⟩

theorem poly_const (c : ℕ) : PolyLength (fun _ => c) :=
  ⟨c,fun n => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega : 2 ≤ n+2) _)⟩

theorem poly_add {f g : ℕ → ℕ} (hf : PolyLength f) (hg : PolyLength g) :
    PolyLength (fun n => f n + g n) := by
  obtain ⟨i,hi⟩ := hf
  obtain ⟨j,hj⟩ := hg
  refine ⟨max i j + 1,fun n => ?_⟩
  have h₁ := (hi n).trans (Nat.pow_le_pow_right (by omega : 0 < n+2) (le_max_left i j))
  have h₂ := (hj n).trans (Nat.pow_le_pow_right (by omega : 0 < n+2) (le_max_right i j))
  unfold clock; rw [pow_succ]
  nlinarith

theorem poly_mul {f g : ℕ → ℕ} (hf : PolyLength f) (hg : PolyLength g) :
    PolyLength (fun n => f n * g n) := by
  obtain ⟨i,hi⟩ := hf
  obtain ⟨j,hj⟩ := hg
  refine ⟨i+j,fun n => ?_⟩
  unfold clock; rw [pow_add]
  exact Nat.mul_le_mul (hi n) (hj n)

theorem poly_pow {f : ℕ → ℕ} (k : ℕ) (hf : PolyLength f) :
    PolyLength (fun n => f n ^ k) := by
  obtain ⟨i,hi⟩ := hf
  refine ⟨i*k,fun n => ?_⟩
  unfold clock; rw [pow_mul]
  exact Nat.pow_le_pow_left (hi n) _

theorem poly_clog {f : ℕ → ℕ} (hf : PolyLength f) :
    PolyLength (fun n => Nat.clog 2 (f n)) := by
  obtain ⟨e,h⟩ := hf
  exact ⟨e,fun n => (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le).trans (h n)⟩

local infixl:65 " ⊕ₚ " => poly_add
local infixl:70 " ⊗ₚ " => poly_mul

theorem poly_height {f : ℕ → ℕ} (hf : PolyLength f) :
    PolyLength (fun n => height (f n)) :=
  poly_add hf (poly_clog (poly_mul (poly_const 64) (poly_add hf (poly_const 2))))

theorem policy_poly : PolyLength verifyCap := by
  have h := poly_height poly_id
  have one := poly_const 1
  have i := poly_id
  have bit : PolyLength bitCap :=
    i ⊗ₚ (i ⊕ₚ poly_const 3) ⊕ₚ poly_const 128 ⊗ₚ
      (one ⊕ₚ poly_clog i ⊕ₚ i ⊕ₚ poly_const 2 ⊗ₚ i)
  exact h ⊗ₚ (poly_const 32 ⊗ₚ (one ⊕ₚ poly_clog (h ⊕ₚ one)) ⊕ₚ
    i ⊗ₚ (poly_const 64 ⊕ₚ bit)) ⊕ₚ
    (poly_const 4 ⊗ₚ i ⊕ₚ i ⊗ₚ bit ⊕ₚ
      (poly_const 8 ⊗ₚ i ⊕ₚ one ⊕ₚ (one ⊕ₚ i ⊗ₚ (poly_const 5 ⊕ₚ i ⊕ₚ i))))

theorem work_poly (b : ℕ) : PolyLength (workCap b) := by
  have i := poly_id
  have one := poly_const 1
  have two := poly_const 2
  have c := poly_const 64
  have L := i ⊕ₚ poly_const 2000
  have lookup : PolyLength (lookupWork b) :=
    (one ⊕ₚ two ⊗ₚ (i ⊕ₚ one)) ⊗ₚ
      (c ⊕ₚ poly_const b ⊕ₚ c ⊗ₚ (L ⊕ₚ two) ⊕ₚ L ⊕ₚ (poly_height L ⊕ₚ one))
  have u := i ⊕ₚ (i ⊕ₚ i ⊗ₚ i ⊕ₚ (two ⊗ₚ i ⊕ₚ one) ⊗ₚ ((i ⊕ₚ one) ⊗ₚ i))
  have field := c ⊗ₚ (u ⊕ₚ one)
  have sel := (i ⊕ₚ one) ⊗ₚ (one ⊕ₚ i ⊗ₚ (one ⊕ₚ two ⊗ₚ i))
  have img := (two ⊗ₚ i ⊕ₚ one) ⊗ₚ (two ⊗ₚ i ⊕ₚ one) ⊕ₚ (two ⊗ₚ i ⊕ₚ one) ⊗ₚ (i ⊕ₚ one)
  have scan : PolyLength (fun n => scanWork n n n n n n) :=
    poly_const 16 ⊗ₚ field ⊕ₚ (i ⊕ₚ one) ⊗ₚ (field ⊕ₚ c ⊗ₚ (sel ⊕ₚ img ⊕ₚ (u ⊕ₚ one))) ⊕ₚ
      i ⊗ₚ (i ⊕ₚ one)
  have half : PolyLength (fun n => halfCap n n) :=
    poly_pow 6 i ⊗ₚ ((policy_poly ⊕ₚ policy_poly) ⊗ₚ (one ⊕ₚ c ⊗ₚ i))
  exact lookup ⊕ₚ i ⊕ₚ (scan ⊕ₚ poly_const 3 ⊗ₚ ((i ⊕ₚ one) ⊗ₚ (half ⊕ₚ half)))

/-- All threshold computations include rejected candidates. The layout need
not fit in N until after the greatest feasible indices have been selected. -/
def operandCap (b N : ℕ) :=
  let l := N+2000
  let m := l^b + l
  payload l + body l m + 256*(height l+1) + b + m

theorem operand_poly (b : ℕ) : PolyLength (operandCap b) := by
  have l := poly_id ⊕ₚ poly_const 2000
  have m := poly_pow b l ⊕ₚ l
  have h := poly_height l
  have two := poly_const 2
  have one := poly_const 1
  have fields := two ⊗ₚ poly_clog l ⊕ₚ poly_clog (h ⊕ₚ one) ⊕ₚ h ⊗ₚ (two ⊗ₚ l ⊕ₚ one)
  have payloadBound := two ⊗ₚ poly_pow 6 l ⊗ₚ fields
  have bodyBound := poly_const 24 ⊗ₚ poly_pow 2 (m ⊕ₚ one) ⊗ₚ poly_pow 7 l ⊕ₚ m
  change PolyLength (fun n => operandCap b n)
  dsimp only [operandCap]
  simp only [body_eq]
  exact payloadBound ⊕ₚ bodyBound ⊕ₚ poly_const 256 ⊗ₚ (h ⊕ₚ one) ⊕ₚ poly_const b ⊕ₚ m

theorem candidate_bound (b N s m : ℕ) (hs : s ≤ N+2000)
    (hm : m ≤ (N+2000)^b+(N+2000)) :
    payload s + body s m ≤ operandCap b N := by
  have ht : height s ≤ height (N+2000) := Nat.add_le_add hs (Nat.clog_mono_right _ (by omega))
  have hl := Nat.clog_mono_right 2 hs
  have hk := Nat.clog_mono_right 2 (Nat.add_le_add_right ht 1)
  have h : payload s + body s m ≤ payload (N+2000) + body (N+2000) ((N+2000)^b+(N+2000)) := by
    rw [body_eq,body_eq]
    unfold payload header
    gcongr
  apply h.trans
  dsimp only [operandCap]
  omega

theorem physical_runtime (ε : ℝ) (he : 0 < ε) :
    ∃ b e : ℕ, 2 ≤ b ∧ ∀ N, Exact (family b N) (budgetAt b N) ∧
      (budgetAt b N : ℝ) ≤ (N : ℝ)^(1/2+ε) ∧
      (∀ s ≤ N+2000, base b s ≤ clock e N ∧
        ∀ m ≤ N, payload s + body s m ≤ clock e N) ∧
      ∀ x, totalWork b N x ≤ clock e N ∧
        let mask := univ.filter fun i => maskWord b N x i = true
        Certificate (family b N) x mask ∧ mask.card ≤ budgetAt b N+2 := by
  obtain ⟨b,hb,h⟩ := executable_family ε he
  obtain ⟨e,hc⟩ := poly_add (work_poly b) (operand_poly b)
  refine ⟨b,e,hb,fun N => ⟨(h N).1,(h N).2.1,?_,?_⟩⟩
  · intro s hs
    have hu : operandCap b N ≤ clock e N := (Nat.le_add_left ..).trans (hc N)
    exact ⟨(candidate_bound b N s (s^b) hs
      ((Nat.pow_le_pow_left hs _).trans (Nat.le_add_right ..))).trans hu,
      fun m hm => (candidate_bound b N s m hs (by omega)).trans hu⟩
  intro x
  exact ⟨(total_bound b N x).trans ((Nat.le_add_right ..).trans (hc N)),maskWord_spec ..⟩

#print axioms physical_runtime
#print axioms total_bound
#print axioms verify_bound
#print axioms decode_fields
#print axioms parser_bound
end Adjacent.Runtime
