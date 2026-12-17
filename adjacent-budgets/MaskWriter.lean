module
public import Scan

@[expose] public section
namespace Adjacent.MaskWriter
open Finset Layout Protocol Adjacent.Uniform Machine Adjacent.Runtime

section Rows
variable {p g a m n r : ℕ} {x : Input p g a m n r} {V : Family p m n}
variable [NeZero r] [NeZero n] [NeZero g] [NeZero a]

/-- Select the first physical one in each indicated literal. A bypass adds
only the opposite literal at position zero. -/
def stamp (f : Compute.Fields x) (skip : Finset (Fin (m+1))) (w : Fin (m+1) → Word n) :
    Mask p g a m n r :=
  letI := f.gate
  letI := f.bank
  letI := f.rows
  ⟨univ,{Compute.first x.gate},fun i => {Compute.first (x.bank i)},fun j =>
    let t := univ.image (fun i => Compute.one (x.rows j) i (w j i))
    if j ∈ skip then insert (Compute.one (x.rows j) 0 (!(w j 0))) t else t⟩

omit [NeZero a] in
theorem stamp_eq (f : Compute.Fields x) (skip : Finset (Fin (m+1))) (w : Fin (m+1) → Word n) :
    stamp f skip w = put x skip w := by
  simp only [stamp,put,wordMask,oneLit,Compute.one,Compute.first_eq]
  congr 1
  funext j
  split_ifs <;> rfl

/-- Do not invoke a finder on an exceptional input. All exceptional masks
and the actual displayed-word test are the executable ones from Compute. -/
def route (f : Compute.Fields x) (v : Compute.Policy V x) (finish : Unit → Mask p g a m n r) :
    Mask p g a m n r :=
  letI := Compute.enabled f
  letI := Compute.wide f
  letI := Compute.funded f
  letI := f.rows
  letI := fun j => Compute.good (x.rows j) (V x.data j) (v j)
  if ¬Enabled x then ⟨univ,univ,fun _ => ∅,fun _ => ∅⟩
  else if ¬∀ j, Good (V x.data j) (x.rows j) then Compute.reject f v
  else if ¬Wide x then Compute.narrow f
  else if ¬Funded x then Compute.broke f
  else finish ()

theorem route_eq (f : Compute.Fields x) (v : Compute.Policy V x)
    (skip : Finset (Fin (m+1))) (w : Fin (m+1) → Word n) :
    route f v (fun _ => stamp f skip w) = writeMask V x skip w := by
  simp only [route,writeMask,Compute.reject_eq,Compute.narrow_eq,Compute.broke_eq,stamp_eq]
  split_ifs <;> first | rfl | simp_all [checkRow_iff]
end Rows

variable {coins work : ℕ → ℕ} {b N e s : ℕ}

/-- Materialize the question and the answer once per slot, not once per
physical row or output coordinate. -/
def cache (w : Word s) : Word s :=
  let bits := Vector.ofFn w
  fun i => bits[i.val]

theorem cache_eq (w : Word s) : cache w = w := by
  funext i
  simp only [cache,Vector.getElem_ofFn]

def table (F : Finder coins) (h : Active b N) (tag : Fin 2) (u : Samples (physicalCoins b coins) N) :
    Answers b N :=
  let words := Vector.ofFn fun j => cache (F _ tag (cache (get (position h tag) u.1 j)) u.2)
  fun j => words[j.val]

theorem table_eq (F : Finder coins) (h : Active b N) (tag : Fin 2)
    (u : Samples (physicalCoins b coins) N) :
    table F h tag u = fun j => F _ tag (get (position h tag) u.1 j) u.2 := by
  funext j
  simp only [table,Vector.getElem_ofFn,cache_eq]

def writeFinder (F : Finder coins) (b d : ℕ) : Selector (physicalCoins b coins) := fun N u =>
  if h : Active b N then
    letI : NeZero (stageM b N) := (nz h).1
    letI : NeZero (stageG b N) := (nz h).2.1
    letI : NeZero (stageA b N) := (nz h).2.2.1
    letI : NeZero (stageW b N) := (nz h).2.2.2
    let f := Compute.fields (placement h) u.1
    Compute.output (placement h) (route (n := stageW b N) f (Compute.decidePolicy h u.1) fun _ =>
      let search : Answers b N := if d = 0 then table F h 0 u else fun _ _ => false
      let inv := table F h 1 u
      stamp f (if d = 0 then ∅ else univ.erase 0) (fun j => pack (if j = 0 then inv else search) inv))
  else ∅

theorem write_spec (F : Finder coins) (b d N : ℕ) (u : Samples (physicalCoins b coins) N) :
    writeFinder F b d N u = Protocol.write Compute.search Compute.inversion d (compose F b d) N u := by
  by_cases h : Active b N
  · obtain ⟨hm,hg,ha,hw⟩ := nz h
    simp only [writeFinder,Protocol.write,Compute.output_eq,table_eq,compose,dite_eq_left h,writeBatches]
    apply congrArg (joinMask (placement h))
    exact route_eq (n := stageW b N) (Compute.fields (placement h) u.1) (Compute.decidePolicy h u.1) _ _
  simp only [writeFinder,Protocol.write,dite_eq_right h]

/-- Prefix view of one physical clock tape, shared by both batches. -/
def selector (F : Finder coins) (b d e : ℕ) : Selector (clock e) := fun N u =>
  writeFinder F b d N (u.1,front _ (tapeOf u.2))

theorem selector_spec (F : Finder coins) (b d e N : ℕ) (u : Samples (clock e) N) :
    selector F b d e N u = Protocol.write Compute.search Compute.inversion d (compose F b d) N
      (u.1,front _ (tapeOf u.2)) := write_spec ..

/-- Charge the supplied finder schedule at the *actual* query and shared tape.
The per-slot overhead reserves a complete query gather, tape scan and witness
write. Even for a bit-at-a-time implementation allow a fresh run per bit. -/
abbrev Charge (coins : ℕ → ℕ) := ∀ s, Fin 2 → Query s → Word (coins s) → ℕ

def slotCost (s tape steps : ℕ) :=
  64*(1+header s+tape+2*s) + (1+2*s)*steps

def batchWork (cost : Charge coins) (h : Active b N) (tag : Fin 2)
    (u : Samples (physicalCoins b coins) N) :=
  ∑ j : Fin ((index b N)^6), slotCost (index b N) (coins (index b N))
    (cost _ tag (get (position h tag) u.1 j) u.2)

/-- The physical schedule already includes literal scans, image construction,
row verification and output filtering. Per output address also allow a full
skip-set scan and row-word indexing. Reserve both requested batches even
when an exceptional branch returns early. -/
def extra (N : ℕ) := 64*(N+1)*(N+1)

def schedule (cost : Charge coins) (b d N : ℕ) (u : Samples (physicalCoins b coins) N) :=
  totalWork b N u.1 + extra N + if h : Active b N then
    (if d = 0 then batchWork cost h 0 u else 0) + batchWork cost h 1 u
  else 0

def bound (coins work : ℕ → ℕ) (b N : ℕ) :=
  let s := index b N
  coins s + operandCap b N + (workCap b N + extra N + 2*(s^6 * slotCost s (coins s) (work s)))

theorem tape_le (coins work : ℕ → ℕ) (b N : ℕ) : physicalCoins b coins N ≤ bound coins work b N :=
  (Nat.le_add_right ..).trans (Nat.le_add_right ..)

theorem schedule_le (cost : Charge coins) (hc : ∀ s t q r, cost s t q r ≤ work s)
    (b d N : ℕ) (u : Samples (physicalCoins b coins) N) :
    schedule cost b d N u ≤ bound coins work b N := by
  unfold schedule bound
  dsimp only
  apply le_trans _ (Nat.le_add_left ..)
  apply Nat.add_le_add (Nat.add_le_add_right (total_bound ..) _)
  split
  · rename_i h
    have batch (t : Fin 2) : batchWork cost h t u ≤
        (index b N)^6 * slotCost (index b N) (coins (index b N)) (work (index b N)) := by
      apply sum_cap
      intro j
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (hc ..)) _
    rw [two_mul]
    apply Nat.add_le_add _ (batch 1)
    split
    · exact batch 0
    exact Nat.zero_le _
  exact Nat.zero_le _

theorem at_index {f : ℕ → ℕ} (hf : PolyLength f) (b : ℕ) :
    PolyLength (fun N => f (index b N)) := by
  obtain ⟨i,hi⟩ := hf
  exact ⟨i,fun N => (hi _).trans (Nat.pow_le_pow_left (Nat.add_le_add_right
    (show index b N ≤ N from Nat.findGreatest_le _) 2) _)⟩

local infixl:65 " ⊕ₚ " => poly_add
local infixl:70 " ⊗ₚ " => poly_mul

theorem poly (hc : PolyLength coins) (hw : PolyLength work) (b : ℕ) :
    PolyLength (bound coins work b) := by
  have one := poly_const 1
  have two := poly_const 2
  have c := poly_const 64
  have i := poly_id
  have h := poly_height i
  have hdr : PolyLength header := two ⊗ₚ poly_clog i ⊕ₚ poly_clog (h ⊕ₚ one) ⊕ₚ
    h ⊗ₚ (two ⊗ₚ i ⊕ₚ one)
  have job : PolyLength (fun s => slotCost s (coins s) (work s)) :=
    c ⊗ₚ (one ⊕ₚ hdr ⊕ₚ hc ⊕ₚ two ⊗ₚ i) ⊕ₚ (one ⊕ₚ two ⊗ₚ i) ⊗ₚ hw
  have overhead : PolyLength extra := c ⊗ₚ (i ⊕ₚ one) ⊗ₚ (i ⊕ₚ one)
  exact at_index hc b ⊕ₚ operand_poly b ⊕ₚ (work_poly b ⊕ₚ overhead ⊕ₚ
    two ⊗ₚ at_index (poly_pow 6 i ⊗ₚ job) b)

/-- The unused suffix contributes the same factor on both sides, so there is
no exponent loss, including at lengths with zero finder coins. -/
theorem pad {k t c : ℕ} (h : k ≤ t) (P : Word N × Word k → Prop)
    (good : NotSmall N c P) :
    NotSmall N c (fun u : Word N × Word t => P (u.1,front k (tapeOf u.2))) := by
  let E : Word N × Word t ≃ (Word N × Word k) × Word (t-k) :=
    ((Equiv.refl _).prodCongr (External.prefixEquiv h)).trans (Equiv.prodAssoc _ _ _).symm
  have eq : (fun u : Word N × Word t => P (u.1,front k (tapeOf u.2))) = fun u => P (E u).1 := by
    funext u
    rw [← External.prefix_eq h]
    rfl
  rw [eq,NotSmall,Hash.sampled_first,Fintype.card_congr E,Fintype.card_prod,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ good

theorem transfer (F : Finder coins) (kind : Frequency) (b d e : ℕ)
    (hc : ∀ N, physicalCoins b coins N ≤ clock e N)
    (good : Noticeable kind (CertWin Compute.search Compute.inversion b d
      (Protocol.write Compute.search Compute.inversion d (compose F b d)))) :
    Noticeable kind (CertWin Compute.search Compute.inversion b d (selector F b d e)) := by
  obtain ⟨c,hc'⟩ := good
  refine ⟨c,Frequency.transfer hc' (Filter.Eventually.of_forall fun N win => ?_)⟩
  have padded := pad (hc N) _ win
  unfold CertWin
  simpa only [CertWin,selector_spec] using padded

theorem success (F : Finder coins) (kind : Frequency) (hb : 0 < b) (d : ℕ)
    (hc : ∀ N, bound coins work b N ≤ clock e N)
    (good : kind.lengths (accurate Compute.policy F d)) :
    Noticeable kind (CertWin Compute.search Compute.inversion b d (selector F b d e)) :=
  transfer F kind b d e (fun N => (tape_le coins work b N).trans (hc N))
    (questions_to_selector Compute.policy kind hb d F good)

/-- One clock works for all finders with the supplied interface and per-call
budget. The schedule estimate is universal in the charges, not a claim that
an arbitrary function of type `Finder` runs in polynomial time. The clock
does not depend on the success frequency, the input, or the random tape. -/
theorem clocked (hcoins : PolyLength coins) (hwork : PolyLength work) (hb : 0 < b) :
    ∃ e, (∀ N, bound coins work b N ≤ clock e N) ∧
      (∀ N, physicalCoins b coins N ≤ clock e N ∧ operandCap b N ≤ clock e N) ∧
      (∀ cost : Charge coins, (∀ s t q r, cost s t q r ≤ work s) →
        ∀ d N (u : Samples (clock e) N),
          schedule cost b d N (u.1,front _ (tapeOf u.2)) ≤ clock e N) ∧
      ∀ (F : Finder coins) (kind : Frequency) (d : ℕ), kind.lengths (accurate Compute.policy F d) →
        Noticeable kind (CertWin Compute.search Compute.inversion b d (selector F b d e)) := by
  obtain ⟨e,he⟩ := poly hcoins hwork b
  refine ⟨e,he,fun N => ⟨(tape_le ..).trans (he N),?_⟩,?_,fun F kind d => success F kind hb d he⟩
  · exact ((Nat.le_add_left ..).trans (Nat.le_add_right ..)).trans (he N)
  exact fun cost hc d N u => (schedule_le cost hc b d N _).trans (he N)

#print axioms clocked
#print axioms write_spec
#print axioms selector_spec
#print axioms schedule_le
#print axioms poly
#print axioms transfer
#print axioms success
end Adjacent.MaskWriter
