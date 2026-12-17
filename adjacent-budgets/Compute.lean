module
public import Density

@[expose] public section
namespace Adjacent.Compute
open Finset Layout Protocol Adjacent.Uniform
variable {p g a m n r N b : ℕ}

structure Fields (x : Input p g a m n r) where
  data : DecidablePred x.data
  gate : DecidablePred x.gate
  bank : ∀ i, DecidablePred (x.bank i)
  rows : ∀ i, DecidablePred (x.rows i)

def fields (e : Coord p g a m n r ≃ Fin N) (x : Word N) : Fields (splitBits e x) where
  data := fun i => inferInstanceAs (Decidable (x (e (.inl i)) = true))
  gate := fun i => inferInstanceAs (Decidable (x (e (.inr (.inl i))) = true))
  bank := fun i j => inferInstanceAs (Decidable (x (e (.inr (.inr (.inl (i,j))))) = true))
  rows := fun i j => inferInstanceAs (Decidable (x (e (.inr (.inr (.inr (i,j))))) = true))

def equivDecision {A B : Prop} (h : A ↔ B) [Decidable A] : Decidable B := decidable_of_iff _ h

def has (row : Row n r) [DecidablePred row] (i : Fin n) (b : Bool) : Decidable (Has row i b) := by
  unfold Has; infer_instance

def full (row : Row n r) [DecidablePred row] : Decidable (Full row) := by
  letI := has row
  unfold Full; infer_instance

def good (row : Row n r) [DecidablePred row] (v : Test n) (dv : ∀ w, DecidablePred (v w)) :
    Decidable (Good v row) := by
  letI := has row
  let word : Word n := fun i => decide (Has row i true)
  let z : Word n := fun i => decide (row (i,none))
  letI := dv word z
  apply equivDecision (A := (∀ i, ∃ b, Has row i b) ∧
    ((∃ i, Has row i false ∧ Has row i true) ∨ v word z))
  rw [← checkRow_iff]
  have hw : word = fun i => @decide (Has row i true) (Classical.propDecidable _) := by
    funext i; unfold word; congr 1
  have hz : z = challenge row := by
    funext i; unfold z challenge; congr 1
  rw [hw,hz]; rfl

variable {x : Input p g a m n r} {V : Family p m n}
abbrev Policy (V : Family p m n) (x : Input p g a m n r) :=
  ∀ j w, DecidablePred (V x.data j w)

def enabled (d : Fields x) : Decidable (Enabled x) := by
  letI := d.gate
  unfold Enabled; infer_instance

def wide (d : Fields x) : Decidable (Wide x) := by
  letI := d.rows
  letI := fun j => full (x.rows j)
  unfold Wide; infer_instance

def funded (d : Fields x) : Decidable (Funded x) := by
  letI := d.bank
  unfold Funded; infer_instance

def pass (d : Fields x) (v : Policy V x) : Decidable (Pass V x) := by
  letI := enabled d
  letI := wide d
  letI := funded d
  letI := d.rows
  letI := fun j => good (x.rows j) (V x.data j) (v j)
  unfold Pass; infer_instance

def even (d : Fields x) : Decidable (parity x.data) := by
  letI := d.data
  apply equivDecision (A := (univ.filter x.data).card % 2 = 0)
  unfold parity
  apply iff_of_eq
  congr 4

def evaluate (d : Fields x) (v : Policy V x) : Bool :=
  letI := pass d v
  letI := even d
  decide (parity x.data ↔ Pass V x)

theorem eval_spec (d : Fields x) (v : Policy V x) : evaluate d v = true ↔ eval V x := by
  let := pass d v
  let := even d
  unfold evaluate; exact decide_eq_true_iff

def first (P : Fin n → Prop) [DecidablePred P] [NeZero n] :=
  if h : (univ.filter P).Nonempty then (univ.filter P).min' h else default

theorem first_eq (P : Fin n → Prop) [D : DecidablePred P] [NeZero n] : first P = scan P := by
  have h : D = fun i => Classical.propDecidable (P i) := Subsingleton.elim _ _
  rw [h]; rfl

variable [NeZero r]

def one (row : Row n r) [DecidablePred row] (i : Fin n) (b : Bool) :=
  lit i b (first fun j => row (lit i b j))

def both (row : Row n r) [DecidablePred row] :=
  univ.image fun u : Fin n × Bool => one row u.1 u.2

theorem both_eq (row : Row n r) [DecidablePred row] : both row = bothLits row := by
  simp only [both,bothLits,one,oneLit,first_eq]

variable [NeZero n]

def holes (row : Row n r) [DecidablePred row] : Finset (Slot n r) :=
  letI := has row
  let i := first (fun i => ¬∀ b, Has row i b)
  univ.image (lit i (decide (Has row i false)))

omit [NeZero r] in
theorem holes_eq (row : Row n r) [DecidablePred row] : holes row = missing row := by
  simp only [holes,missing,first_eq]
  congr 3
  rw [first_eq]

def doubledMask (row : Row n r) [DecidablePred row] :=
  insert (one row 0 true) (univ.image (fun i => one row i false))

theorem doubled_eq (row : Row n r) [DecidablePred row] (j : Fin (m+1)) :
    doubledMask row = wordMask row (fun _ => false) (j ∈ (univ : Finset (Fin (m+1)))) := by
  simp only [doubledMask,wordMask,one,oneLit,first_eq,mem_univ,ite_true,Bool.not_false]

variable [NeZero g] [NeZero a]

def reject (d : Fields x) (v : Policy V x) : Mask p g a m n r :=
  letI := d.rows
  letI := fun j => good (x.rows j) (V x.data j) (v j)
  let j := first fun j => ¬Good (V x.data j) (x.rows j)
  ⟨univ,∅,fun _ => ∅,fun i => if i = j then univ else ∅⟩

omit [NeZero r] [NeZero n] [NeZero g] [NeZero a] in
theorem reject_eq (d : Fields x) (v : Policy V x) : reject d v = failedRow V x := by
  simp only [reject,first_eq,failedRow,checkRow_iff]

def narrow (d : Fields x) : Mask p g a m n r :=
  letI := d.gate
  letI := d.rows
  letI := fun j => full (x.rows j)
  let j := first (fun j => ¬Full (x.rows j))
  ⟨univ,{first x.gate},fun _ => ∅,fun l =>
    (both (x.rows l) ∪ univ.image (fun i : Fin n => ((i,none) : Slot n r))) ∪
    (if l = j then holes (x.rows j) else ∅)⟩

omit [NeZero a] in
theorem narrow_eq (d : Fields x) : narrow d = overrideMask x := by
  simp only [narrow,overrideMask,first_eq,both_eq,holes_eq,freeze]

def broke (d : Fields x) : Mask p g a m n r :=
  letI := d.rows
  letI := d.bank
  let i := first (fun i => ¬∃ k, x.bank i k)
  ⟨univ,∅,fun t => if t = i then univ else ∅,fun j => both (x.rows j)⟩

omit [NeZero n] [NeZero g] in
theorem broke_eq (d : Fields x) : broke d = failedBank x := by
  simp only [broke,failedBank,first_eq,both_eq]

def flush (d : Fields x) : Mask p g a m n r :=
  letI := d.rows
  letI := d.gate
  letI := d.bank
  ⟨univ,{first x.gate},fun i => {first (x.bank i)},fun j => doubledMask (x.rows j)⟩

omit [NeZero a] in
theorem flush_eq (d : Fields x) : flush d = put x univ (fun _ _ => false) := by
  simp only [flush,put,first_eq]
  congr 1
  funext j
  let := d.rows
  exact doubled_eq _ j

def write (d : Fields x) (v : Policy V x) : Mask p g a m n r :=
  letI := enabled d
  letI := wide d
  letI := funded d
  letI := d.rows
  letI := fun j => good (x.rows j) (V x.data j) (v j)
  if ¬Enabled x then ⟨univ,univ,fun _ => ∅,fun _ => ∅⟩
  else if ¬∀ j, Good (V x.data j) (x.rows j) then reject d v
  else if ¬Wide x then narrow d
  else if ¬Funded x then broke d
  else flush d

theorem write_eq (d : Fields x) (v : Policy V x) : write d v = bypassSelector V x := by
  simp only [write,bypassSelector,writeMask,reject_eq,narrow_eq,broke_eq,flush_eq]
  split_ifs <;> first | rfl | simp_all [checkRow_iff]

def output (e : Coord p g a m n r ≃ Fin N) (u : Mask p g a m n r) :=
  letI : DecidablePred (pinned u) := fun c => by
    rcases c with i|i|⟨i,j⟩|⟨i,j⟩ <;> unfold pinned <;> infer_instance
  univ.filter (fun i => pinned u (e.symm i))

omit [NeZero r] [NeZero n] [NeZero g] [NeZero a] in
theorem output_eq (e : Coord p g a m n r ≃ Fin N) (u : Mask p g a m n r) :
    output e u = joinMask e u := by
  unfold output joinMask
  congr 1

end Adjacent.Compute

namespace Adjacent.Compute
open Finset Layout Protocol Adjacent.Uniform
variable {b N s : ℕ}

/-- Postfix formulas: 00 and, 01 or, 10 not, 11 followed by a zero-terminated
unary variable index. The initial unary number declares the witness length. -/
def unary : List Bool → ℕ → Option (ℕ × List Bool)
  | [],_ => none
  | false :: xs,k => some (k,xs)
  | true :: xs,k => unary xs (k+1)

def evalPostfix (assignment : List Bool) : ℕ → List Bool → List Bool → Bool
  | _,[],[v] => v
  | t+1,false :: op :: xs,a :: b :: st =>
    evalPostfix assignment t xs ((if op then a || b else a && b) :: st)
  | t+1,true :: false :: xs,a :: st => evalPostfix assignment t xs ((!a) :: st)
  | t+1,true :: true :: xs,st =>
    match unary xs 0 with
    | none => false
    | some (i,ys) =>
      match assignment[i]? with
      | none => false
      | some a => evalPostfix assignment t ys (a :: st)
  | _,_,_ => false

def satCheck (s : ℕ) (y w : Word s) : Bool :=
  let formula := (((List.ofFn y).reverse.dropWhile (!·)).drop 1).reverse
  match unary formula 0 with
  | none => false
  | some (k,xs) =>
    let z := List.ofFn w
    ((z.drop k).all (!·)) && evalPostfix (z.take k) s xs []

def accept : Hash.Accept := fun s y w => satCheck s y w = true

abbrev policy : Verifiers := Hash.questions Machine.universal accept
abbrev search := source policy 0
abbrev inversion := source policy 1

def verify (s : ℕ) (tag : Fin 2) (q : Query s) (w : Witness s) :
    Decidable (policy s tag q w) := by
  unfold policy Hash.questions accept
  dsimp only
  split <;> infer_instance

def question (h : Active b N) (x : Word N) (tag : Fin 2) (j : Fin ((index b N)^6))
    (w : Witness (index b N)) : Decidable (source policy tag _ _ (splitBits (placement h) x).data j w) :=
  letI := verify _ tag (get (position h tag) x j) w
  equivDecision (source_iff policy h tag x j w).symm

def slotPolicy {q t m : ℕ} {A B : Qs q t} (a : ∀ i, DecidablePred (A i))
    (b : ∀ i, DecidablePred (B i)) (j : Fin (m+1)) (u z : Word (q*t+q*t)) :
    Decidable (rowTest (if j = 0 then B else A) B u z) := by
  letI := a
  letI := b
  unfold rowTest compareSlots
  split <;> infer_instance

@[instance_reducible] def decidePolicy (h : Active b N) (x : Word N) :
    Policy (test search inversion b N) (splitBits (placement h) x) :=
  slotPolicy (question h x 0) (question h x 1)

instance activeDec (b N : ℕ) : Decidable (Active b N) := by unfold Active; infer_instance

def family (b N : ℕ) (x : Word N) :=
  if h : Active b N then evaluate (fields (placement h) x) (decidePolicy h x) else false

def select (b N : ℕ) (x : Word N) : Finset (Fin N) :=
  if h : Active b N then
    letI : NeZero (stageM b N) := (nz h).1
    letI : NeZero (stageG b N) := (nz h).2.1
    letI : NeZero (stageA b N) := (nz h).2.2.1
    letI : NeZero (stageW b N) := (nz h).2.2.2
    output (placement h) (write (n := stageW b N) (fields (placement h) x) (decidePolicy h x))
  else ∅

def budgetAt (b N : ℕ) := if Active b N then stageP b N + stageG b N else 0

theorem physical_eq {p g a m n r : ℕ} (e : Coord p g a m n r ≃ Fin N)
    (v : Family p m n) (x : Word N) (d : Policy v (splitBits e x)) :
    evaluate (fields e x) d = physical e v x := by
  classical
  rw [Bool.eq_iff_iff,eval_spec,physical,decide_eq_true_iff]

theorem family_spec (b N : ℕ) : family b N = fn search inversion b N := by
  funext x
  unfold family fn
  split_ifs with h
  · exact physical_eq (placement h) (test search inversion b N) x (decidePolicy h x)
  · rfl

theorem select_spec (b N : ℕ) : select b N = allBypass search inversion b N := by
  funext x
  unfold select allBypass
  split_ifs with h
  · rw [output_eq]
    obtain ⟨hm,hg,ha,hw⟩ := nz h
    exact congrArg (joinMask (placement h))
      (write_eq (n := stageW b N) (fields (placement h) x) (decidePolicy h x))
  · rfl

theorem executable_family (ε : ℝ) (he : 0 < ε) :
    ∃ b : ℕ, 2 ≤ b ∧ ∀ N, Exact (family b N) (budgetAt b N) ∧
      (budgetAt b N : ℝ) ≤ (N : ℝ)^(1/2+ε) ∧ Handles (family b N) (budgetAt b N) (select b N) := by
  obtain ⟨b,hb,H⟩ := main_construction search inversion ε he
  refine ⟨b,hb,fun N => ?_⟩
  have k : budgetAt b N = K b N := by unfold budgetAt K; congr 1
  rw [family_spec,select_spec,k]
  exact H N

/-- Return the physical indicator word; compute the mask just once. -/
def maskWord (b N : ℕ) (x : Word N) : Word N :=
  let mask := select b N x
  fun i => decide (i ∈ mask)

theorem maskWord_spec (b N : ℕ) (x : Word N) :
    let mask := univ.filter fun i => maskWord b N x i = true
    Certificate (family b N) x mask ∧ mask.card ≤ budgetAt b N+2 := by
  have eq : (univ.filter fun i => maskWord b N x i = true) = select b N x := by
    ext; simp [maskWord]
  dsimp only
  rw [eq,family_spec,select_spec]
  have k : budgetAt b N = K b N := by unfold budgetAt K; congr 1
  rw [k]
  exact (all_lengths search inversion b N).2 x

#print axioms maskWord_spec
#print axioms executable_family
#print axioms eval_spec
#print axioms write_eq
end Adjacent.Compute
