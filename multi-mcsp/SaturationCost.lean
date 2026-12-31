module

public import SaturationLookup

@[expose] public section
noncomputable section
namespace Multi.OrderedFamily.Saturation
open Finset Classical Lookup Clone

local instance (priority := high) tableEq (D : Type) : DecidableEq (Table D) :=
  inferInstanceAs (DecidableEq (Bool → Finset D → Prop))

variable {D : Type} [Fintype D] {m n k : ℕ}

private theorem asFits {X : Type} {f : Table X} {s : ℕ} (h : Cost f s) : Fits {f} s := by
  obtain ⟨l,p,b,ok⟩ := h
  exact ⟨l,p,b,fun _ mem => (mem_singleton.mp mem).symm ▸ ok⟩

def endpointCost (n d : ℕ) := 17 + 2*n*(d + 2*Nat.clog 2 n + 6)

theorem edge_cost (S : Fin n → Finset D) (desc : Descriptor m n)
    (table : Fits (univ.image (pins (D := D) desc)) k) :
    Cost (edgePart S desc) (endpointCost n (Fintype.card D) + k) := by
  have dec : Cost (decoder S) (endpointCost n (Fintype.card D)) := by
    have joint := Clone.selector single (fun t : Bool × Fin n => S t.2) ∅
      (fun _ => (univ : Finset Unit)) (fun _ => ∅) (binaryTag n)
    dsimp only at joint
    unfold decoder
    convert joint using 1
    simp [Addr,endpointCost]
    ring
  obtain ⟨p,hp,np,all⟩ := table
  have inputs (i : Socket D n) : Has p.toFinset (fun b R => i ∈ route desc b R) := by
    have eq : (fun b R => i ∈ route desc b R) = wire desc i := by
      funext b R; exact propext (mem_route desc b R i)
    rw [eq]
    rcases i with t|(_|z)
    · exact .inl (.inr ⟨_,rfl⟩)
    · exact all _ (mem_image_of_mem (pins desc) (mem_univ none))
    · exact all _ (mem_image_of_mem (pins desc) (mem_univ (some z)))
  obtain ⟨l,hl,len,out,_⟩ := substitute (route desc) hp inputs (asFits dec)
  rw [decode]
  exact ⟨l,hl,len.trans (Nat.add_le_add_left np _),out⟩

private def empty : Edges Empty Empty where
  left := id
  right := id
  diff := fun i => nomatch i
  unique := fun i => nomatch i

private def spread (R : Finset (Input D m)) : Finset (Pins D (Addr m) Empty) :=
  univ.filter fun i => match i with
    | .inl x => Sum.inl x ∈ R
    | .inr (.inl j) => Sum.inr j ∈ R
    | .inr (.inr _) => False

def auxPart (A : Finset (Finset D)) (pos : Finset D → Fin m) : Table (Input D m) :=
  fun b R => ∃ a ∈ A, hit (pos a) b R ∧ mono a b (dataRow R)

def auxiliaryCost (m d A : ℕ) := 5 + A * (2 * Nat.clog 2 m + d + 12)

/-- Header-only instance of the clone selector, using no clone inputs.
    The gates for the empty disjunction and conjunctions remain charged. -/
theorem aux_cost (A : Finset (Finset D)) (pos : Finset D → Fin m) :
    Cost (auxPart A pos) (auxiliaryCost m (Fintype.card D) A.card) := by
  let S := fun _ : Empty × Empty => (∅ : Finset D)
  let ids := fun a => binaryTag m (pos a)
  let z := fun _ : Empty => (∅ : Finset Empty)
  let f := selected empty S A (fun _ => ∅) ids z
  have price : Cost f (auxiliaryCost m (Fintype.card D) A.card) := by
    simpa [f,auxiliaryCost,Addr] using Clone.selector empty S A (fun _ => ∅) ids z
  have inputs (i : Pins D (Addr m) Empty) : Has (∅ : Finset (Table (Input D m)))
      (fun _ R => i ∈ spread R) := by
    rcases i with x | (j | (t | t))
    · exact .inl (.inr ⟨Sum.inl x,by funext b R; simp [spread,mono]⟩)
    · exact .inl (.inr ⟨Sum.inr j,by funext b R; simp [spread,mono]⟩)
    · exact t.elim
    · exact t.elim
  obtain ⟨l,hl,len,out,_⟩ := substitute (fun _ R => spread R) Program.nil inputs (asFits price)
  have eq : auxPart A pos = fun b R => f b (spread R) := by
    funext b R
    apply propext
    unfold f
    have read := Clone.lookup empty S A (fun _ => ∅) ids z b (spread R)
    dsimp only at read
    rw [read]
    simp [auxPart,hit,matchBits,spread,header,ids,dataRow]
  rw [eq]
  exact ⟨l,hl,by simpa using len,out⟩

def overhead (m n d A : ℕ) := endpointCost n d + auxiliaryCost m d A + 1

theorem combine (S : Fin n → Finset D) (desc : Descriptor m n)
    (A : Finset (Finset D)) (pos : Finset D → Fin m)
    (table : Fits (univ.image (pins (D := D) desc)) k) :
    Fits {either (edgePart S desc) (auxPart A pos)} (k + overhead m n (Fintype.card D) A.card) := by
  obtain ⟨p,hp,np,left⟩ := edge_cost S desc table
  obtain ⟨q,hq,nq,right⟩ := aux_cost A pos
  apply asFits
  exact ⟨_ :: (p ++ q),.cons (concatenate hp hq)
    (.disj (left.mono (by simp)) (right.mono (by simp))),by
      rw [List.length_cons,List.length_append]; unfold overhead; omega,.inr (by simp)⟩

end Multi.OrderedFamily.Saturation
