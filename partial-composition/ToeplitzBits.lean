module

public import ToeplitzCode

@[expose] public section
namespace PartialComposition.Isolation.Toeplitz
variable {m : ℕ}

/-- A parity accumulator. Charge one XOR as one Boolean
    instruction and count a separate loop step and memory read. -/
def parity : List Bool → Bool × ℕ
  | [] => (false,1)
  | b::l => let t := parity l; (b ^^ t.1,t.2+3)

lemma steps (l : List Bool) : (parity l).2 = 3*l.length+1 := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [parity,List.length_cons,ih]; omega

def digit (x : ZMod 2) := finTwoEquiv x

lemma addition (x y : ZMod 2) : digit (x+y) = (digit x ^^ digit y) := by
  revert x y; decide

lemma times (x y : ZMod 2) : digit (x*y) = (digit x && digit y) := by
  revert x y; decide

lemma parity_sum (l : List (ZMod 2)) : (parity (l.map digit)).1 = digit l.sum := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [List.map_cons,parity,List.sum_cons,addition,← ih]

/-- One literal-code bit, one diagonal-seed bit and one AND for
    each lane. Control and address computations are charged separately. -/
def lane (x : Word m) (r : Random m) (i : Fin m) :=
  let p := parity (List.ofFn fun j => digit (x j) && digit (r.1 (addr i j)))
  (p.1 ^^ digit (r.2 i),p.2 + 3*m + 2)

lemma lane_eq (x : Word m) (r : Random m) (i : Fin m) :
    lane x r i = (digit (hash x r i),6*m+3) := by
  unfold lane
  apply Prod.ext
  · have e := parity_sum (List.ofFn fun j => x j*r.1 (addr i j))
    rw [List.map_ofFn,Fin.sum_ofFn] at e
    simp only [Function.comp_def,times] at e
    simp only [e,hash,row,addition]
  · simp only [steps,List.length_ofFn]; omega

/-- Collect the m answer bits in little-endian order. -/
def rank (x : Word m) (r : Random m) : ℕ × ℕ :=
  let q := List.ofFn (lane x r)
  let y := fun i : Fin m => ((finTwoEquiv.symm (q.get ⟨i.val,by simp [q]⟩).1).val * 2^i.val)
  ((List.ofFn y).sum,(q.map Prod.snd).sum+m)

lemma rank_eq (x : Word m) (r : Random m) :
    rank x r = ((order m (hash x r)).val,m*(6*m+3)+m) := by
  unfold rank
  apply Prod.ext <;> dsimp only
  · rw [Fin.sum_ofFn]
    let v : Fin m → Fin 2 := hash x r
    change _ = (finFunctionFinEquiv v).val
    rw [finFunctionFinEquiv_apply]
    apply Finset.sum_congr rfl
    intro i _
    simp [lane_eq,digit,v]
    exact congrArg Fin.val (finTwoEquiv.symm_apply_apply (hash x r i))
  · rw [List.map_ofFn,Fin.sum_ofFn]
    simp [lane_eq]

end PartialComposition.Isolation.Toeplitz
