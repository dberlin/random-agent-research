module
public import SequentialChoiceReadBatch

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.SequentialSweep
open BitTime.Addresses.StageSynthesis.IndexConversion.SequentialArithmetic (Path)
open BitTime LocalRead
variable {N n k : ℕ} {l : List ℕ}

private def blocks (f : Fin n → Fin k → ℕ) :=
  (List.ofFn fun i => List.ofFn (f i)).flatten

private theorem block_length (f : Fin n → Fin k → ℕ) : (blocks f).length = n*k := by
  induction n with
  | zero => simp [blocks]
  | succ n ih =>
    rw [blocks,List.ofFn_succ,List.flatten_cons,List.length_append,List.length_ofFn,
      Nat.succ_mul,Nat.add_comm (n*k)]
    exact congrArg (k+·) (ih fun i => f i.succ)

private theorem block_at (f : Fin n → Fin k → ℕ) (i : Fin n) (j : Fin k) :
    (blocks f)[i.val*k+j.val]? = some (f i j) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [blocks,List.ofFn_succ,List.flatten_cons]
    refine Fin.cases ?_ (fun r => ?_) i
    · rw [Fin.val_zero,Nat.zero_mul,Nat.zero_add,List.getElem?_append_left (by simp),
        List.getElem?_eq_getElem (by simp),List.getElem_ofFn]
    · rw [Fin.val_succ,Nat.succ_mul,List.getElem?_append_right (by rw [List.length_ofFn]; omega),
        List.length_ofFn,show r.val*k+k+j.val-k = r.val*k+j.val by omega]
      exact ih (fun a => f a.succ) r

/-- Encoded replies are in expansion order, not physical source order.
    This is the exact field-routing interface to the sequential evaluator. -/
def replies (b : ℕ → Bool) (u w : ℕ) (r : Fin n → Addresses.Parent N) (tail : Fields) : Fields :=
  (List.ofFn fun i => parentFields N u w (readField b (r i).rank (groups N-labels N))
    (readField b (r i).slot w) (fun j => readField b (r i).low[j.val] u)).foldr Fields.add tail

private theorem expand (large : 16 ≤ depth N) (b : ℕ → Bool) (v u w : ℕ)
    (r : Fin n → Addresses.Parent N) (x : Fin n → ℕ) (fit : ∀ i, x i < 2^v) (f : Fields) (o : Track) :
    let T := Systematic.full (Systematic.directory N) (valid large).le
    let ys := blocks fun i j => Addresses.fetch T b u w (r i) (x i) j
    Path batchStep BatchPC.live (ready N (row v (List.ofFn x)) (replies b u w r f) o)
      (n*parentTime N v u w) (ready N [] f ((row (u+1+bits N+w) ys).reverse ++ o)) := by
  induction n generalizing o with
  | zero => rw [Nat.zero_mul]; exact .nil _
  | succ n ih =>
    let T := Systematic.full (Systematic.directory N) (valid large).le
    let head := row (u+1+bits N+w) (List.ofFn fun j => Addresses.fetch T b u w (r 0) (x 0) j)
    have step := parent_run large v u w (x 0) (readField b (r 0).rank (groups N-labels N))
      (readField b (r 0).slot w) (fit 0) (fun j => readField b (r 0).low[j.val] u)
      (row v (List.ofFn fun i : Fin n => x i.succ)) (replies b u w (fun i : Fin n => r i.succ) f) o
    have rest := ih (fun i => r i.succ) (fun i => x i.succ) (fun i => fit i.succ) (head.reverse ++ o)
    dsimp only
    rw [List.ofFn_succ,blocks,List.ofFn_succ,List.flatten_cons,row_append,List.reverse_append,
      List.append_assoc,Nat.succ_mul,Nat.add_comm (n*parentTime N v u w),replies,List.ofFn_succ]
    exact step.trans rest

private theorem block_vector (N t : ℕ) (l : List ℕ) (f : Fin (groups N^l.length) → Group N → ℕ) :
    blocks f = (Vector.ofFn fun z : Fin (groups N ^ (t::l).length) =>
      f (Addresses.indices N t l z).1 (Addresses.indices N t l z).2).toList := by
  apply List.ext_getElem
  · simp only [block_length,Vector.length_toList,List.length_cons,pow_succ]
  · intro j hj h
    have hz : j < groups N ^ (t::l).length := by simpa using h
    let z : Fin (groups N ^ (t::l).length) := ⟨j,hz⟩
    have p := block_at f (Addresses.indices N t l z).1 (Addresses.indices N t l z).2
    rw [← (Addresses.position_indices z).2,List.getElem?_eq_getElem hj] at p
    simp only [Vector.getElem_toList,Vector.getElem_ofFn]
    exact Option.some.inj p

def layerTime (N n v u w : ℕ) := n*parentTime N v u w + (n*groups N*(u+1+bits N+w+1)+2)

/-- All parents and all children of an address layer, in the same order
    as the quotient/remainder observer, with an explicit return pass. -/
theorem layer_run (large : 16 ≤ depth N) (b : ℕ → Bool) (t v u w : ℕ)
    (rs : Vector (Addresses.Parent N) (groups N^l.length)) (x : Vector ℕ (groups N^l.length))
    (fit : ∀ i : Fin (groups N^l.length), x[i.val] < 2^v) (f : Fields) :
    let T := Systematic.full (Systematic.directory N) (valid large).le
    let y := Vector.ofFn fun z : Fin (groups N ^ (t::l).length) =>
      let ij := Addresses.indices N t l z
      Addresses.fetch T b u w rs[ij.1.val] x[ij.1.val] ij.2
    Path batchStep BatchPC.live (ready N (row v x.toList)
      (replies b u w (fun i : Fin (groups N^l.length) => rs[i.val]) f) [])
      (layerTime N (groups N^l.length) v u w)
      (.halt (directoryBits N) (List.replicate (labels N) false) (mask (bits N) 0) f
        (row (u+1+bits N+w) y.toList)) := by
  let r := fun i : Fin (groups N^l.length) => rs[i.val]
  let a := fun i : Fin (groups N^l.length) => x[i.val]
  let T := Systematic.full (Systematic.directory N) (valid large).le
  let ys := blocks fun i j => Addresses.fetch T b u w (r i) (a i) j
  have p := expand large b v u w r a fit f []
  have eq : List.ofFn a = x.toList := by
    apply List.ext_getElem
    · simp
    · intro i _ _; simp [a]
  dsimp only at p
  rw [eq,List.append_nil] at p
  have path := p.trans (batch_finish N f (row (u+1+bits N+w) ys))
  unfold ys at path
  rw [row_size,block_length,block_vector N t l] at path
  exact path

#check layer_run
#print axioms layer_run
end PartialComposition.Secret.Linear.Sweep.SequentialSweep
