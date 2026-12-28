module
public import CircuitPredicates

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.CircuitPrint
open BitTime
variable {N n m : ℕ}

/- Self-delimiting code, given the original input arity: a layer starts
   with one, its AND/OR tag and its unary row count terminated by zero.
   Its previous width is already known. Every matrix entry is present,
   row-major, including nonedges. A zero instead of a layer introduces
   the two unary port indices in false, true order. -/

def numeral (n : ℕ) (tail : List Bool) := List.replicate n true ++ false::tail

def payload : {n : ℕ} → Dense n → List Bool
  | _, .ports x y => false :: numeral x.val (numeral y.val [])
  | n, @Dense.layer _ m tag matrix rest =>
    let body := (List.ofFn fun j : Fin m => List.ofFn fun i : Fin n => matrix[j.val][i.val]).flatten
    true :: tag :: numeral m (body ++ payload rest)

/-- Tail loops on ordinary down-counters. Prepending the last bit first
    needs no addressing into the output and no copying of the suffix. -/
def emitRow (f : ℕ → Bool) : ℕ → List Bool → List Bool
  | 0, out => out
  | n+1, out => emitRow f n (f n :: out)

def emitBlock (n : ℕ) (f : ℕ → ℕ → Bool) : ℕ → List Bool → List Bool
  | 0, out => out
  | m+1, out => emitBlock n f m (emitRow (f m) n out)

def emitLayer (tag : Bool) (m n : ℕ) (f : ℕ → ℕ → Bool) (out : List Bool) :=
  true :: tag :: emitRow (fun _ => true) m (false :: emitBlock n f m out)

private theorem row_eq (f : ℕ → Bool) (n : ℕ) (out : List Bool) :
    emitRow f n out = (List.ofFn fun i : Fin n => f i.val) ++ out := by
  induction n generalizing out with
  | zero => rfl
  | succ n ih => rw [emitRow,ih,List.ofFn_succ',List.concat_eq_append,List.append_assoc]; rfl

private theorem block_eq (f : ℕ → ℕ → Bool) (m n : ℕ) (out : List Bool) :
    emitBlock n f m out =
      (List.ofFn fun j : Fin m => List.ofFn fun i : Fin n => f j.val i.val).flatten ++ out := by
  induction m generalizing out with
  | zero => rfl
  | succ m ih =>
    rw [emitBlock,ih,row_eq,List.ofFn_succ',List.concat_eq_append,List.flatten_append,List.append_assoc]
    simp

theorem emit_eq (tag : Bool) (f : ℕ → ℕ → Bool) (matrix : Vector (Vector Bool n) m) (rest : Dense m)
    (h : ∀ (j : Fin m) (i : Fin n), f j.val i.val = matrix[j.val][i.val]) :
    emitLayer tag m n f (payload rest) = payload (.layer tag matrix rest) := by
  have ones : (List.ofFn fun _ : Fin m => true) = List.replicate m true := by
    apply List.ext_getElem <;> simp
  simp only [emitLayer,payload,numeral,row_eq,ones,block_eq,h]

structure Data where
  a : ℕ
  k : ℕ
  m : ℕ
  columns : List ℕ

structure State where
  arity : ℕ
  degree : ℕ
  slot : ℕ
  code : List Bool

/-- Start at the output ports and prepend stages in chronological order.
    The three scalars represent I, log₂ d and log₂ θ. The only powers are
    single-one shifts. The slot count is that of the previous stage. -/
def advance (p : Data) (s : State) (t : ℕ) : State :=
  let b := 2*(t+12)
  let q := 2^b
  let slots := 2^s.slot
  let n := slots*(p.k*q)
  let low := slots*(p.k*2)
  let mid := slots*2^p.k
  let d := s.degree+p.a+t
  let tail := emitLayer false s.arity mid (syndromeEdge p.m p.k p.columns) s.code
  let patterns := emitLayer true mid low (patternEdge p.k) tail
  ⟨n,d,3+b+d,emitLayer false low n (lowEdge p.k q) patterns⟩

def assemble (p : Data) : List ℕ → State
  | [] => ⟨2,0,0,[false,false,true,false]⟩
  | t::l => advance p (assemble p l) t

def output (N : ℕ) (s : State) := emitLayer false s.arity N (fun j i => decide (j = i)) s.code

def data (N : ℕ) : Data :=
  ⟨bits N,groups N,labels N,collect (labels N) (history N) []⟩

def expected (N : ℕ) (l : List ℕ) : State :=
  ⟨inputs N l,l.length*bits N+l.sum,weightBits (bits N) l,payload (cachedBuild N (machineColumns N) l)⟩

theorem advance_eq (N t : ℕ) (l : List ℕ) : advance (data N) (expected N l) t = expected N (t::l) := by
  let r := weight (bits N) l
  let q := alphabet t
  let k := groups N
  let d := machineColumns N
  let old := cachedBuild N d l
  let last := Vector.ofFn fun j : Fin (inputs N l) => Vector.ofFn (cachedLast (N:=N) (r:=r) d j)
  let middle := Vector.ofFn fun j : Fin (r*2^k) => Vector.ofFn fun x : Fin (r*(k*2)) =>
    Wiring.middle (Wiring.patterns N r j) (Wiring.rows N r x)
  let first := Vector.ofFn fun j : Fin (r*(k*2)) => Vector.ofFn (Wiring.first N t r (Wiring.rows N r j))
  have z := emit_eq false (syndromeEdge (labels N) k (data N).columns) last old (by
    intro j x; simp only [last,Vector.getElem_ofFn,Fin.eta]; exact syndromeEdge_eq j x)
  have y := emit_eq true (patternEdge k) middle (.layer false last old) (by
    intro j x; simp only [middle,Vector.getElem_ofFn,Fin.eta]; exact patternEdge_eq j x)
  have x := emit_eq false (lowEdge k q) first (.layer true middle (.layer false last old)) (by
    intro j i; simp only [first,Vector.getElem_ofFn,Fin.eta]; exact lowEdge_eq j i)
  have deg : l.length*bits N+l.sum+bits N+t = (t::l).length*bits N+(t::l).sum := by
    rw [List.length_cons,List.sum_cons,Nat.succ_mul]; omega
  simp only [advance,expected,data,← weight_dyadic,deg]
  refine congrArg (State.mk _ _ _) ?_
  change emitLayer false (r*(k*2)) (r*(k*q)) (lowEdge k q)
    (emitLayer true (r*2^k) (r*(k*2)) (patternEdge k)
      (emitLayer false (inputs N l) (r*2^k) (syndromeEdge (labels N) k (data N).columns)
        (payload old))) = _
  rw [z,y,x]; rfl

theorem assemble_eq (N : ℕ) (l : List ℕ) : assemble (data N) l = expected N l := by
  induction l with
  | nil => simp [assemble,expected,inputs,weightBits,cachedBuild,payload,numeral]
  | cons t l ih => rw [assemble,ih,advance_eq]

theorem output_eq (N : ℕ) : output N (assemble (data N) (plan N)) = payload (numericalCircuit N) := by
  rw [assemble_eq,← cachedCircuit_eq]
  let matrix := Vector.ofFn fun j : Fin (inputs N (plan N)) =>
    Vector.ofFn fun x : Fin N => decide (j.val = x.val)
  exact emit_eq false (fun j i => decide (j = i)) matrix (cachedBuild N (machineColumns N) (plan N))
    (by intro j i; simp only [matrix,Vector.getElem_ofFn])

end PartialComposition.Secret.Linear.Sweep.CircuitPrint
