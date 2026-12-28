module
public import SequentialChoiceRouteShape

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.SequentialSweep.Routing
open BitTime LocalRead
open BitTime.Addresses.StageSynthesis.IndexConversion.SequentialArithmetic (Path)
open BitTime.Addresses.StageSynthesis.IndexConversion (read)
variable {N : ℕ}

/-- The fixed wiring depends on N only. It is consumed sequentially. -/
def wires (N : ℕ) : List ℕ → List Wire
  | [] => []
  | t::l => wire (layerShape N (2*t+23) (weightBits (bits N) l) (groups N^l.length)) ++ .turn::wires N l

def routeTime (N : ℕ) : List ℕ → ℕ
  | [] => 1
  | t::l => 2*(block N t l+groups N^l.length*(groups N+2))+2+routeTime N l

theorem route_layout (b : ℕ → Bool) (N a : ℕ) (l : List ℕ) (f : Fields) :
    let bank := Addresses.layout N a l
    Path routeStep Router.live (.copy (wires N l) (slice b a (indexBits N l)) [] f) (routeTime N l)
      (.halt (seedDigit b bank) (stageFields b bank f)) := by
  induction l generalizing a f with
  | nil =>
    rw [indexBits,show slice b a 1 = [b a] by simp [slice,List.ofFn_succ]]
    exact .more trivial (.nil _)
  | cons t l ih =>
    let u := 2*t+23
    let w := weightBits (bits N) l
    let n := groups N^l.length
    let sh := layerShape N u w n
    let r := fun i : Fin n => Addresses.addresses N u (a+radixBits N t l*i.val)
    have p := route_block (parse b a sh) (wires N l) (slice b (a+block N t l) (indexBits N l)) f
    obtain ⟨cmd,src,len⟩ := parse_spec b a sh
    rw [cmd,src,len,show span sh = block N t l from layer_span N t l,
      show (slice b a (block N t l)).length = block N t l from List.length_ofFn,
      ← slice_add,show sh.length = n*(groups N+2) from layer_fields _ _ _ _,
      show distribute (parse b a sh) f = replies b u w r f from parse_layer b a N t l n f] at p
    have path := p.trans (ih (a+block N t l) (replies b u w r f))
    dsimp only
    rw [indexBits,Nat.add_comm (indexBits N l),Addresses.layout,stageFields,seedDigit]
    simp only [Vector.getElem_ofFn]
    exact path

private theorem timing (N : ℕ) (l : List ℕ) :
    routeTime N l ≤ 2*indexBits N l + 8*lookups N l := by
  induction l with
  | nil => simp [routeTime,indexBits,lookups]
  | cons t l ih =>
    have k : 0 < groups N := Nat.two_pow_pos _
    have pos : 0 < groups N^l.length := Nat.pow_pos k
    have ge := Nat.le_mul_of_pos_right (groups N^l.length) k
    rw [routeTime,indexBits,lookups,pow_succ (groups N) l.length,Nat.mul_add (groups N^l.length),block]
    omega

theorem route_budget (large : 16 ≤ depth N) : routeTime N (plan N) ≤ 176*N := by
  obtain ⟨_,_,size,_,_,_,_,_,⟨a⟩,_⟩ := linear_degree large
  have hw := (bit_scale large).2.2
  have input := (a.indexBits_bounds large size).2
  have count := (lookup_bound large (l:=plan N) (plan_spec large).2.2.2.2.2.1.le).1
  have charge := timing N (plan N)
  omega

private theorem slice_all (xs : List Bool) : slice (read xs.toArray) 0 xs.length = xs := by
  apply List.ext_getElem
  · simp [slice]
  · intro i _ hi
    simp [slice,Addresses.StageSynthesis.IndexConversion.read]

theorem route_compiled (large : 16 ≤ depth N) (xs : List Bool) (h : xs.length = indexBits N (plan N)) :
    let a := (Addresses.compile N (plan N)).bank
    let b := read xs.reverse.toArray
    Path routeStep Router.live (.copy (wires N (plan N)) xs.reverse [] .nil) (routeTime N (plan N))
      (.halt (seedDigit b a) (stageFields b a .nil)) := by
  have p := route_layout (read xs.reverse.toArray) N 0 (plan N) .nil
  have s := slice_all xs.reverse
  rw [List.length_reverse,h] at s
  rw [s] at p
  rw [(Addresses.compile_spec large).2.2.1]
  exact p

#check route_layout
#print axioms route_layout
#check route_budget
#print axioms route_budget
#check route_compiled
#print axioms route_compiled
end PartialComposition.Secret.Linear.Sweep.SequentialSweep.Routing
