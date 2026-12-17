module
public import StackCode

@[expose] public section
namespace Adjacent.StackCode.HashWord
open Layout Hash
noncomputable section

/-- A zero-extended view of the seed stack, also valid on short inputs. -/
def slice (x : Bits) (a n : ℕ) : Word n := fun i => x[a + i.val]?.getD false

def label (x : Bits) (a n : ℕ) := choose (slice x a (Nat.clog 2 n)) n

def value (x : Bits) (a s : ℕ) := Machine.universal s (label x a s + 1)
  (label x (a + Nat.clog 2 s) s + 1) (slice x (a + fieldWidth s) s)

def tagBit (x : Bits) (a s j : ℕ) :=
  let l := label x (a + 2 * Nat.clog 2 s) (height s + 1)
  if j < l then
    hashBit (slice x (a + prefixWidth s + s*j) s) (slice x (a + fieldWidth s) s)
  else
    hashBit (slice x (a + prefixWidth s + height s*s + s*(j-l)) s) (value x a s)

def block (x : Bits) (a s : ℕ) :=
  List.ofFn (slice x a (fieldWidth s)) ++ List.ofFn (fun i : Fin (height s) => tagBit x a s i.val)

private theorem query_list {s} (y : Adjacent.Uniform.Query s) :
    List.ofFn y = List.ofFn (queryParts s y).1 ++ List.ofFn (queryParts s y).2 := by
  have e : header s = fieldWidth s + height s := by unfold header fieldWidth prefixWidth; ring
  exact (List.ofFn_congr e y).trans List.ofFn_add

private theorem labels (x : Bits) (a s : ℕ) :
    let p := params s (slice x a (fieldWidth s))
    p.1.1 = slice x a (Nat.clog 2 s) ∧
    p.1.2 = slice x (a + Nat.clog 2 s) (Nat.clog 2 s) ∧
    p.2.1 = slice x (a + 2 * Nat.clog 2 s) (Nat.clog 2 (height s + 1)) := by
  refine ⟨rfl,?_,?_⟩
  · funext i
    change x[a + (Nat.clog 2 s + i.val)]?.getD false = x[a + Nat.clog 2 s + i.val]?.getD false
    rw [Nat.add_assoc]
  · funext i
    change x[a + (2 * Nat.clog 2 s + i.val)]?.getD false = x[a + 2 * Nat.clog 2 s + i.val]?.getD false
    rw [Nat.add_assoc]

private theorem rows (x : Bits) (a s : ℕ) (j : Fin (height s)) :
    let p := params s (slice x a (fieldWidth s))
    p.2.2.1 j = slice x (a + prefixWidth s + s*j.val) s ∧
    p.2.2.2 j = slice x (a + prefixWidth s + height s*s + s*j.val) s := by
  constructor
  · funext i
    change x[a + (prefixWidth s + (i.val + s*j.val))]?.getD false =
      x[a + prefixWidth s + s*j.val + i.val]?.getD false
    rw [Nat.add_comm i.val]
    simp only [Nat.add_assoc]
  · funext i
    change x[a + (prefixWidth s + (height s*s + (i.val + s*j.val)))]?.getD false =
      x[a + prefixWidth s + height s*s + s*j.val + i.val]?.getD false
    rw [Nat.add_comm i.val]
    simp only [Nat.add_assoc]

private theorem tag_list (x : Bits) (a s : ℕ) (j : Fin (height s)) :
    target Machine.universal (slice x a (fieldWidth s)) (slice x (a + fieldWidth s) s) j =
      tagBit x a s j.val := by
  obtain ⟨hp,hn,hl⟩ := labels x a s
  unfold target level run tagBit value label
  simp only [hp,hn,hl]
  split
  · rw [(rows x a s j).1]
  · rw [(rows x a s _).2]

private theorem generate_list (x : Bits) (a s : ℕ) :
    List.ofFn (generate Machine.universal s (slice x a (seedWidth s))) = block x a s := by
  rw [query_list,generate,Equiv.apply_symm_apply]
  have e : (split (fieldWidth s) s (slice x a (seedWidth s))).2 = slice x (a + fieldWidth s) s := by
    funext i
    change x[a + (fieldWidth s + i.val)]?.getD false = x[a + fieldWidth s + i.val]?.getD false
    rw [Nat.add_assoc]
  have f : (split (fieldWidth s) s (slice x a (seedWidth s))).1 = slice x a (fieldWidth s) := rfl
  simp only [f,e,funext (tag_list x a s),block]

private theorem word_blocks {m n} (y : Word (m*n)) (f : ℕ → Bits)
    (hy : ∀ i : Fin m, List.ofFn (blocks m n y i) = f i.val) :
    List.ofFn y = (List.range m).flatMap f := by
  rw [List.ofFn_mul,List.flatMap_def]
  apply congrArg List.flatten
  apply List.ext_getElem
  · simp
  intro i hi hj
  rw [List.getElem_ofFn,List.getElem_map,List.getElem_range]
  let k : Fin m := ⟨i,by simpa using hi⟩
  refine Eq.trans ?_ (hy k)
  apply congrArg List.ofFn
  funext j
  apply congrArg y
  apply Fin.ext
  change i * n + j.val = j.val + n * i
  rw [Nat.mul_comm,Nat.add_comm]

/-- The product equivalence is row-major, including the zero-block case. -/
theorem product_list (x : Bits) (s : ℕ) :
    List.ofFn (productMap Machine.universal s (fun i => x[i.val]?.getD false)) =
      (List.range (s^9)).flatMap (fun i => block x (seedWidth s * i) s) := by
  let z : Word (s^9 * seedWidth s) := fun i => x[i.val]?.getD false
  let y := productMap Machine.universal s z
  have hy (i : Fin (s^9)) :
      List.ofFn (blocks (s^9) (header s) y i) = block x (seedWidth s * i.val) s := by
    have eq : blocks (s^9) (seedWidth s) z i = slice x (seedWidth s * i.val) (seedWidth s) := by
      funext j
      change x[j.val + seedWidth s * i.val]?.getD false = x[seedWidth s * i.val + j.val]?.getD false
      rw [Nat.add_comm]
    unfold y productMap
    rw [Equiv.apply_symm_apply,Function.comp_apply,eq,generate_list]
  exact word_blocks y (fun i => block x (seedWidth s * i) s) hy

#print axioms product_list
end
end Adjacent.StackCode.HashWord
