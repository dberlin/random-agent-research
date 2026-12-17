module
public import FacetGraphs
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith

@[expose] public section
namespace CorrelationFacets
namespace Uniform

/-- Direct-connection uniformity. A fixed finite transition table on
    two Boolean stacks receives (1^n 0 1^i, ε) and returns a gate tag
    and two unary addresses. It has no access to input or advice bits. -/
inductive Op | hold | pop | push (b : Bool)
inductive Tag | literal (b : Bool) | input | witness | nand

structure Generator where
  states : ℕ
  layoutExponent : ℕ
  generationExponent : ℕ
  tick : Fin (states+1) → Option Bool → Option Bool → Fin (states+1) × Op × Op
  tag : Fin (states+1) → Tag

def Op.run : Op → List Bool → List Bool
  | .hold, s => s
  | .pop, s => s.tail
  | .push b, s => b :: s

structure Config (M : Generator) where
  pc : Fin (M.states+1)
  left : List Bool
  right : List Bool

def step (M : Generator) (s : Config M) : Config M :=
  let a := M.tick s.pc s.left.head? s.right.head?
  ⟨a.1,a.2.1.run s.left,a.2.2.run s.right⟩

def lastGate (M : Generator) (n : ℕ) := (n+2)^M.layoutExponent

/-- Allow a full unary query scan and space to write both addresses,
    in addition to an independently chosen polynomial computation. -/
def generationTime (M : Generator) (n : ℕ) :=
  3 * (n + lastGate M n + 1) + (n+2)^M.generationExponent

theorem generation_slack (M : Generator) (n : ℕ) (i : Fin (lastGate M n + 1)) :
    (n + i.val + 1) + (n+2)^M.generationExponent + 2 * (n + lastGate M n + 1) ≤
      generationTime M n := by
  unfold generationTime
  omega

def query (M : Generator) (n i : ℕ) : Config M :=
  (step M)^[generationTime M n] ⟨0,List.replicate n true ++ false :: List.replicate i true,[]⟩

theorem stack_increment (o : Op) (s : List Bool) : (o.run s).length ≤ s.length + 1 := by
  cases o <;> simp [Op.run]
  omega

theorem stack_bound (M : Generator) (n i : ℕ) :
    (query M n i).left.length ≤ n+i+1+generationTime M n ∧
      (query M n i).right.length ≤ generationTime M n := by
  unfold query
  generalize generationTime M n = k
  induction k with
  | zero => simp; omega
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨(stack_increment _ _).trans (by omega),(stack_increment _ _).trans (by omega)⟩

/-- A NAND gate only refers to strictly earlier entries. Input and
    private witness wires are distinguished. -/
inductive Gate (n m : ℕ) (i : Fin m) where
  | literal (b : Bool)
  | input (j : Fin n)
  | witness
  | nand (a b : Fin m) (ha : a.val < i.val) (hb : b.val < i.val)

abbrev Circuit (n m : ℕ) := (i : Fin m) → Gate n m i
variable {n m : ℕ}

def circuit (M : Generator) (n : ℕ) : Circuit n (lastGate M n + 1) := fun i =>
  let s := query M n i
  let a := s.left.length
  let b := s.right.length
  match M.tag s.pc with
  | .literal v => .literal v
  | .witness => .witness
  | .input => if h : a < n then .input ⟨a,h⟩ else .literal false
  | .nand => if h : a < i.val ∧ b < i.val then
      .nand ⟨a,h.1.trans i.isLt⟩ ⟨b,h.2.trans i.isLt⟩ h.1 h.2 else .literal false

def run (C : Circuit n m) (x : Fin n → Bool) (w : Fin m → Bool) (i : Fin m) : Bool :=
  match C i with
  | .literal v => v
  | .input j => x j
  | .witness => w i
  | .nand a b _ _ => !(run C x w a && run C x w b)
termination_by i.val

def Accepts (C : Circuit n (m+1)) (x : Fin n → Bool) :=
  ∃ w, run C x w (Fin.last m) = true

abbrev Language := (n : ℕ) → (Fin n → Bool) → Prop

def NP (L : Language) := ∃ M : Generator, ∀ n x, L n x ↔ Accepts (circuit M n) x

def DP (L : Language) := ∃ P Q : Language, NP P ∧ NP Q ∧ ∀ n x, L n x ↔ P n x ∧ ¬ Q n x

abbrev Literal (m : ℕ) := Fin m × Bool
abbrev Clause (m : ℕ) := Fin 3 → Literal m
abbrev Block (m : ℕ) := Fin 3 → Clause m

def triple {A : Type} (a b c : A) : Fin 3 → A := Fin.cons a (Fin.cons b (fun _ => c))

def gateClauses (x : Fin n → Bool) (i : Fin m) : Gate n m i → Block m
  | .literal b => fun _ _ => (i,b)
  | .input j => fun _ _ => (i,x j)
  | .witness => fun _ => triple (i,true) (i,false) (i,true)
  | .nand a b _ _ => triple
      (triple (i,true) (a,true) (a,true))
      (triple (i,true) (b,true) (b,true))
      (triple (i,false) (a,false) (b,false))

def Models (v : Fin m → Bool) (B : Block m) := ∀ j, ∃ k, v (B j k).1 = (B j k).2

def Consistent (x : Fin n → Bool) (v : Fin m → Bool) (i : Fin m) : Gate n m i → Prop
  | .literal b => v i = b
  | .input j => v i = x j
  | .witness => True
  | .nand a b _ _ => v i = !(v a && v b)

theorem block_iff (x : Fin n → Bool) (v : Fin m → Bool) (i : Fin m) (g : Gate n m i) :
    Models v (gateClauses x i g) ↔ Consistent x v i g := by
  cases g with
  | literal b => simp [Models,gateClauses,Consistent]
  | input j => simp [Models,gateClauses,Consistent]
  | witness =>
    cases h : v i <;> simp [Models,gateClauses,Consistent,triple,Fin.exists_fin_succ,h]
  | nand a b _ _ =>
    simp only [Models,gateClauses,Consistent,Fin.forall_fin_succ,Fin.exists_fin_succ,triple,
      Fin.cons_zero,Fin.cons_succ]
    cases v i <;> cases v a <;> cases v b <;> simp

theorem run_consistent (C : Circuit n m) (x : Fin n → Bool) (w : Fin m → Bool) (i : Fin m) :
    Consistent x (run C x w) i (C i) := by
  cases h : C i <;> simp only [Consistent] <;> rw [run,h]

theorem consistent_run (C : Circuit n m) (x : Fin n → Bool) (v : Fin m → Bool)
    (h : ∀ i, Consistent x v i (C i)) (i : Fin m) : run C x v i = v i := by
  have he := h i
  rw [run]
  cases hg : C i with
  | literal b => rw [hg] at he; exact he.symm
  | input j => rw [hg] at he; exact he.symm
  | witness => rfl
  | nand a b ha hb =>
    rw [hg] at he
    change (!(run C x v a && run C x v b)) = v i
    rw [consistent_run C x v h a,consistent_run C x v h b]
    exact he.symm
termination_by i.val

/-- Variable i is the fresh Tseitin variable for gate i. Block zero
    forces the output true. All clauses and all occurrences are explicit. -/
def blocks (C : Circuit n (m+1)) (x : Fin n → Bool) : Fin (m+2) → Block (m+1) :=
  Fin.cons (fun _ _ => (Fin.last m,true)) (fun i => gateClauses x i (C i))

def fresh (m : ℕ) : Fin (m+1) → Fin ((m+2)*3*3) := Fin.castLE (by omega)

def tseitin (C : Circuit n (m+1)) (x : Fin n → Bool) : CNF where
  m := (m+2)*3
  n := (m+2)*3*3
  clause i := (finProdFinEquiv.symm i).1
  var i :=
    let (j,k) := (@finProdFinEquiv ((m+2)*3) 3).symm i
    let (u,v) := (@finProdFinEquiv (m+2) 3).symm j
    fresh m ((blocks C x u v k).1)
  sign i :=
    let (j,k) := (@finProdFinEquiv ((m+2)*3) 3).symm i
    let (u,v) := (@finProdFinEquiv (m+2) 3).symm j
    (blocks C x u v k).2

theorem tseitin_models (C : Circuit n (m+1)) (x : Fin n → Bool) :
    Sat (tseitin C x) ↔ ∃ v, ∀ j, Models v (blocks C x j) := by
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨a ∘ fresh m,fun u v => ?_⟩
    obtain ⟨i,hi,hg⟩ := ha (finProdFinEquiv (u,v))
    change ((@finProdFinEquiv ((m+2)*3) 3).symm i).1 = _ at hi
    refine ⟨((@finProdFinEquiv ((m+2)*3) 3).symm i).2,?_⟩
    simpa only [tseitin,hi,Equiv.symm_apply_apply] using! hg
  · rintro ⟨v,hv⟩
    let a := Function.extend (fresh m) v (fun _ => false)
    have he (i) : a (fresh m i) = v i := (Fin.castLE_injective _).extend_apply _ _ _
    refine ⟨a,fun c => ?_⟩
    let j := (@finProdFinEquiv (m+2) 3).symm c
    obtain ⟨k,hk⟩ := hv j.1 j.2
    refine ⟨finProdFinEquiv (c,k),?_,?_⟩
    · simp [tseitin]; rfl
    · simpa only [tseitin,Equiv.symm_apply_apply,he] using! hk

theorem tseitin_iff (C : Circuit n (m+1)) (x : Fin n → Bool) :
    Sat (tseitin C x) ↔ Accepts C x := by
  rw [tseitin_models]
  constructor
  · rintro ⟨v,hv⟩
    have hc (i) : Consistent x v i (C i) := (block_iff x v i _).mp (by
      simpa only [blocks,Fin.cons_succ] using hv i.succ)
    refine ⟨v,?_⟩
    rw [consistent_run C x v hc]
    simpa [Models,blocks] using hv 0
  · rintro ⟨w,hw⟩
    refine ⟨run C x w,?_⟩
    rw [Fin.forall_fin_succ]
    exact ⟨by simp [blocks,Models,hw],fun i => by
      rw [blocks,Fin.cons_succ,block_iff]; exact run_consistent C x w i⟩

/-- One query per gate, followed by a table of three clauses of three
    literals per block. Each query includes initialization and unary
    decoding of the two output addresses. -/
def generationWork (M : Generator) (n : ℕ) :=
  ∑ i : Fin (lastGate M n + 1), (n + i.val + 1 + generationTime M n +
    (query M n i).left.length + (query M n i).right.length + 1)

def compileWork (M : Generator) (n : ℕ) (x : Fin n → Bool) :=
  generationWork M n + (tseitin (circuit M n) x).m + (tseitin (circuit M n) x).n

def compileBudget (M : Generator) (n : ℕ) :=
  (lastGate M n + 1) * (2*n + 2 * lastGate M n + 3 * generationTime M n + 3) +
    12 * (lastGate M n + 2)

theorem compile_bound (M : Generator) (n : ℕ) (x : Fin n → Bool) :
    compileWork M n x ≤ compileBudget M n := by
  have h : generationWork M n ≤ (lastGate M n + 1) *
      (2*n + 2 * lastGate M n + 3 * generationTime M n + 3) := by
    unfold generationWork
    refine (Finset.sum_le_card_nsmul _ _
      (2*n + 2 * lastGate M n + 3 * generationTime M n + 3) ?_).trans ?_
    · intro i _; have := stack_bound M n i; omega
    · simp
  unfold compileWork compileBudget
  simp only [tseitin]; omega

#print axioms generation_slack
#print axioms tseitin_iff
#print axioms compile_bound
end Uniform
end CorrelationFacets
