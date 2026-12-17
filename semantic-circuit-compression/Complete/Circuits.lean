module
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic
@[expose] public section
namespace BinaryBound
open scoped Classical
abbrev Table (n : ℕ) := (Fin n → Bool) → Bool
variable {n s : ℕ}

def inputs (n : ℕ) : Set (Table n) := Set.range fun i x => x i

/-- A straight-line circuit. Each instruction chooses any two already available
signals (possibly the same one) and any of the sixteen truth tables. -/
inductive Runs : Set (Table n) → ℕ → Table n → Prop where
  | out {S s f} : f ∈ S → Runs S s f
  | gate {S s f x y} (op : Bool → Bool → Bool) : x ∈ S → y ∈ S →
      Runs (insert (fun z => op (x z) (y z)) S) s f → Runs S (s+1) f

def Circuit (s : ℕ) (f : Table n) := Runs (inputs n) s f

def flip (b : Bool) (f : Table n) : Table n := fun z => xor b (f z)

def Available (S : Set (Table n)) (f : Table n) :=
  (∃ b,f=(fun _ => b)) ∨ ∃ b g,g ∈ S ∧ f=flip b g

inductive Tag where
  | plain | left | right | both | parity
  deriving DecidableEq, Repr
instance : Fintype Tag where
  elems := {.plain,.left,.right,.both,.parity}
  complete a := by cases a <;> decide

namespace Tag

def swap : Tag → Tag
  | left => right
  | right => left
  | a => a

def mixed : Tag → Bool
  | left | right => true
  | _ => false

def checks : Tag → Bool
  | plain | right => true
  | _ => false

def eval : Tag → Bool → Bool → Bool
  | plain,x,y => x && y
  | left,x,y => !x && y
  | right,x,y => x && !y
  | both,x,y => !x && !y
  | parity,x,y => xor x y

@[simp] theorem swap_swap (a : Tag) : a.swap.swap=a := by cases a <;> rfl
@[simp] theorem swap_mixed (a : Tag) : a.swap.mixed=a.mixed := by cases a <;> rfl
@[simp] theorem swap_eval (a : Tag) (x y : Bool) : a.swap.eval x y=a.eval y x := by
  cases a <;> cases x <;> cases y <;> rfl
end Tag

structure Gate (α : Type) where
  tag : Tag
  x : α
  y : α
  deriving DecidableEq

abbrev Step (n : ℕ) := Gate (Table n)
namespace Gate
def swap {α} (a : Gate α) : Gate α := ⟨a.tag.swap,a.y,a.x⟩
@[simp] theorem swap_swap {α} (a : Gate α) : a.swap.swap=a := by cases a; simp [swap]

def uses {α} (a : Gate α) (x : α) := a.x=x ∨ a.y=x

def positive {α} (a : Gate α) (x : α) := (a.x=x ∧ a.tag.checks=true) ∨ (a.y=x ∧ a.tag.swap.checks=true)

def value (a : Step n) : Table n := fun z => a.tag.eval (a.x z) (a.y z)
@[simp] theorem swap_value (a : Step n) : a.swap.value=a.value := by funext; simp [swap,value]

def ready (a : Step n) (S : Set (Table n)) := a.x ∈ S ∧ a.y ∈ S
end Gate

def stock (S : Set (Table n)) (l : List (Step n)) : Set (Table n) :=
  {x | x ∈ S ∨ ∃ a ∈ l,a.value=x}

def valid (S : Set (Table n)) : List (Step n) → Prop
  | [] => True
  | a::l => a.ready S ∧ valid (insert a.value S) l

def Program (S : Set (Table n)) (l : List (Step n)) (f : Table n) := valid S l ∧ Available (stock S l) f

variable {S T : Set (Table n)} {f x y : Table n} {a : Step n} {l r : List (Step n)}

@[simp] theorem stock_nil (S : Set (Table n)) : stock S []=S := by ext; simp [stock]
@[simp] theorem stock_cons (S : Set (Table n)) (a : Step n) (l : List (Step n)) :
    stock S (a::l)=stock (insert a.value S) l := by ext; simp [stock]; tauto
@[simp] theorem stock_append (S : Set (Table n)) (l r : List (Step n)) : stock S (l++r)=stock (stock S l) r := by
  ext; simp [stock]; grind
@[simp] theorem valid_append (S : Set (Table n)) (l r : List (Step n)) :
    valid S (l++r) ↔ valid S l ∧ valid (stock S l) r := by
  induction l generalizing S <;> simp [valid, *, and_assoc]

theorem stock_sub (S : Set (Table n)) (l : List (Step n)) : S ⊆ stock S l := fun _ h => .inl h

theorem available_mem (h : f ∈ S) : Available S f := .inr ⟨false,f,h,by funext z; simp [flip]⟩

theorem Available.mono (h : Available S f) (l : S ⊆ T) : Available T f := by
  rcases h with h|⟨b,g,t,e⟩; exact .inl h; exact .inr ⟨_,_,l t,e⟩

theorem Available.toggle (h : Available S f) (b : Bool) : Available S (flip b f) := by
  rcases h with ⟨c,rfl⟩|⟨c,g,t,rfl⟩
  · exact .inl ⟨_,rfl⟩
  · exact .inr ⟨xor b c,g,t,by ext z; simp [flip]⟩

theorem Available.unary (h : Available S f) (u : Bool → Bool) : Available S (fun z => u (f z)) := by
  by_cases e : u false=u true
  · left; exact ⟨u true,by funext z; cases f z <;> simp [e]⟩
  · convert h.toggle (u false) using 1; funext z; unfold flip
    cases f z <;> cases h : u false <;> cases k : u true <;> simp_all

theorem binary (h : Available S x) (k : Available S y) (u : Bool → Bool → Bool) :
    Available S (fun z => u (x z) (y z)) ∨
    ∃ a : Step n,a.ready S ∧ Available (insert a.value S) (fun z => u (x z) (y z)) := by
  rcases h with ⟨c,rfl⟩|⟨b,p,g,rfl⟩
  · exact .inl (k.unary (u c))
  rcases k with ⟨c,rfl⟩|⟨d,q,t,rfl⟩
  · exact .inl ((available_mem g).toggle b |>.unary (fun a => u a c))
  let v := fun a c => u (xor b a) (xor d c)
  have tab : ∀ m j k l : Bool,
      let w := fun x y : Bool => if x then (if y then l else k) else (if y then j else m)
      (∀ x y,w x y=w x false) ∨ (∀ x y,w x y=w false y) ∨
        ∃ b : Bool,∃ e : Tag,∀ x y,w x y=xor b (e.eval x y) := by decide
  have e (x y : Bool) : (if x then (if y then v true true else v true false) else
      (if y then v false true else v false false))=v x y := by cases x <;> cases y <;> rfl
  have r := tab (v false false) (v false true) (v true false) (v true true)
  simp only [e] at r
  rcases r with r|r|⟨c,e,r⟩
  · left; convert (available_mem g).unary (fun a => v a false) using 1; funext z; exact r _ _
  · left; convert (available_mem t).unary (v false) using 1; funext z; exact r _ _
  · right; exact ⟨⟨e,p,q⟩,⟨g,t⟩,.inr ⟨c,_,Set.mem_insert _ _,funext fun z => r (p z) (q z)⟩⟩

theorem compile (h : Runs S s f) (r : ∀ g ∈ S,Available T g) : ∃ l,l.length≤s ∧ Program T l f := by
  induction h generalizing T with
  | out h => exact ⟨[],Nat.zero_le _,trivial,by rw [stock_nil]; exact r _ h⟩
  | @gate S s f x y op a b u ih =>
    rcases binary (r _ a) (r _ b) op with l|⟨g,t,l⟩
    · obtain ⟨p,w,m⟩ := ih (T:=T) (by intro z e; rcases e with rfl|q; exact l; exact r _ q)
      exact ⟨p,by omega,m⟩
    · obtain ⟨p,w,m⟩ := ih (T:=insert g.value T) (by
        intro z e; rcases e with rfl|q; exact l; exact (r _ q).mono (Set.subset_insert ..))
      exact ⟨g::p,by simp [w],⟨t,m.1⟩,by rw [stock_cons]; exact m.2⟩

theorem recompile (h : Program S l f) (r : ∀ g ∈ S,Available T g) : ∃ p,p.length≤l.length ∧ Program T p f := by
  induction l generalizing S T with
  | nil =>
    refine ⟨[],le_rfl,trivial,?_⟩; rw [stock_nil]; have q := h.2; rw [stock_nil] at q
    rcases q with q|⟨b,g,t,rfl⟩; exact .inl q; exact (r _ t).toggle _
  | cons a l ih =>
    have v := h.1; rw [valid] at v
    have e : Program (insert a.value S) l f := ⟨v.2,by rw [← stock_cons]; exact h.2⟩
    rcases binary (r _ v.1.1) (r _ v.1.2) a.tag.eval with j|⟨g,t,j⟩
    · obtain ⟨p,w,m⟩ := ih e (T:=T) (by intro z h; rcases h with rfl|q; exact j; exact r _ q)
      exact ⟨p,by simp; omega,m⟩
    · obtain ⟨p,w,m⟩ := ih e (T:=insert g.value T) (by
        intro z e; rcases e with rfl|q; exact j; exact (r _ q).mono (Set.subset_insert ..))
      exact ⟨g::p,by simp [w],⟨t,m.1⟩,by rw [stock_cons]; exact m.2⟩

#print axioms compile
#print axioms recompile
end BinaryBound
