module
public import Amplify
@[expose] public section
namespace PartialComposition.Secret
open Finset

/-- All data needed to enumerate the actual list, including a decidable filter. -/
structure Printed (n : ℕ) where
  L : Type
  W : Type
  [l : Fintype L]
  [w : Fintype W]
  [dl : DecidableEq L]
  family : Family (Fin n) L W

attribute [instance] Printed.l Printed.w Printed.dl
namespace Printed
variable {a b n h j k t m r : ℕ}

def width (P : Printed n) := Fintype.card P.L
def size (P : Printed n) := Fintype.card P.W
def terms (P : Printed n) := univ.filter (fun w => P.family.used w=true)

def pad (P : Printed a) (e : a≤b) : Printed b :=
  { L:=P.L,W:=P.W,family:=P.family.remap (Fin.castLEEmb e) }

def seed : Printed 2 :=
  { L:=Unit,W:=Bool,family:=⟨fun _ => true,id,fun w _ => if w then 1 else 0⟩ }

theorem seed_hard (a : 0<n) : seed.family.Hard n 1 (1/3) := by
  intro e p d _ q; by_contra! l
  have k : ∃ c,∀ x,p x=c := by
    apply d.by_var (fun j f => j<1 → ∃ c,∀ x,f x=c) _ _ _ _ l
    · exact fun c _ => ⟨c,by simp⟩
    · intro j u v r t l; obtain ⟨s,y⟩ := r l; obtain ⟨b,w⟩ := t l; exact ⟨s+b,by simp [y,w]⟩
    · intro j u _ i l; omega
    · intro j i f v t l; exact v (by omega)
  obtain ⟨c,y⟩ := k
  let x := fun (b : Bool) (i : Fin 2) => decide (i=if b then 1 else 0)
  have b (w) := q (x w) (by simp [weight,x]; exact a) w
    (by refine ⟨w,?_,rfl,?_⟩; · cases w <;> simp [Family.Hits,seed,x]
        intro t; cases w <;> cases t <;> simp [Family.Hits,seed,x])
  have u := b false; have v := b true; simp [y,sgn] at u v; linarith

def index : Option (Fin a) → ℕ
  | none => 0
  | some i => i.val+1

def digits (m k : ℕ) [NeZero m] (i : Option (Fin a)) (j : Fin k) : Fin m :=
  Fin.ofNat m (index i/m^j.val)

theorem injective_digits [NeZero m] (h : a<m^k) : Function.Injective (digits (a:=a) m k) := by
  intro i j e
  have q (l : ℕ) (v : l≤k) : index i % m^l=index j % m^l := by
    induction l with
    | zero => simp [Nat.mod_one]
    | succ l ih =>
      have t := congrArg Fin.val (congrFun e ⟨l,v⟩)
      simp only [digits,Fin.val_ofNat] at t
      rw [Nat.mod_pow_succ,Nat.mod_pow_succ,ih (by omega),t]
  have u (x : Option (Fin a)) : index x<m^k := by cases x <;> simp only [index] <;> omega
  have v := q k le_rfl; rw [Nat.mod_eq_of_lt (u i),Nat.mod_eq_of_lt (u j)] at v
  cases i <;> cases j <;> simp [index] at v ⊢; exact Fin.ext v

def flatten (r k t m : ℕ) : Family.Bits (Fin r) (Fin k) (Fin t) (Fin m) ≃ Fin (r*k*(t*m)) :=
  (Equiv.prodCongr finProdFinEquiv finProdFinEquiv).trans finProdFinEquiv

def next (P : Printed a) (r k t m : ℕ) [NeZero m] : Printed (r*k*(t*m)) where
  L := P.L × Fin k × Fin t
  W := Family.Witness P.L P.W (Fin r) (Fin k) (Fin t) (Fin m)
  family := (P.family.expand (Fin r) (fun a : Fin t → Fin m => ∑ i,a i) (digits m k)).remap (flatten r k t m)

theorem next_width (P : Printed a) (r k t m : ℕ) [NeZero m] :
    (P.next r k t m).width=P.width*(k*t) := by
  change Fintype.card (P.L × Fin k × Fin t)=Fintype.card P.L*(k*t)
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]

theorem next_size (P : Printed a) (r k t m : ℕ) [NeZero m] :
    (P.next r k t m).size=P.size*(r^P.width*((m^t)^k)^P.width) := by
  change Fintype.card (P.W × (P.L → Fin r) × (P.L → Fin k → Fin t → Fin m))=_
  simp [size,width]

def blocks (h : ℕ) := h+12
def shares (h : ℕ) := 2*(h+12)
def growth (h : ℕ) := (blocks h+1)*shares h
def slots (h n j : ℕ) := n^(h+4)*growth h^j

def inputs (h n : ℕ) : ℕ → ℕ
  | 0 => 2
  | j+1 => slots h n j*blocks h*(shares h*n^4)

def generate (h n : ℕ) [NeZero n] : (j : ℕ) → Printed (inputs h n j)
  | 0 => seed
  | j+1 => (generate h n j).next (slots h n j) (blocks h) (shares h) (n^4)

def widthAt (h : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => widthAt h j*(blocks h*shares h)

def exponent (h : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => exponent h j+(widthAt h j+shares h*blocks h*widthAt h j)

theorem dimension (h n j : ℕ) [NeZero n] : (generate h n j).width=widthAt h j := by
  induction j with
  | zero => exact Fintype.card_unit
  | succ j ih => exact (next_width (generate h n j) (slots h n j) (blocks h) (shares h) (n^4)).trans (congrArg (· * (blocks h*shares h)) ih)

theorem length (h n j N : ℕ) [NeZero n] (a : 2≤N) (b : n^4≤N) (l : ∀ i,i<j → slots h n i≤N) :
    (generate h n j).size≤N^exponent h j := by
  induction j with
  | zero => change Fintype.card Bool≤N^1; rw [Fintype.card_bool,pow_one]; exact a
  | succ j ih =>
    change ((generate h n j).next (slots h n j) (blocks h) (shares h) (n^4)).size≤_
    rw [next_size,dimension,exponent,pow_add,pow_add,pow_mul N (shares h*blocks h),pow_mul N (shares h)]
    exact Nat.mul_le_mul (ih (fun i t => l i (by omega)))
      (Nat.mul_le_mul (Nat.pow_le_pow_left (l j (by omega)) _)
        (Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.pow_le_pow_left b _) _) _))

#print axioms seed_hard
#print axioms length
#print axioms injective_digits
end Printed
end PartialComposition.Secret
