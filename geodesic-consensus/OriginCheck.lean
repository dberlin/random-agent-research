module

public import OriginLanes

@[expose] public section

namespace GeodesicConsensus.Origins.Check
open Lanes

/-- Seven-bit site masks, packed in order: the two poles, the nine exchanges
at each pole in row-major order, and the fifteen pairs with the spare site. -/
def sites (x : ℕ) :=
  (49833002300802221951730399807335458360640321029558412933418413796605795335 >>> (7*x)) &&& 127

def singleton (m : ℕ) := m == 1 || m == 2 || m == 4 || m == 8 || m == 16 || m == 32 || m == 64

def step (x y : ℕ) :=
  let a := sites x
  let b := sites y
  singleton (a ^^^ (a &&& b)) && singleton (b ^^^ (a &&& b))

/-- A disjoint endpoint at distance three makes three unit swaps a shortest
path. No coordinate can then be changed twice. -/
def legal (x y z w : ℕ) :=
  y < 35 && z < 35 && w < 35 && step x y && step y z && step z w && (sites x &&& sites w == 0)

def origin (f : ℕ → Bool) (x : ℕ) : Prop :=
  ∃ y z w, legal x y z w ∧ f x = f y ∧ f x = f z ∧ f x = f w

abbrev width := 32768

def shade (m i : ℕ) :=
  if i < 20 then if m.testBit i then full width else 0 else variableMask 15 (i-20)

/-- One witness consists of three six-bit vertex indices after the start. -/
def witness (m x p : ℕ) :=
  let y := p &&& 63
  let z := (p >>> 6) &&& 63
  let w := p >>> 12
  let a := shade m x
  if legal x y z w then
    full width ^^^ ((a ^^^ shade m y) ||| (a ^^^ shade m z) ||| (a ^^^ shade m w))
  else 0

def options (m x : ℕ) (ps : List ℕ) := ps.foldr (fun p acc => witness m x p ||| acc) 0

def hits (m : ℕ) (book : List (List ℕ)) :=
  (List.range 35).map fun x => options m x (book[x]?.getD [])

def passes (m : ℕ) (book : List (List ℕ)) := enough (count (hits m book)) == full width

variable {f : ℕ → Bool} {m k : ℕ}

private lemma realize (f : ℕ → Bool) (m : ℕ) (inner : ∀ i < 20, m.testBit i = f i) :
    ∃ k < width, ∀ i < 35, (shade m i).testBit k = f i := by
  obtain ⟨k,hk,ev⟩ := covers 15 (fun j => f (j+20))
  change k < width at hk
  refine ⟨k,hk,?_⟩
  intro i hi
  unfold shade
  split
  · rename_i lt
    rw [inner i lt]; cases f i <;> simp [full_bit hk]
  · have e := ev (i-20) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 20 ≤ i)] at e

private lemma witness_sound (hk : k < width) (col : ∀ i < 35, (shade m i).testBit k = f i)
    (x : ℕ) (hx : x < 35) (p : ℕ) (good : (witness m x p).testBit k) : origin f x := by
  let y := p &&& 63
  let z := (p >>> 6) &&& 63
  let w := p >>> 12
  by_cases e : legal x y z w = true
  · refine ⟨y,z,w,e,?_⟩
    have a := e
    simp only [legal,Bool.and_eq_true,decide_eq_true_eq] at a
    obtain ⟨⟨⟨⟨⟨⟨hy,hz⟩,hw⟩,_⟩,_⟩,_⟩,_⟩ := a
    change (if legal x y z w then full width ^^^ ((shade m x ^^^ shade m y) |||
      (shade m x ^^^ shade m z) ||| (shade m x ^^^ shade m w)) else 0).testBit k = true at good
    simp only [e,↓reduceIte,Nat.testBit_xor,Nat.testBit_or,full_bit hk,col x hx,col y hy,col z hz,col w hw] at good
    revert good
    cases f x <;> cases f y <;> cases f z <;> cases f w <;> decide
  · simp [witness,show legal x (p &&& 63) ((p >>> 6) &&& 63) (p >>> 12) ≠ true from e] at good

private lemma options_sound (hk : k < width) (col : ∀ i < 35, (shade m i).testBit k = f i)
    (x : ℕ) (hx : x < 35) (ps : List ℕ) (good : (options m x ps).testBit k) : origin f x := by
  induction ps with
  | nil => simp [options] at good
  | cons p ps ih =>
    change (witness m x p ||| options m x ps).testBit k = true at good
    rw [Nat.testBit_or,Bool.or_eq_true] at good
    exact good.elim (witness_sound hk col x hx p) ih

open scoped Classical in
theorem sound (book : List (List ℕ)) (pass : passes m book) (inner : ∀ i < 20, m.testBit i = f i) :
    18 ≤ ∑ x ∈ Finset.range 35, if origin f x then 1 else 0 := by
  obtain ⟨k,hk,col⟩ := realize f m inner
  have ok := enough_sound (hits m book) k (by rw [eq_of_beq pass]; exact full_bit hk)
  simp only [hits,List.map_map,Function.comp_def] at ok
  let score := fun x => ((options m x (book[x]?.getD [])).testBit k).toNat
  have total (n : ℕ) : ((List.range n).map score).sum = ∑ x ∈ Finset.range n, score x := by
    induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]
  change 18 ≤ ((List.range 35).map score).sum at ok
  rw [total] at ok
  refine ok.trans (Finset.sum_le_sum ?_)
  intro x hx
  unfold score
  cases e : (options m x (book[x]?.getD [])).testBit k with
  | false => exact Nat.zero_le _
  | true =>
    have o := options_sound hk col x (Finset.mem_range.mp hx) _ e
    simp [o]

end GeodesicConsensus.Origins.Check
