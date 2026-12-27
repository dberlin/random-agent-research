module
public import SudanInput
public import SudanInterpolate
public import SudanSearch

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical
namespace Sudan

namespace Binary

/-- A slower, elementary implementation of the irreducibility test suffices:
there are at most (w+1)·2^w monic divisors to try. No field oracle or advice. -/
def test (n : ℕ) (i : Fin (2^n)) : Prop :=
  ∀ k ∈ Ioc 0 (n/2), ∀ j : Fin (2^k),
    ¬ ((enumerate k).symm j).val ∣ ((enumerate n).symm i).val

theorem test_iff {n : ℕ} (hn : n ≠ 0) (i : Fin (2^n)) :
    test n i ↔ Irreducible ((enumerate n).symm i).val := by
  let P := (enumerate n).symm i
  have ne : P.val ≠ 1 := by
    intro e
    have g := P.property.2
    rw [e,natDegree_one] at g
    exact hn g.symm
  rw [P.property.1.irreducible_iff_lt_natDegree_lt ne,P.property.2]
  constructor
  · intro h q m hq
    simpa using h q.natDegree hq (enumerate _ ⟨q,m,rfl⟩)
  · intro h k hk j
    exact h _ ((enumerate k).symm j).property.1 (by rw [((enumerate k).symm j).property.2]; exact hk)

theorem first_trial {n : ℕ} (hn : n ≠ 0) :
    test n (first n hn) ∧ ∀ i, i < first n hn → ¬test n i := by
  simp_rw [test_iff hn]; exact first_spec hn

def indexQ {N : ℕ} (hn : 4 ≤ N) : F N ≃ Fin (order N) :=
  (index N).trans (finCongr (by rw [deg,max_eq_right (bits_pos hn),order]))

end Binary

namespace Machine
open Solve RR Binary

/-- Dimensions of a high-level finite-field RAM execution. Counts for the
sparse branch refer to the actual constructed matrix and search, not an
unbounded list-decoding primitive. -/
structure Profile where
  span : ℕ
  rows : ℕ
  columns : ℕ
  visits : ℕ
  answers : ℕ
  degree : ℕ
  deriving Repr

/-- `span` bounds Q, binary-word size and the input scan. Charge schoolbook
binary polynomial arithmetic (including inversion by enumeration), all
monic divisor tests, matrix powers, elimination and substitution, scanning
Q field elements per RR node, and checking every answer on the whole grid.
Dense arrays use the proved (2Q) × Q box for every node. -/
def Profile.time (p : Profile) : ℕ :=
  let z := p.span + 1
  let word := 32*z^4
  let setup := 32*z^4 + z^3 * word
  let matrix := (p.rows+1)*(p.columns+1)*(2*z+1) + Eliminate.work p.columns p.rows
  let search := p.visits * (64*z^6 + z*(p.degree+1))
  let filterCost := p.answers * z * (2*p.degree+3)
  setup + word * (matrix + search + filterCost)

def Profile.Fits (p : Profile) : Prop :=
  p.rows ≤ p.span ∧ p.columns ≤ p.span ∧ p.visits ≤ p.span ∧
    p.answers ≤ p.span ∧ p.degree ≤ p.span

theorem Profile.polynomial {p : Profile} (h : p.Fits) : p.time ≤ 10000*(p.span+1)^11 := by
  obtain ⟨r,c,v,a,d⟩ := h
  let z := p.span+1
  have z1 : 1 ≤ z := Nat.succ_pos _
  have m : Eliminate.work p.columns p.rows ≤ 10*z*z^2 := by
    refine (Eliminate.work_bound _ _).trans ?_
    unfold z; gcongr
  have nz : p.span ≤ z := Nat.le_succ _
  dsimp only [time]
  calc
    _ ≤ 32*z^4 + z^3*(32*z^4) + 32*z^4 *
        (z*z*(2*z+z) + 10*z*z^2 + z*(64*z^6+z*z) + z*z*(2*z+3*z)) := by
      have r1 : p.rows+1 ≤ z := Nat.succ_le_succ r
      have c1 : p.columns+1 ≤ z := Nat.succ_le_succ c
      have d1 : p.degree+1 ≤ z := Nat.succ_le_succ d
      have v1 := v.trans nz
      have a1 := a.trans nz
      have de := d.trans nz
      have e : 3 ≤ 3*z := by omega
      gcongr
    _ ≤ _ := by
      change _ ≤ 10000*z^11
      nlinarith [Nat.pow_le_pow_right z1 (by decide : 4 ≤ 11),Nat.pow_le_pow_right z1 (by decide : 7 ≤ 11)]

structure Result where
  bit : Bool
  profile : Profile

def simple (n : ℕ) (b : Bool) : Result := ⟨b,n,0,0,0,0,0⟩

def run (C : ℕ) {N : ℕ} (x : Input N) : Result :=
  if h : Active C N then
    let d := 2*width C N
    let S := readGrid h.1 x
    if cutoff (order N) d < S.card then simple N true else
      let R := interpolate (indexQ h.1) d S
      let out := candidates R d
      ⟨decide (∃ P ∈ out, graph P ⊆ S),N,S.card,(cols (order N) d).card,nodes R d,out.card,d⟩
  else simple N false

/-- Descendant relation used to certify dense storage at *every* visited
node, including branches eventually yielding no candidates. -/
inductive Reached {K : Type} [Field K] [Fintype K] [DecidableEq K] (R : Bi K) : ℕ → Bi K → Prop
  | start : Reached R 0 R
  | next {i T a} : Reached R i T → a ∈ rootsAt T → Reached R (i+1) (child T a)

theorem all_boxes {K : Type} [Field K] [Fintype K] [DecidableEq K] {R T : Bi K} {Q d i : ℕ}
    (hq : 1 ≤ Q) (hi : i ≤ d) (h : Box R (Q-1) (height Q d)) (v : Reached R i T) :
    Box T (2*Q-1) (height Q d) := by
  have aux : Box T (Q-1+i*height Q d) (height Q d) := by
    clear hi
    induction v with
    | start => simpa using h
    | next _ _ ih => rw [Nat.succ_mul,← add_assoc]; exact ih.child _
  have b : i*height Q d ≤ Q-1 := (Nat.mul_le_mul_right _ hi).trans
    (by rw [mul_comm]; exact Nat.div_mul_le_self _ _)
  exact ⟨aux.1,fun j => (aux.2 j).trans (by omega)⟩

theorem main {C N : ℕ} (x : Input N) :
    ((run C x).bit = true ↔ fGS C x) ∧ (run C x).profile.span = N ∧ (run C x).profile.Fits := by
  rw [run]
  split
  next h =>
    rw [grid_spec h]
    let Q := order N
    let d := 2 * width C N
    let S := readGrid h.1 x
    let R := interpolate (indexQ h.1) d S
    have hd : 1 ≤ d := by unfold d; have := h.2.1; omega
    have hl : d < Q := h.2.2
    have hq : 1 ≤ Q := by omega
    have q2 : Q^2 ≤ N := (dimension (by have := h.1; omega)).1
    have qn : Q ≤ N := by nlinarith
    dsimp only
    split
    next dense => simp [dense,simple,Profile.Fits]
    next sparse =>
      have hs : S.card ≤ cutoff Q d := not_lt.mp sparse
      obtain ⟨nz,hei,_,roots⟩ := interpolated (indexQ h.1) hd hs
      have bound : (headPoly R).natDegree ≤ height Q d := (head_height _).trans hei
      have ct := count_bounds hq hd
      have tm : d * height Q d ≤ Q-1 := by rw [mul_comm]; exact Nat.div_mul_le_self _ _
      have nc : nodes R d ≤ Q := (nodes_bound nz d).trans
        ((Nat.add_le_add (Nat.le_refl 1) ((Nat.mul_le_mul_left d bound).trans tm)).trans (by omega))
      have ac : (candidates R d).card ≤ Q := (candidates_bound nz d).trans
        (bound.trans ((Nat.div_le_self _ _).trans (Nat.sub_le _ _)))
      refine ⟨?_,rfl,hs.trans (ct.1.le.trans (ct.2.trans q2)),ct.2.trans q2,nc.trans qn,
        ac.trans qn,hl.le.trans qn⟩
      rw [decide_eq_true_eq,or_iff_right sparse]
      exact ⟨fun ⟨P,hp,sub⟩ => ⟨P,candidate_degree hp,sub⟩,
        fun ⟨P,hp,sub⟩ => ⟨P,complete hp (roots P hp sub).1,sub⟩⟩
  next inactive' => simp [simple,Profile.Fits,inactive inactive' x]

/-- Lemma 3.2 on the finite-field RAM. No advice or decoder is an input. -/
theorem deterministicP (C N : ℕ) (x : Input N) :
    ((run C x).bit = true ↔ fGS C x) ∧ (run C x).profile.time ≤ 10000*(N+1)^11 := by
  obtain ⟨h,e,f⟩ := main (C := C) x
  exact ⟨h,by simpa only [e] using Profile.polynomial f⟩

end Machine
end Sudan
