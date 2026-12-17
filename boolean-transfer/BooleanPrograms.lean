module
public import Polar

@[expose] public section
noncomputable section
namespace BooleanTransfer
open Finset
open scoped Classical

/-- Vertices are numbered in topological order. Free and bit-labelled
edges are separate; no restriction on degree, read count, or ambiguity. -/
structure Program (I : Type) (N : ℕ) where
  source : Fin N
  sink : Fin N
  free : Fin N → Fin N → Prop
  test : Fin N → Fin N → I → Bit → Prop
  ordered : ∀ u v, free u v ∨ (∃ i b, test u v i b) → u < v

namespace Program
variable {I J : Type} {N : ℕ} (P : Program I N)

inductive Path (x : I → Bit) : Fin N → Fin N → ℕ → Prop
  | nil (u) : Path x u u 0
  | free {u v w k} : P.free u v → Path x v w k → Path x u w k
  | query {u v w k} : (∃ i, P.test u v i (x i)) → Path x v w k → Path x u w (k+1)

def accepts (T : ℕ) (x : I → Bit) : Prop := ∃ k ≤ T, P.Path x P.source P.sink k

def accepted [Fintype I] [DecidableEq I] (T : ℕ) : Finset (I → Bit) := by
  classical
  exact univ.filter (P.accepts T)

/-- A satisfied constant query becomes both labels on the dummy bit. In
particular it is never replaced by a zero-cost free edge. -/
def fixBits (P : Program (I ⊕ J) N) (j : J → Bit) (dummy : I) : Program I N where
  source := P.source
  sink := P.sink
  free := P.free
  test u v i b := P.test u v (.inl i) b ∨ (i = dummy ∧ ∃ l, P.test u v (.inr l) (j l))
  ordered := by
    rintro u v (h | ⟨i,b,h | ⟨_,l,h⟩⟩)
    · exact P.ordered _ _ (.inl h)
    · exact P.ordered _ _ (.inr ⟨_,_,h⟩)
    · exact P.ordered _ _ (.inr ⟨_,_,h⟩)

theorem fixBits_path (P : Program (I ⊕ J) N) (j : J → Bit) (dummy : I)
    (x : I → Bit) (u v : Fin N) (k : ℕ) :
    (P.fixBits j dummy).Path x u v k ↔ P.Path (Sum.elim x j) u v k := by
  constructor
  · intro h; induction h with
    | nil => exact .nil _
    | free h _ ih => exact .free h ih
    | query h _ ih =>
      refine .query ?_ ih
      obtain ⟨i,hi|⟨_,l,hl⟩⟩ := h
      · exact ⟨.inl i, hi⟩
      · exact ⟨.inr l, hl⟩
  · intro h; induction h with
    | nil => exact .nil _
    | free h _ ih => exact .free h ih
    | query h _ ih =>
      refine .query ?_ ih
      obtain ⟨i|l,h⟩ := h
      · exact ⟨i,.inl h⟩
      · exact ⟨dummy,.inr ⟨rfl,l,h⟩⟩

theorem fixBits_accepts (P : Program (I ⊕ J) N) (j : J → Bit) (dummy : I)
    (x : I → Bit) (T : ℕ) :
    (P.fixBits j dummy).accepts T x ↔ P.accepts T (Sum.elim x j) := by
  simp only [accepts, fixBits_path]; rfl

end Program

/-- Reciprocal of the quantitative rectangle threshold, for integer budgets. -/
def budget (k : ℕ) : ℕ :=
  let d := 2^14 * (k+1)
  let h := 128*d*(8*Nat.clog 2 d+1)^2
  2^(2^(15*h))

/-- Minimal consequence of a dense embedded rectangle; the columns need
not exhaust the second coordinate set. -/
def ContainsRectangle {m : ℕ} (P : Cube m → Prop) : Prop :=
  ∃ (A B : Finset (Fin m)) (U : Finset (Side A)) (V : Finset (Side B)) (b : Cube m),
    Disjoint A B ∧ 256 ≤ A.card ∧ 256*m ≤ A.card*A.card ∧
    2^(A.card - A.card/128) ≤ U.card ∧ 2^(A.card/128 + 2) ≤ V.card ∧
    ∀ u ∈ U, ∀ v ∈ V, P (b + ext0 B v + ext0 A u)

/-- External rectangle input, stated independently of the target polynomial.
Integer exponents round the logarithmic threshold down. -/
def Extraction (m k : ℕ) : Prop :=
  ∀ {N T : ℕ} (P : Program (Fin m) N), 2 ≤ N → T ≤ k*m →
    N * 2^m < (P.accepted T).card * 2^(m/budget k) → ContainsRectangle (P.accepts T)

#print axioms Program.fixBits_accepts
end BooleanTransfer
