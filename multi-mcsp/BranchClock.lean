module

public import BranchCount

@[expose] public section
noncomputable section
namespace Multi.UnorderedGap.Branch
open Exec CoverScan TM SignedRepair

/-- A request can be made before a final layer has been filled. Widths
    are measured against the overall construction budget, not the
    potentially much smaller number of successful pairs. -/
structure Request where
  s : ℕ
  n : ℕ
  d : ℕ
  t : ℕ
  log : List Entry
  ns : n ≤ s
  ds : d ≤ s
  ts : t ≤ s
  ls : log.length ≤ s

def Request.raw (x : Request) := word x.n x.d x.t x.log

lemma packed_bound : Bound Request.s (fun x => x.raw.length) := by
  have s := Bound.input Request.s
  exact ((((Bound.const 4).mul (s.mul s)).add ((Bound.const 5).mul s)).add (.const 5)).mono
    fun x => word_bound x.ns x.ds x.ts x.ls

/-- The running cost of any path, summing the full candidate matrix at
    every step. This includes prefixes of length zero and rejected bits. -/
def spend (w : Writer) (x : Request) :=
  (w.run (wordEnv x.raw)).2 + bitCost (w.words (wordEnv x.raw))

lemma per_call {w : Writer} (h : Charged w) : Bound Request.s (spend w) := by
  obtain ⟨p,hp,b⟩ := h
  exact (packed_bound.comp (hp.add hp)).mono fun x => Nat.add_le_add (b x.raw).1 (b x.raw).2.1

lemma calls {w : Writer} (h : Charged w) :
    ∃ p, Poly p ∧ ∀ (s : ℕ) (xs : List Request), xs.length ≤ s →
      (∀ x ∈ xs, x.s = s) → (xs.map (spend w)).sum ≤ p s := by
  obtain ⟨q,hq,b⟩ := per_call h
  refine ⟨_,Poly.arg.mul hq,fun s xs len same => ?_⟩
  refine le_trans ?_ (Nat.mul_le_mul_right (q s) len)
  clear len
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨eq,rest⟩ := List.forall_mem_cons.mp same
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    have le := b x
    rw [eq] at le
    exact Nat.add_le_add (ih rest) le

/-- Every snapshot, including an incomplete last layer, is priced in its
    actual one-tape input representation. The same writer works for every
    choice of parameters. -/
theorem polynomial_choices : ∃ w : Writer, Correct w ∧ Charged w ∧
    (∃ p, Poly p ∧ ∀ (s : ℕ) (xs : List Request), xs.length ≤ s →
      (∀ x ∈ xs, x.s = s) → (xs.map (spend w)).sum ≤ p s) ∧
    ∃ (Q A : Type) (_ : Finite Q) (_ : Finite A) (M : OneTape Q A) (p : ℕ → ℕ),
      Poly p ∧ M.Deterministic ∧ (∀ (c : OneTape.Cfg Q A) b, M.accept c.q = true → M.step c b = c) ∧
      ∀ x : Request, ∃ k ≤ p x.s, ∃ c, M.Run (M.initial x.raw) k c ∧ M.accept c.q = true ∧
        ∀ i, M.output (c.tape i) = (emitted w x.raw)[i]? := by
  obtain ⟨w,⟨Q,A,q,a,M,p,hp,det,halt,out⟩,h,ok⟩ := scanner
  obtain ⟨r,hr,clock⟩ := packed_bound.comp hp
  refine ⟨w,ok,h,calls h,Q,A,q,a,M,r,hr,det,halt,fun x => ?_⟩
  obtain ⟨k,le,run⟩ := out x.raw
  exact ⟨k,le.trans (clock x),run⟩

end Multi.UnorderedGap.Branch
