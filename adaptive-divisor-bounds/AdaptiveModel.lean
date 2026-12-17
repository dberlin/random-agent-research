module
public import Exceptional
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace AdaptiveDivisorBounds
open Finset GrowingBudget Real
open scoped Classical

/-- A length-specific layered program. A leading-bit query is implemented by
identical successors. Earlier halts can use absorbing states. -/
structure BP (m W : ℕ) where
  start : Fin W
  query : ℕ → Fin W → Fin m
  next : ℕ → Fin W → Bool → Fin W
  output : Fin W → Bool

variable {m W r w T : ℕ}

/-- A forest with a fixed tuple of boundary states. `read` includes the
oblivious scan. `transfer` is required even off the accepting set. -/
structure Forest (m r w : ℕ) where
  read : Input m → Fin r → Finset (Fin m)
  pass : Input m → Fin r → Prop
  width : ∀ x j, (read x j).card ≤ w
  covers : ∀ x i, ∃ j, i ∈ read x j
  transfer : ∀ x y j, (∀ i ∈ read x j, y i = x i) →
    read y j = read x j ∧ (pass y j ↔ pass x j)

namespace BP
variable (P : BP m W)

def run (x : Input m) : ℕ → Fin W
  | 0 => P.start
  | t+1 => P.next t (run x t) (x (P.query t (run x t)))

def accepted (T : ℕ) := univ.filter fun x => P.output (P.run x T) = true

@[simp] theorem mem_accepted {x : Input m} : x ∈ P.accepted T ↔ P.output (P.run x T) = true := by
  simp [accepted]

/-- Execute one piece with a prescribed start, ignoring the first `m` answers
and freezing after the deadline. -/
def localRun (T t : ℕ) (a : Fin W) (x : Input m) : ℕ → Fin W
  | 0 => a
  | i+1 => let b := localRun T t a x i
           if m ≤ t+i ∧ t+i < m+T then
             P.next (t+i-m) b (x (P.query (t+i-m) b)) else b

def probe (t : ℕ) (a : Fin W) : Fin m :=
  if h : t < m then ⟨t,h⟩ else P.query (t-m) a

def boundary (T w : ℕ) (x : Input m) (i : ℕ) := P.run x (min (i*w-m) T)

theorem local_correct (T w : ℕ) (x : Input m) (j i : ℕ) :
    P.localRun T (j*w) (P.boundary T w x j) x i = P.run x (min (j*w+i-m) T) := by
  induction i with
  | zero => simp [localRun,boundary]
  | succ i ih =>
    rw [localRun, ih]
    split
    · rw [show min (j*w+i.succ-m) T = (j*w+i-m)+1 by omega,
        show min (j*w+i-m) T = j*w+i-m by omega, run]
    · rw [show min (j*w+i.succ-m) T = min (j*w+i-m) T by omega]

def piece (T w : ℕ) (v : Fin r → Fin W) (j : Fin r) (x : Input m) :=
  P.localRun T (j.val*w) (v j) x

def cuts (T w : ℕ) (x : Input m) (j : Fin r) := P.boundary T w x j

def forest (T w : ℕ) (v : Fin r → Fin W) (fit : m+T ≤ r*w) : Forest m r w where
  read x j := (range w).image fun i => P.probe (j.val*w+i) (P.piece T w v j x i)
  pass x j := (j.val = 0 → v j = P.start) ∧
    (if h : j.val+1 < r then P.piece T w v j x w = v ⟨_,h⟩
    else P.output (P.piece T w v j x w) = true)
  width x j := card_image_le.trans (card_range _).le
  covers x i := by
    have hw : 0 < w := Nat.pos_of_mul_pos_left
      ((Nat.zero_lt_of_lt i.isLt).trans_le ((Nat.le_add_right _ _).trans fit))
    have hi : i.val / w < r := (Nat.div_lt_iff_lt_mul hw).mpr (by omega)
    refine ⟨⟨_,hi⟩,mem_image.mpr ⟨i.val % w,mem_range.mpr (Nat.mod_lt _ hw),?_⟩⟩
    simp only [probe, Nat.div_add_mod' i.val w, dite_eq_left i.isLt]
  transfer x y j h := by
    have run_eq (i : ℕ) (hi : i ≤ w) : P.piece T w v j y i = P.piece T w v j x i := by
      induction i with
      | zero => rfl
      | succ i ih =>
        have eq := ih (by omega)
        have bit := h _ (mem_image_of_mem _ (mem_range.mpr (show i < w by omega)))
        unfold piece at *
        rw [localRun,localRun,eq]
        split
        · rw [probe,dite_eq_right (by omega)] at bit
          rw [bit]
        · rfl
    constructor
    · exact image_congr fun i hi => by rw [run_eq i (mem_range.mp hi).le]
    · rw [run_eq w le_rfl]

theorem forest_exact (hr : 0 < r) (fit : m+T ≤ r*w) (v : Fin r → Fin W) (x : Input m) :
    (∀ j, (P.forest T w v fit).pass x j) ↔ v = P.cuts T w x ∧ x ∈ P.accepted T := by
  have final (j : Fin r) (h : v j = P.boundary T w x j) :
      P.piece T w v j x w = P.boundary T w x (j.val+1) := by
    unfold piece
    rw [h,local_correct]
    simp [boundary,Nat.succ_mul]
  have last (j : Fin r) (hj : ¬ j.val+1 < r) : P.boundary T w x (j.val+1) = P.run x T := by
    rw [show j.val+1 = r by omega, boundary,min_eq_right (by omega)]
  obtain _ | r := r
  · omega
  simp only [forest]
  constructor
  · intro h
    have hv (j : Fin (r+1)) : v j = P.boundary T w x j := by
      induction j using Fin.induction with
      | zero => simpa [boundary,run] using (h 0).1 rfl
      | succ j ih =>
        have he := (h j.castSucc).2
        rw [dite_eq_left (show j.castSucc.val+1 < r+1 from j.succ.isLt),final _ ih] at he
        exact he.symm
    refine ⟨funext hv,?_⟩
    let j := Fin.last r
    have hj : ¬j.val+1 < r+1 := by simp [j]
    have he := (h j).2
    rw [dite_eq_right hj,final _ (hv j),last j hj] at he
    exact P.mem_accepted.mpr he
  · rintro ⟨rfl,hx⟩ j
    constructor
    · intro h; simp [cuts,boundary,h,run]
    · rw [final j rfl]
      split
      · rfl
      · rename_i hj; rw [last j hj]; exact P.mem_accepted.mp hx

end BP

namespace Forest
variable (F : Forest m r w)

def readers (x : Input m) (i : Fin m) := univ.filter fun j => i ∈ F.read x j

theorem readers_pos (x : Input m) (i : Fin m) : 0 < (F.readers x i).card := by
  obtain ⟨j,hj⟩ := F.covers x i
  exact card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩

theorem total (x : Input m) : ∑ i, (F.readers x i).card ≤ r*w := by
  simp only [readers,card_filter]
  rw [sum_comm]
  apply le_trans (b := ∑ _ : Fin r, w)
  · apply sum_le_sum
    intro j _
    simpa [← card_filter] using F.width x j
  · simp
end Forest
end AdaptiveDivisorBounds
