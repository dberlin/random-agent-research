module

public import GrowingBudget
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith

@[expose] public section
namespace GrowingBudget
open Finset

abbrev Input (m : ℕ) := Fin m → Bool
abbrev Test (m : ℕ) := Fin m × Bool

noncomputable def digits (m : ℕ) : Fin (2^m) ≃ Input m :=
  Equiv.ofBijective (fun t i => t.val.testBit i.val) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_, by simp [Input]⟩
    intro a b h
    have e : BitVec.ofNatLT a.val a.isLt = BitVec.ofNatLT b.val b.isLt := by
      apply BitVec.eq_of_getLsbD_eq
      exact fun i hi => congrFun h ⟨i,hi⟩
    exact Fin.ext (congrArg BitVec.toNat e))

noncomputable def value {m : ℕ} (x : Input m) : ℕ := 2^m + ((digits m).symm x).val

/-- States are numbered in a topological order. A `none` edge is free. -/
structure Program (m N : ℕ) where
  source : Fin N
  sink : Fin N
  edge : Fin N → Option (Test m) → Fin N → Prop
  dag : ∀ a l b, edge a l b → a < b

namespace Program
variable {m N : ℕ} (P : Program m N)

/-- A path between two cut nodes, labelled by exactly the tests incurred. -/
inductive Path : Fin N → Fin N → List (Test m) → Prop where
  | nil (a) : Path a a []
  | free {a b c l} : P.edge a none b → Path b c l → Path a c l
  | read {a b c l j} : P.edge a (some j) b → Path b c l → Path a c (j::l)

def Hits (x : Input m) (l : List (Test m)) := ∀ j ∈ l, x j.1 = j.2

def Accept (T : ℕ) (x : Input m) :=
  ∃ l, P.Path P.source P.sink l ∧ Hits x l ∧ l.length ≤ T

noncomputable def accepted (T : ℕ) : Finset (Input m) := by
  classical
  exact univ.filter (P.Accept T)

@[simp] theorem mem_accepted {x : Input m} {T : ℕ} : x ∈ P.accepted T ↔ P.Accept T x := by
  classical
  simp [accepted]

variable {P} {a b c : Fin N} {l l' : List (Test m)}

theorem Path.append (h : P.Path a b l) (h' : P.Path b c l') : P.Path a c (l ++ l') := by
  induction h with
  | nil => exact h'
  | free edge _ ih => exact .free edge (ih h')
  | read edge _ ih => exact .read edge (ih h')

theorem Path.split (h : P.Path a b l) (k : ℕ) (hk : k ≤ l.length) :
    ∃ v, P.Path a v (l.take k) ∧ P.Path v b (l.drop k) := by
  induction h generalizing k with
  | nil a => exact ⟨a, by simp; exact .nil _, by simp; exact .nil _⟩
  | free edge _ ih =>
    obtain ⟨v,l₁,l₂⟩ := ih k hk
    exact ⟨v, .free edge l₁, l₂⟩
  | @read a b c l j edge rest ih =>
    cases k with
    | zero => exact ⟨a, .nil _, .read edge rest⟩
    | succ k =>
      obtain ⟨v,l₁,l₂⟩ := ih k (by simpa using hk)
      exact ⟨v, .read edge l₁, l₂⟩

/-- Ordered test quotas, each bounded by `w`, determined by total length alone. -/
def quota (w t i : ℕ) := min w (t - i*w)

theorem quota_succ (w t i : ℕ) : quota w t (i+1) = quota w (t-w) i := by
  simp [quota, Nat.add_mul, Nat.sub_sub, Nat.add_comm]

variable (P)

def Fits {r : ℕ} (w t : ℕ) (v : Fin (r+1) → Fin N) (x : Input m) :=
  ∀ i : Fin r, ∃ l, P.Path (v i.castSucc) (v i.succ) l ∧ Hits x l ∧
    l.length = quota w t i

variable {P}

theorem cut {x : Input m} {w : ℕ} (h : P.Path a b l) (hit : Hits x l)
    (r : ℕ) (hr : 0 < r) (hl : l.length ≤ r*w) :
    ∃ v : Fin (r+1) → Fin N, v 0 = a ∧ v (Fin.last r) = b ∧ P.Fits w l.length v x := by
  induction r generalizing a l with
  | zero => omega
  | succ r ih =>
    by_cases hz : r = 0
    · subst r
      refine ⟨Fin.cons a (fun _ => b), by simp, by simp, ?_⟩
      intro i
      have hi : i = 0 := by omega
      subst i
      refine ⟨l, ?_, hit, ?_⟩
      · simpa using h
      · simpa [quota] using (show l.length ≤ w by simpa using hl)
    let k := min w l.length
    obtain ⟨u,h₁,h₂⟩ := h.split k (min_le_right ..)
    have len : (l.drop k).length = l.length - w := by simp [k]; omega
    have rest : (l.drop k).length ≤ r*w := by rw [len]; rw [Nat.succ_mul] at hl; omega
    obtain ⟨v,ha,hb,hv⟩ := ih h₂ (fun j hj => hit j (List.mem_of_mem_drop hj)) (by omega) rest
    rw [len] at hv
    refine ⟨Fin.cons a v, by simp, by simpa using hb, ?_⟩
    intro i
    cases i using Fin.cases with
    | zero =>
      refine ⟨l.take k, ?_, fun j hj => hit j (List.mem_of_mem_take hj), ?_⟩
      · simpa [ha] using h₁
      · simp [quota, k]
    | succ i => simpa only [← Fin.succ_castSucc, Fin.cons_succ, Fin.val_succ, quota_succ] using hv i

theorem glue {r w t : ℕ} {v : Fin (r+1) → Fin N} {x : Input m} (h : P.Fits w t v x) :
    ∃ l, P.Path (v 0) (v (Fin.last r)) l ∧ Hits x l ∧ l.length ≤ t := by
  induction r generalizing t with
  | zero => exact ⟨[], .nil _, by simp [Hits], Nat.zero_le _⟩
  | succ r ih =>
    obtain ⟨l,hp,hh,hl⟩ := h 0
    have ht : P.Fits w (t-w) (fun i => v i.succ) x := by
      intro i
      simpa only [← Fin.succ_castSucc, Fin.val_succ, quota_succ] using h i.succ
    obtain ⟨ll,hp',hh',hl'⟩ := ih ht
    refine ⟨l ++ ll, hp.append hp', ?_, ?_⟩
    · intro j hj
      exact (List.mem_append.mp hj).elim (hh j) (hh' j)
    · simp [quota] at hl
      rw [List.length_append, hl]; omega

/-- One marked path per accepted point suffices. The estimate charges even
both endpoints; `t` records the common number of tests, not the edge count. -/
theorem common_cut (P : Program m N) {T r w : ℕ} (hr : 0 < r) (hw : T ≤ r*w)
    (hne : (P.accepted T).Nonempty) :
    ∃ (t : ℕ) (v : Fin (r+1) → Fin N) (H : Finset (Input m)),
      t ≤ T ∧ v 0 = P.source ∧ v (Fin.last r) = P.sink ∧
      (∀ x ∈ H, P.Fits w t v x) ∧
      (P.accepted T).card ≤ ((T+1) * N^(r+1)) * H.card := by
  classical
  let C := Fin (T+1) × (Fin (r+1) → Fin N)
  have chooseCuts : ∀ x : Input m, ∃ c : C, x ∈ P.accepted T →
      c.2 0 = P.source ∧ c.2 (Fin.last r) = P.sink ∧ P.Fits w c.1 c.2 x := by
    intro x
    by_cases h : x ∈ P.accepted T
    · obtain ⟨l,hp,hh,hl⟩ := (P.mem_accepted).mp h
      obtain ⟨v,ha,hb,hfit⟩ := cut hp hh r hr (hl.trans hw)
      exact ⟨(⟨l.length, Nat.lt_succ_of_le hl⟩,v), fun _ => ⟨ha,hb,hfit⟩⟩
    · exact ⟨(0, fun _ => P.source), fun hx => (h hx).elim⟩
  choose assign hassign using chooseCuts
  obtain ⟨c,hc,hbig⟩ := fix_mask (P.accepted T) ((P.accepted T).image assign) assign
    (fun x hx => mem_image_of_mem assign hx) (hne.image assign)
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
  obtain ⟨ha,hb,_⟩ := hassign x hx
  refine ⟨(assign x).1,(assign x).2,_,Nat.le_of_lt_succ (assign x).1.isLt,ha,hb,?_,
    hbig.trans (Nat.mul_le_mul_right _ ?_)⟩
  · intro y hy
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    rw [← he]
    exact (hassign y hy).2.2
  · simpa [C,Fintype.card_fun] using card_le_univ ((P.accepted T).image assign)

/-- A segment may be copied to any input differing only in positions in `A`. -/
def Avoids (P : Program m N) (u v : Fin N) (q : ℕ) (A : Finset (Fin m)) (x : Input m) :=
  ∃ l, P.Path u v l ∧ Hits x l ∧ l.length = q ∧ ∀ j ∈ l, j.1 ∉ A

theorem Avoids.transfer {q : ℕ} {A : Finset (Fin m)} {x y : Input m}
    (h : P.Avoids a b q A x) (eq : ∀ i ∉ A, y i = x i) :
    ∃ l, P.Path a b l ∧ Hits y l ∧ l.length = q := by
  obtain ⟨l,hp,hh,hl,ha⟩ := h
  exact ⟨l,hp,fun j hj => (eq j.1 (ha j hj)).trans (hh j hj),hl⟩

/-- Red and white paths may come from different inputs. No determinism
or restriction on repeated tests is required. -/
theorem splice {r w t T : ℕ} {v : Fin (r+1) → Fin N} (hs : v 0 = P.source)
    (he : v (Fin.last r) = P.sink) (ht : t ≤ T) (R : Finset (Fin r))
    {A B : Finset (Fin m)} {x y z : Input m}
    (red : ∀ i ∈ R, P.Avoids (v i.castSucc) (v i.succ) (quota w t i) B x)
    (white : ∀ i ∉ R, P.Avoids (v i.castSucc) (v i.succ) (quota w t i) A y)
    (hx : ∀ i ∉ B, z i = x i) (hy : ∀ i ∉ A, z i = y i) : P.Accept T z := by
  have h : P.Fits w t v z := by
    intro i
    by_cases hi : i ∈ R
    · exact (red i hi).transfer hx
    · exact (white i hi).transfer hy
  obtain ⟨l,hp,hh,hl⟩ := glue h
  rw [hs,he] at hp
  exact ⟨l,hp,hh,hl.trans ht⟩

#print axioms common_cut
#print axioms splice
end Program
end GrowingBudget
