module

public import CubeDegree
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
noncomputable section
namespace PartialComposition.Pattern.Private
open Finset
variable {X Y : Type} {c : ℕ}

/-- Each internal node communicates one bit. Its speaker may depend on
    the transcript, and the designated output party may stop early. The
    local view includes that party's whole private tape. -/
inductive Protocol (X Y : Type) : ℕ → Type where
  | left {c : ℕ} (answer : X → Bool) : Protocol X Y c
  | right {c : ℕ} (answer : Y → Bool) : Protocol X Y c
  | askLeft {c : ℕ} (send : X → Bool) (yes no : Protocol X Y c) : Protocol X Y (c+1)
  | askRight {c : ℕ} (send : Y → Bool) (yes no : Protocol X Y c) : Protocol X Y (c+1)

def Protocol.run : {c : ℕ} → Protocol X Y c → X → Y → Bool
  | _, .left a, x, _ => a x
  | _, .right b, _, y => b y
  | _, .askLeft s l r, x, y => if s x then l.run x y else r.run x y
  | _, .askRight s l r, x, y => if s y then l.run x y else r.run x y

/-- Signed leaf factors, bounded coordinate by coordinate. -/
def Expansion (c : ℕ) (f : X → Y → ℝ) : Prop :=
  ∃ (D : Type) (_ : Fintype D), Fintype.card D ≤ 2^c ∧
    ∃ (u : D → X → ℝ) (v : D → Y → ℝ), (∀ i x, |u i x| ≤ 1) ∧
      (∀ i y, |v i y| ≤ 1) ∧ ∀ x y, f x y = ∑ i, u i x * v i y

variable {f g : X → Y → ℝ}

lemma Expansion.swap (h : Expansion c f) : Expansion c (fun y x => f x y) := by
  obtain ⟨D,inst,le,u,v,hu,hv,e⟩ := h
  refine ⟨D,inst,le,v,u,hv,hu,fun y x => (e x y).trans ?_⟩
  exact sum_congr rfl fun _ _ => mul_comm _ _

private lemma leaf (a : X → Bool) : Expansion c (fun x (_ : Y) => sgn (a x)) := by
  refine ⟨Unit,inferInstance,by rw [Fintype.card_unit]; exact Nat.one_le_pow _ _ (by decide),
    fun _ x => sgn (a x),fun _ _ => 1,fun _ _ => (abs_sgn _).le,
    fun _ _ => by rw [abs_one],fun x _ => ?_⟩
  rw [Fintype.sum_unique,mul_one]

lemma Expansion.branch (s : X → Bool) (h : Expansion c f) (k : Expansion c g) :
    Expansion (c+1) (fun x y => if s x then f x y else g x y) := by
  obtain ⟨D,i,ld,u,v,hu,hv,e⟩ := h
  obtain ⟨E,j,le,a,b,ha,hb,z⟩ := k
  refine ⟨D ⊕ E,inferInstance,?_,
    Sum.elim (fun d x => if s x then u d x else 0) (fun d x => if s x then 0 else a d x),
    Sum.elim v b,?_,?_,?_⟩
  · rw [Fintype.card_sum,pow_succ,mul_two]
    exact Nat.add_le_add ld le
  · rintro (d|d) x
    · change |if s x then u d x else 0| ≤ 1
      split
      · exact hu _ _
      · simp
    · change |if s x then 0 else a d x| ≤ 1
      split
      · simp
      · exact ha _ _
  · rintro (d|d) y
    · exact hv d y
    · exact hb d y
  · intro x y
    rw [Fintype.sum_sum_type]
    by_cases p : s x = true
    · simpa only [Sum.elim_inl,Sum.elim_inr,ite_eq_left p,zero_mul,sum_const_zero,add_zero] using e x y
    · simpa only [Sum.elim_inl,Sum.elim_inr,ite_eq_right p,zero_mul,sum_const_zero,zero_add] using z x y

/-- A deterministic protocol on extended views has at most `2^c` leaf
    factors even if the final output is local rather than broadcast. -/
theorem Protocol.expansion (P : Protocol X Y c) : Expansion c (fun x y => sgn (P.run x y)) := by
  induction P with
  | left a => exact leaf a
  | right b => exact (leaf (Y:=X) b).swap
  | askLeft s l r hl hr =>
    simpa only [run,apply_ite sgn] using Expansion.branch s hl hr
  | askRight s l r hl hr =>
    simpa only [run,apply_ite sgn] using (Expansion.branch s hl.swap hr.swap).swap

end PartialComposition.Pattern.Private
