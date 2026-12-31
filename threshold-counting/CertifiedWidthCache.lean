module

public import CertifiedTables
public import CertifiedGrowth

@[expose] public section
namespace ThresholdCounting.Certified.Cache
open Counted ProductPanel

variable {K : Type} (ko : Order K) (U : K → ℕ)

/-- Read the binary range certificate and retain the logarithms in the
same order as `widthStore`. Zero and one both give extra width zero. -/
def prepare : Counted (List (ℕ × ℕ)) :=
  cmapM (fun i => do
    tick (ko.items.length + (extraBits (U i)+1))
    let b ← clog2 (U i) (U i)
    tick 2
    pure (0,b)) ko.items

lemma prepare_val : (prepare ko U).val = ko.items.map fun i => (0,extraBits (U i)) := by
  simp only [prepare,cmapM_val,bind_val,pure_val,clog2_val _ _ le_rfl,extraBits]

lemma store_eq (price : ℕ) : (prepare ko U).val =
    (widthStore ko (fun i => extraBits (U i)) price).val := by
  rw [prepare_val,widthStore_val]

lemma prepare_cost {L : ℕ} (big : 2 ≤ L) (hk : ko.items.length ≤ L)
    (hu : ∀ i, extraBits (U i)+1 ≤ L) : (prepare ko U).cost ≤ L^16 := by
  refine (cmapM_cost _ _ (c:=L+L+(L*(3*opB L)+(2+0))) ?_).trans ?_
  · intro i _
    have bytes := hu i
    have h := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (U i)).le.trans (pow_le_pow_of bytes)
    simp only [bind_cost,pure_cost,tick_cost]
    exact Nat.add_le_add (Nat.add_le_add hk bytes) (Nat.add_le_add
      ((clog2_cost _ _ h).trans (Nat.mul_le_mul_right _ bytes)) le_rfl)
  have : Fact (2 ≤ L) := ⟨big⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw L 1 L 1 0 := ⟨by simp⟩
  have : Pw L 1 ko.items.length 1 0 := ⟨by simpa using hk⟩
  unfold opB
  exact Pw.bound1 L _ big (by decide)

variable [DecidableEq K]

def widths (xs : List (ℕ × ℕ)) (i : K) := (scales ko xs i).2

lemma widths_eq : widths ko (prepare ko U).val = fun i => extraBits (U i) := by
  funext i
  rw [widths,prepare_val,scales_map]

/-- Pay once for computing the width dictionary before passing it to the
original counted continuation. Subsequent reads are still charged there. -/
def withWidths {α : Type} (next : (K → ℕ) → Counted α) : Counted α := do
  let xs ← prepare ko U
  next (widths ko xs)

theorem withWidths_spec {α : Type} (next : (K → ℕ) → Counted α)
    {L : ℕ} (big : 2 ≤ L) (hk : ko.items.length ≤ L) (hu : ∀ i, extraBits (U i)+1 ≤ L) :
    let task := next (fun i => extraBits (U i))
    (withWidths ko U next).val = task.val ∧ (withWidths ko U next).cost ≤ L^16 + task.cost := by
  simp only [withWidths,bind_val,bind_cost,widths_eq]
  exact ⟨True.intro,Nat.add_le_add (prepare_cost ko U big hk hu) le_rfl⟩

end ThresholdCounting.Certified.Cache
