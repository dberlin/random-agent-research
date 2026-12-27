module
public import SudanPluck
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Sudan
variable {V : Type}

/-- The inclusion-probability profile of a random subset. -/
def Spread (X : Law (Finset V)) (m : ℕ) (q : ℕ → ℝ) :=
  ∀ A : Finset V, A.card ≤ m → X.pr (fun x => A ⊆ x) ≤ q A.card

namespace DNF

def short (D : DNF V) (k : ℕ) := D.supp.filter fun A => A.card ≤ k
def terms (D : DNF V) (k : ℕ) (x : Finset V) := (D.short k).filter (· ⊆ x)

theorem short_empty (D : DNF V) (k : ℕ) : ∅ ∈ D.short k := by
  simp [short,D.empty]

theorem active (D : DNF V) (k : ℕ) (x : Finset V) : (D.terms k x).Nonempty :=
  ⟨∅,mem_filter.mpr ⟨D.short_empty k,empty_subset _⟩⟩

def best (D : DNF V) (k : ℕ) (x : Finset V) : ℝ :=
  (D.terms k x).sup' (D.active k x) D.val

theorem best_mono (D : DNF V) (k : ℕ) : Monotone (D.best k) := by
  intro x y h
  apply Finset.sup'_le
  intro A ha
  obtain ⟨a,b⟩ := mem_filter.mp ha
  exact Finset.le_sup' D.val (mem_filter.mpr ⟨a,b.trans h⟩ : A ∈ D.terms k y)

def truncate (D : DNF V) (k : ℕ) : DNF V where
  supp := D.short k
  empty := D.short_empty k
  val := D.best k
  mono := D.best_mono k
  witness x := by
    obtain ⟨A,ha,he⟩ := exists_mem_eq_sup' (D.active k x) D.val
    obtain ⟨a,b⟩ := mem_filter.mp ha
    refine ⟨A,a,b,le_antisymm ?_ (D.best_mono k b)⟩
    exact he.le.trans (Finset.le_sup' D.val (mem_filter.mpr ⟨a,Subset.refl _⟩ : A ∈ D.terms k A))

theorem truncate_le (D : DNF V) (k : ℕ) : (D.truncate k).val ≤ D.val := by
  intro x
  change (D.terms k x).sup' (D.active k x) D.val ≤ D.val x
  exact Finset.sup'_le (D.active k x) D.val fun _ h => D.mono (mem_filter.mp h).2

theorem truncate_width (D : DNF V) (k : ℕ) : (D.truncate k).Width k :=
  fun _ h => (mem_filter.mp h).2

theorem Thin.truncate {D : DNF V} {L : ℕ → ℝ} (h : D.Thin L) (k : ℕ) :
    (D.truncate k).Thin L := by
  intro j
  refine le_trans ?_ (h j)
  exact_mod_cast card_le_card (show (D.truncate k).layer j ⊆ D.layer j from fun _ ha =>
    mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp ha).1).1,(mem_filter.mp ha).2⟩)

/-- Union bound layer by layer. The profile can depend on the layer; no
product assumption on the positive distribution is used. -/
theorem Thin.cover {D : DNF V} {L q : ℕ → ℝ} {X : Law (Finset V)} {m : ℕ}
    (h : D.Thin L) (sp : Spread X m q) (pos : ∀ i, 0 ≤ q i)
    (I : Finset ℕ) (top : ∀ j ∈ I, j ≤ m) {P : Finset V → Prop}
    (cov : ∀ x, P x → ∃ A ∈ D.supp, A.card ∈ I ∧ A ⊆ x) :
    X.pr P ≤ ∑ j ∈ I, L j * q j := by
  refine (X.union I (fun j x => ∃ A ∈ D.layer j, A ⊆ x) ?_).trans (sum_le_sum ?_)
  · intro x hx
    obtain ⟨A,ha,ci,sub⟩ := cov x hx
    exact ⟨A.card,ci,A,mem_filter.mpr ⟨ha,rfl⟩,sub⟩
  · intro j hj
    refine (X.union (D.layer j) (fun A x => A ⊆ x) (fun _ z => z)).trans ?_
    calc
      _ ≤ ∑ _A ∈ D.layer j, q j := by
        apply sum_le_sum
        intro A ha
        have eq := (mem_filter.mp ha).2
        exact (sp A (eq.le.trans (top j hj))).trans_eq (congrArg q eq)
      _ = ((D.layer j).card : ℝ) * q j := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (h j) (pos j)

/-- Lemma 4.2(2). -/
theorem truncate_error {D : DNF V} {k m : ℕ} {L q : ℕ → ℝ} {X : Law (Finset V)}
    (w : D.Width m) (h : D.Thin L) (sp : Spread X m q) (pos : ∀ i, 0 ≤ q i) :
    X.pr (fun x => (D.truncate k).val x < D.val x) ≤ ∑ j ∈ Ioc k m, L j * q j := by
  apply h.cover sp pos _ (fun _ hj => (mem_Ioc.mp hj).2)
  intro x hx
  obtain ⟨A,ha,sub,eq⟩ := D.witness x
  refine ⟨A,ha,mem_Ioc.mpr ⟨?_,w A ha⟩,sub⟩
  by_contra! he
  have mem : A ∈ D.terms k x := mem_filter.mpr ⟨mem_filter.mpr ⟨ha,he⟩,sub⟩
  exact hx.not_ge (eq.le.trans (Finset.le_sup' D.val mem))

theorem no_empty {D : DNF V} {k m : ℕ} {L q : ℕ → ℝ} {X : Law (Finset V)}
    (w : D.Width k) (h : D.Thin L) (sp : Spread X m q) (pos : ∀ i, 0 ≤ q i)
    (hk : k ≤ m) {τ : ℝ} (hτ : D.val ∅ < τ) :
    X.pr (fun x => τ ≤ D.val x) ≤ ∑ j ∈ Ioc 0 k, L j * q j := by
  apply h.cover sp pos _ (fun _ hj => (mem_Ioc.mp hj).2.trans hk)
  intro x hx
  obtain ⟨A,ha,sub,eq⟩ := D.witness x
  refine ⟨A,ha,mem_Ioc.mpr ⟨card_pos.mpr (nonempty_iff_ne_empty.mpr ?_),w A ha⟩,sub⟩
  rintro rfl
  exact hτ.not_ge (hx.trans_eq eq)

theorem mass_le {D : DNF V} {k : ℕ} (h : D.Width k) : D.mass ≤ k * D.supp.card := by
  calc
    _ ≤ ∑ _A ∈ D.supp, k := sum_le_sum h
    _ = _ := by simp [mul_comm]

end DNF
end Sudan
