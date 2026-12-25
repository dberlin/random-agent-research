module

public import JointPacked
public import JointAugment
public import JointRoot

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint
open Classical Finset

variable {m t q M : ℕ} {V K J : Type} [Fintype V] [Field K] [Fintype J] [LinearOrder J]
  {idx : Fin m → V → ℕ} {f : Table (Fin m) V K}
  {G : System (univ : Finset (Fin m)) V K t} {e : (Fin m → V) ≃ J}
  {z : Fin m → V}

/-- A normal relation may contain one point outside the ambient pivots.
Only this point, not the rest of the support, needs an input width bound. -/
theorem ambient_bound (hm : 2 ≤ m) (hq : 0 < q) (hM : 0 < M) (count : m^m ≤ M)
    (pos : ∀ a u, 0 < idx a u) (inj : ∀ a, Function.Injective (idx a))
    (gap : ∀ a v i, 0 < i → i ≤ idx a v → ∃ w, idx a w = i)
    (size : t ≤ q) (fixed : ∀ j, (G.D j).card + 2 ≤ m)
    (kill : KillsProper G f) (down : Down idx (pivots G e))
    (supp : ∀ x, f x ≠ 0 → x = z ∨ x ∈ pivots G e) (good : FitsWidths idx q M z) :
    (∀ x, f x ≠ 0 → FitsWidths idx q M x) ∧
      ∀ (P : Fin m → Prop) [DecidablePred P], (cutMatrix P f).rank ≤ M * limit q M (m-1) := by
  have base (x) (hx : f x ≠ 0) : ∃ a, idx a (x a) ≤ Nat.sqrt q := by
    rcases supp x hx with rfl | hit
    · obtain ⟨a,ha⟩ := card_pos.mp (good ⟨0,by omega⟩)
      exact ⟨a,(mem_filter.mp ha).2⟩
    · exact root_axis hm gap size fixed down hit
  have pack := ambient_packed hq hM count pos inj gap size kill down supp good base
  exact ⟨pack,fun P _ => table_cut_rank hq hM (by omega) pos inj count pack
    (system_tested gap size kill down supp) P⟩

/-- A single downset controls every class in the quotient simultaneously. -/
theorem quotient_probe (hm : 2 ≤ m) (hq : 0 < q) (hM : 0 < M) (count : m^m ≤ M)
    (pos : ∀ a u, 0 < idx a u) (inj : ∀ a, Function.Injective (idx a))
    (gap : ∀ a v i, 0 < i → i ≤ idx a v → ∃ w, idx a w = i)
    (size : t ≤ q) (fixed : ∀ j, (G.D j).card + 2 ≤ m)
    {W : Submodule K (Table (Fin m) V K)} (sub : W ≤ G.space) (proper : IncludesProper G W)
    (u : Table (Fin m) V K) (mem : u ∈ G.space) (hu : u ∉ W)
    (down : Down idx (pivots G e)) :
    ∃ f : Table (Fin m) V K, (∀ v ∈ W, (∑ x, f x * v x) = 0) ∧ (∑ x, f x * u x) = 1 ∧
      (∀ x, f x ≠ 0 → FitsWidths idx q M x) ∧
      ∀ (P : Fin m → Prop) [DecidablePred P], (cutMatrix P f).rank ≤ M * limit q M (m-1) := by
  obtain ⟨f,kill,supp,zero,one⟩ := separator G e sub proper u mem hu
  have point : ∃ x, f x ≠ 0 := by
    by_contra! h
    simp [h] at one
  obtain ⟨x,_⟩ := point
  choose z hz using fun a => gap a (x a) 1 Nat.one_pos (pos a _)
  have good : FitsWidths idx q M z := by
    intro i
    rw [order_count_iff,hz]
    exact (Nat.sqrt_pos.mpr hq).trans_le (monotone_width hq hM (Nat.zero_le i.val))
  refine ⟨f,zero,one,?_⟩
  exact ambient_bound hm hq hM count pos inj gap size fixed kill down (fun y hy => Or.inr (supp y hy)) good

/-- The new target is fully fixed; its pivot need not be supplied. -/
theorem ambient_probe (hm : 2 ≤ m) (hM : 0 < M) (count : m^m ≤ M)
    (pos : ∀ a u, 0 < idx a u) (inj : ∀ a, Function.Injective (idx a))
    (gap : ∀ a v i, 0 < i → i ≤ idx a v → ∃ w, idx a w = i)
    (size : t < q) (fixed : ∀ j, (G.D j).card + 2 ≤ m)
    (u : Table (Fin m) V K) (hu : u ∉ G.space)
    (down : Down idx (pivots (G.pencil u (on_univ u)) e)) :
    ∃ f : Table (Fin m) V K, (∀ v ∈ G.space, (∑ x, f x * v x) = 0) ∧ (∑ x, f x * u x) = 1 ∧
      (∀ x, f x ≠ 0 → FitsWidths idx q M x) ∧
      ∀ (P : Fin m → Prop) [DecidablePred P], (cutMatrix P f).rank ≤ M * limit q M (m-1) := by
  refine quotient_probe hm (by omega) hM count pos inj gap (show t+1 ≤ q from size)
    (pencil_fixed hm fixed u) ?_ (pencil_proper G u) u ?_ hu down
  · rw [pencil_space]
    exact le_sup_left
  · rw [pencil_space]
    exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton u))

/-- No member of the original space can agree with the target throughout
the same predetermined region. -/
theorem region_detects (hm : 2 ≤ m) (hM : 0 < M) (count : m^m ≤ M)
    (pos : ∀ a u, 0 < idx a u) (inj : ∀ a, Function.Injective (idx a))
    (gap : ∀ a v i, 0 < i → i ≤ idx a v → ∃ w, idx a w = i)
    (size : t < q) (fixed : ∀ j, (G.D j).card + 2 ≤ m)
    (u : Table (Fin m) V K) (down : Down idx (pivots (G.pencil u (on_univ u)) e))
    (v : Table (Fin m) V K) (hv : v ∈ G.space)
    (eq : ∀ x, FitsWidths idx q M x → u x = v x) : u ∈ G.space := by
  by_contra hu
  obtain ⟨f,zero,one,fit,_⟩ := ambient_probe hm hM count pos inj gap size fixed u hu down
  apply one_ne_zero (α:=K)
  rw [← one,← zero v hv]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : f x = 0
  · simp [h]
  · rw [eq x (fit x h)]

#check ambient_bound
#print axioms ambient_bound
#check quotient_probe
#print axioms quotient_probe
#check ambient_probe
#print axioms ambient_probe
#check region_detects
#print axioms region_detects
end SliceCore.Block.Joint
