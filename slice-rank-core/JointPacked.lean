module

public import JointExclude

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint
open Classical Finset

variable {m t q M : ℕ} {V K J : Type} [Fintype V] [Field K] [Fintype J] [LinearOrder J]
  {idx : Fin m → V → ℕ} {f : Table (Fin m) V K}
  {G : System (univ : Finset (Fin m)) V K t} {e : (Fin m → V) ≃ J}
  {z : Fin m → V}

def FitsWidths (idx : Fin m → V → ℕ) (q M : ℕ) (z : Fin m → V) : Prop :=
  ∀ i : Fin m, i.val+1 ≤ #{a | idx a (z a) ≤ width q M i.val}

/-- Close the grid beyond the known prefix with one sufficiently large
endpoint. No bound on the later positions is used to price this prefix. -/
private theorem padded (hq : 0 < q) (hM : 0 < M) (k : ℕ)
    (known : ∀ i : Fin m, i.val < k → ∀ x, f x ≠ 0 →
      i.val+1 ≤ #{a | idx a (x a) ≤ width q M i.val}) :
    ∃ T : Fin m → ℕ, Monotone T ∧ (∀ i : Fin m, i.val < k → T i = width q M i.val) ∧
      Packed T idx f := by
  let N := univ.sup (fun a => univ.sup (idx a))
  let T := fun i : Fin m => if i.val < k then width q M i.val else max (width q M i.val) N
  refine ⟨T,?_,fun _ h => ite_eq_left h,?_⟩
  · intro i j h
    have le := monotone_width hq hM (show i.val ≤ j.val from h)
    unfold T
    split_ifs <;> omega
  · intro x hx i
    by_cases hi : i.val < k
    · simpa only [T,ite_eq_left hi] using known i hi x hx
    rw [order_count_iff]
    have big (a) : idx a (x a) ≤ N :=
      (le_sup (f:=idx a) (mem_univ (x a))).trans (le_sup (f:=fun b => univ.sup (idx b)) (mem_univ a))
    exact (big _).trans (by simp [T,hi])

/-- No pivot sets for smaller systems or rank assumptions are needed. -/
theorem ambient_packed (hq : 0 < q) (hM : 0 < M) (count : m^m ≤ M)
    (pos : ∀ a u, 0 < idx a u) (inj : ∀ a, Function.Injective (idx a))
    (gap : ∀ a v i, 0 < i → i ≤ idx a v → ∃ w, idx a w = i)
    (size : t ≤ q) (kill : KillsProper G f) (down : Down idx (pivots G e))
    (supp : ∀ x, f x ≠ 0 → x = z ∨ x ∈ pivots G e) (good : FitsWidths idx q M z)
    (base : ∀ x, f x ≠ 0 → ∃ a, idx a (x a) ≤ Nat.sqrt q) :
    Packed (widths m q M) idx f := by
  have step (i : ℕ) (hi : i < m) : ∀ x, f x ≠ 0 → i+1 ≤ #{a | idx a (x a) ≤ width q M i} := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      cases i with
      | zero =>
        intro x hx
        obtain ⟨a,ha⟩ := base x hx
        exact card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
      | succ i =>
        let d : Fin m := ⟨i,by omega⟩
        obtain ⟨T,mono,agree,pack⟩ := padded (idx:=idx) (f:=f) hq hM (i+1)
          (fun j hj => ih j.val hj j.isLt)
        have grid := table_grid hq hM pos inj count mono agree pack (system_tested gap size kill down supp)
        have prev (a b) (h : CutAt T idx f i a b) : min a b ≤ limit q M i :=
          (prefix_bounds hq hM grid i (x:=a) (y:=b) ⟨Nat.lt_succ_self _,h⟩).1
        have le : T d ≤ height q M i := (agree d (Nat.lt_succ_self _)).trans_le
          (monotone_width hq hM (Nat.le_succ i))
        intro x hx
        let u := fun a => idx a (x a)
        let σ := Tuple.sort u
        have law := order_count_iff u ⟨i+1,hi⟩ (height q M i)
        apply law.mpr
        by_contra! far
        refine exclude_tail hq hM count gap size kill down supp mono pack σ d hi le prev
          (good ⟨i+1,hi⟩) x hx ?_
        intro a ha
        rw [mem_firstAxes] at ha
        have ord : (⟨i+1,hi⟩ : Fin m) ≤ σ.symm a := Nat.le_of_not_gt ha
        have more : height q M i < u (σ (σ.symm a)) := far.trans_le (Tuple.monotone_sort u ord)
        rwa [Equiv.apply_symm_apply] at more
  exact fun x hx i => step i.val i.isLt x hx

#check ambient_packed
#print axioms ambient_packed
end SliceCore.Block.Joint
