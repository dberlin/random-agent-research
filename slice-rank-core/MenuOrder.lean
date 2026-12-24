module

public import Menu

@[expose] public section
noncomputable section
namespace SliceCore.Menu
open Finset Classical

variable {r b : ℕ} {J V : Type} [Fintype J] [Fintype V]

omit [Fintype J] in
/-- Place the copies in positive intervals, reversing their order on the last part. -/
private lemma middle_order (M : Menu r b J V) :
    ∃ (Y : Fin r → V → ℤ) (H : ℤ), 0 < H ∧
      (∀ i v, 0 < Y i v ∧ Y i v < H) ∧
      ∀ i a, a ∈ M.graph.edges → ∀ k c, c ∈ M.graph.edges →
        (fun t => y (J := J) i (a t)) ≠ (fun t => y k (c t)) →
          ∃ t, Y i (a t) < Y k (c t) := by
  obtain ⟨f, hf⟩ := M.ord
  let A : ℤ := ↑(∑ v, (f v).natAbs)
  let L := 2 * A + 1
  have hA : 0 ≤ A := Int.natCast_nonneg _
  have hL : 0 ≤ L := by unfold L; omega
  let block (i : Fin r) (v : V) := (i.val : ℤ) * L + f v + A + 1
  have bounds (i : Fin r) (v : V) :
      (i.val : ℤ) * L < block i v ∧ block i v ≤ (i.val : ℤ) * L + L := by
    have hv : (f v).natAbs ≤ ∑ u, (f u).natAbs :=
      single_le_sum (f := fun u => (f u).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ v)
    have hv' : ((f v).natAbs : ℤ) ≤ A := Int.ofNat_le.mpr hv
    have hl : L = 2 * A + 1 := rfl
    unfold block
    omega
  have step (i : Fin r) (n : ℕ) (h : i.val < n) :
      (i.val : ℤ) * L + L ≤ (n : ℤ) * L := by
    rw [← add_one_mul]
    exact mul_le_mul_of_nonneg_right (by omega) hL
  have sep {i k : Fin r} (h : i < k) (v u : V) : block i v < block k u :=
    ((bounds i v).2.trans (step i k.val h)).trans_lt (bounds k u).1
  let slot (i : Fin r) (v : V) := if M.graph.part v = Fin.last r then i.rev else i
  refine ⟨fun i v => block (slot i v) v, (r : ℤ) * L + 1, ?_, ?_, ?_⟩
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (Int.natCast_nonneg _) hL) zero_lt_one
  · intro i v
    let k := slot i v
    exact ⟨lt_of_le_of_lt (mul_nonneg (Int.natCast_nonneg _) hL) (bounds k v).1,
      ((bounds k v).2.trans (step k r k.isLt)).trans_lt (lt_add_one _)⟩
  intro i a ha k c hc hne
  rcases lt_trichotomy i k with h | rfl | h
  · refine ⟨i.castSucc, ?_⟩
    simpa [slot, M.graph.placed _ ha, M.graph.placed _ hc] using
      sep h (a i.castSucc) (c i.castSucc)
  · obtain ⟨t, ht⟩ := hf a ha c hc (by rintro rfl; exact hne rfl)
    refine ⟨t, ?_⟩
    simp only [block, slot, M.graph.placed _ ha, M.graph.placed _ hc]
    omega
  · refine ⟨Fin.last r, ?_⟩
    simpa [slot, M.graph.placed _ ha, M.graph.placed _ hc] using
      sep (Fin.rev_lt_rev.mpr h) (a (Fin.last r)) (c (Fin.last r))

/-- The outer primaries and links use high weights for `x` and negative
weights for fillers, leaving the middle intervals for all recursive edges. -/
theorem edge_order (M : Menu r b J V) (hr : 2 ≤ r) :
    ∃ z : Outer r J V → ℤ, ∀ a, Edge M a → ∀ c, Edge M c →
      a ≠ c → ∃ i, z (a i) < z (c i) := by
  obtain ⟨Y, H, hH, mid, inner⟩ := middle_order M
  let X (j : J) := H + ((Fintype.equivFin J j).val : ℤ)
  have high (j : J) : H ≤ X j := le_add_of_nonneg_right (Int.natCast_nonneg _)
  have inj : Function.Injective X := by
    intro j l h
    simpa [X, Fin.val_inj] using h
  let stamp : Option (Label r J V) → ℤ
    | some (_, .inl j) => X j
    | _ => 0
  let z : Outer r J V → ℤ :=
    Sum.elim (fun p => Sum.elim X (Y p.1) p.2) (fun p => -1 - ∑ t, stamp (p.1 t))
  have px (e : Fin r → J) (i : Fin r) :
      z (Guard.complete (row e) i.castSucc) = X (e i) := by
    simp [Guard.complete, row, i.isLt, z]
  have pw (e : Fin r → J) :
      z (Guard.complete (row e) (Fin.last r)) = -1 - ∑ i, X (e i) := by
    have he (i : Fin r) : stamp (row e i.castSucc) = X (e i) := by
      simp [row, i.isLt, stamp]
    have ht : row (V := V) e (Fin.last r) = none := by simp [row]
    simp only [Guard.complete, ht, z, Sum.elim_inr, Fin.sum_univ_castSucc, he]
    simp [stamp]
  have lx (i : Fin r) (j : J) :
      z (Guard.complete (linkRow M i j) i.castSucc) = X j := by
    simp [Guard.complete, linkRow, z]
  have ly (i : Fin r) (j : J) :
      z (Guard.complete (linkRow M i j) (Fin.last r)) = Y i (M.mark j) := by
    simp [Guard.complete, linkRow, z, (Fin.castSucc_ne_last i).symm]
  have lf (i : Fin r) (j : J) (k : Fin r) (hk : k ≠ i) :
      z (Guard.complete (linkRow M i j) k.castSucc) = -1 - X j := by
    have ht : linkRow M i j k.castSucc = none := by simp [linkRow, hk]
    have hs (t : Fin (r+1)) :
        stamp (linkRow M i j t) = if t = i.castSucc then X j else 0 := by
      unfold linkRow
      split
      · rfl
      · split <;> rfl
    simp only [Guard.complete, ht, z, Sum.elim_inr, hs]
    simp
  have low (j : J) : -1 - X j < 0 := by have := high j; omega
  have pos (j : J) : 0 < X j := hH.trans_le (high j)
  have neg (e : Fin r → J) : -1 - ∑ i, X (e i) < 0 := by
    have hs : 0 ≤ ∑ i, X (e i) := sum_nonneg fun i _ => (pos (e i)).le
    omega
  refine ⟨z, ?_⟩
  intro a ha c hc hne
  cases ha with
  | prim e =>
    cases hc with
    | prim f =>
      by_contra! h
      have le (i : Fin r) : X (f i) ≤ X (e i) := by simpa only [px] using h i.castSucc
      have ne : f ≠ e := by rintro rfl; exact hne rfl
      obtain ⟨i, hi⟩ := Function.ne_iff.mp ne
      have hs : ∑ t, X (f t) < ∑ t, X (e t) :=
        sum_lt_sum (fun t _ => le t)
          ⟨i, mem_univ _, lt_of_le_of_ne (le i) (fun he => hi (inj he))⟩
      have hw := h (Fin.last r)
      rw [pw, pw] at hw
      omega
    | link i j =>
      refine ⟨Fin.last r, ?_⟩
      rw [pw, ly]
      exact (neg e).trans (mid _ _).1
    | inner i a _ =>
      refine ⟨Fin.last r, ?_⟩
      rw [pw]
      exact (neg e).trans (mid i (a _)).1
  | link i j =>
    cases hc with
    | prim e =>
      refine ⟨(Guard.other hr i).castSucc, ?_⟩
      rw [lf _ _ _ (Guard.other_ne hr i), px]
      exact (low j).trans (pos _)
    | link k l =>
      by_cases hik : i = k
      · subst k
        have hjl : X j ≠ X l := fun h => hne (by rw [inj h])
        rcases lt_or_gt_of_ne hjl with h | h
        · refine ⟨i.castSucc, ?_⟩
          rw [lx, lx]
          exact h
        · refine ⟨(Guard.other hr i).castSucc, ?_⟩
          rw [lf _ _ _ (Guard.other_ne hr i), lf _ _ _ (Guard.other_ne hr i)]
          omega
      · refine ⟨k.castSucc, ?_⟩
        rw [lf _ _ _ (Ne.symm hik), lx]
        exact (low j).trans (pos l)
    | inner k a _ =>
      refine ⟨(Guard.other hr i).castSucc, ?_⟩
      rw [lf _ _ _ (Guard.other_ne hr i)]
      exact (low j).trans (mid k (a _)).1
  | inner i a ha =>
    cases hc with
    | prim e =>
      refine ⟨i.castSucc, ?_⟩
      rw [px]
      exact (mid i (a _)).2.trans_le (high _)
    | link k j =>
      refine ⟨k.castSucc, ?_⟩
      rw [lx]
      exact (mid i (a _)).2.trans_le (high _)
    | inner k c hc => exact inner i a ha k c hc hne

#print axioms edge_order

end SliceCore.Menu
