import SpanModel

noncomputable section
namespace Discovery
open GrowingBudget Finset
open scoped Classical
variable {m n N r : ℕ}

/-- At a new discovery, charge each previously seen coordinate that occurs
again. Thus each pair is counted at the first test of its later member. -/
def spanFrom (e : Fin n ↪ Fin m) (seen : Finset (Fin n)) : List (Test m) → ℕ
  | [] => 0
  | j :: l =>
    let next := seen ∪ support e [j]
    (if next = seen then 0 else (seen ∩ support e l).card) + spanFrom e next l

/-- Discovery span on the prescribed coordinates, without a test deadline. -/
def span (e : Fin n ↪ Fin m) (l : List (Test m)) : ℕ := spanFrom e ∅ l

private theorem support_append (e : Fin n ↪ Fin m) (a b : List (Test m)) :
    support e (a ++ b) = support e a ∪ support e b := by
  ext i
  simp [support]

private theorem support_single (e : Fin n ↪ Fin m) (j : Test m) :
    (support e [j]).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  simp [support] at ha hb
  exact e.injective (ha.trans hb.symm)

private theorem triangular_step {u v : ℕ} (h : v ≤ u + 1) :
    v * (v - 1) ≤ u * (u - 1) + 2 * u := by
  calc
    _ ≤ (u + 1) * u := Nat.mul_le_mul h (by omega)
    _ = _ := by cases u <;> simp; ring

/-- For a fixed suffix, the potential counts pairs among its already seen
coordinates. A new coordinate increases this potential by at most its charge. -/
private theorem crossing_pairs (e : Fin n ↪ Fin m) (seen : Finset (Fin n))
    (a b : List (Test m)) :
    let c := ((seen ∪ support e a) ∩ support e b).card
    let d := (seen ∩ support e b).card
    c * (c - 1) ≤ d * (d - 1) + 2 * spanFrom e seen (a ++ b) := by
  induction a generalizing seen with
  | nil => simp [support]
  | cons j a ih =>
    dsimp only
    rw [show j :: a = [j] ++ a from rfl, support_append, ← union_assoc,
      List.append_assoc, List.singleton_append, spanFrom]
    specialize ih (seen ∪ support e [j])
    dsimp only at ih
    split
    next h => simpa only [h, zero_add] using ih
    next =>
      have step : ((seen ∪ support e [j]) ∩ support e b).card ≤
          (seen ∩ support e b).card + 1 := by
        have sub : (seen ∪ support e [j]) ∩ support e b ⊆
            (seen ∩ support e b) ∪ support e [j] := by
          intro i hi
          obtain ⟨hh, hb⟩ := mem_inter.mp hi
          exact mem_union.mpr ((mem_union.mp hh).imp_left fun h => mem_inter.mpr ⟨h, hb⟩)
        exact (card_le_card sub).trans ((card_union_le _ _).trans
          (Nat.add_le_add_left (support_single e j) _))
      have cost : (seen ∩ support e b).card ≤ (seen ∩ support e (a ++ b)).card := by
        rw [support_append]
        exact card_le_card fun i hi => mem_inter.mpr
          ⟨(mem_inter.mp hi).1, mem_union.mpr (.inr (mem_inter.mp hi).2)⟩
      have := triangular_step step
      omega

/-- Even a cut not adjacent to a discovery has bounded overlap: every two
crossing coordinates contributed a pair before the cut. -/
private theorem crossing_le (e : Fin n ↪ Fin m) (a b : List (Test m))
    {q : ℕ} (hq : n < r * q) (hs : 4 * r^2 * span e (a ++ b) ≤ n^2) :
    (support e a ∩ support e b).card ≤ q := by
  let c := (support e a ∩ support e b).card
  have bound : c * (c - 1) ≤ 2 * span e (a ++ b) := by
    simpa [c, span] using crossing_pairs e ∅ a b
  by_contra! h
  have hq' : q * q ≤ 2 * span e (a ++ b) :=
    (Nat.mul_le_mul h.le (show q ≤ c - 1 by change q < c at h; omega)).trans bound
  apply (Nat.not_lt_of_ge hs)
  calc
    n^2 < (r*q)^2 := by simpa only [sq] using Nat.mul_self_lt_mul_self hq
    _ = r^2 * (q*q) := by ring
    _ ≤ r^2 * (2 * span e (a ++ b)) := Nat.mul_le_mul_left _ hq'
    _ ≤ 4 * r^2 * span e (a ++ b) := by rw [mul_left_comm, mul_assoc 4]; omega

private theorem prefix_of_card (e : Fin n ↪ Fin m) (l : List (Test m))
    {w : ℕ} (hw : w ≤ (support e l).card) :
    ∃ a b, l = a ++ b ∧ (support e a).card = w := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨[], [], rfl, by simp [support] at hw; simp [support, hw]⟩
  | append_singleton l j ih =>
    by_cases h : w ≤ (support e l).card
    · obtain ⟨a, b, rfl, ha⟩ := ih h
      exact ⟨a, b ++ [j], List.append_assoc .., ha⟩
    · refine ⟨l ++ [j], [], by simp, ?_⟩
      rw [support_append] at hw ⊢
      have := card_union_le (support e l) (support e [j])
      have := support_single e j
      omega

/-- Greedily taking `2*q` distinct coordinates removes at least `q` from
the remaining support. If fewer are left, take them all and pad with empties. -/
private theorem cut_by_support {P : Program m N} {e : Fin n ↪ Fin m} {x : Input m}
    {u : Fin N} {l : List (Test m)} {q w : ℕ} (hw : 2*q ≤ w) (hr : 0 < r)
    (hp : P.Path u P.sink l) (hx : Program.Hits x l) (hl : (support e l).card ≤ r*q)
    (hc : ∀ a b, l = a ++ b → (support e a ∩ support e b).card ≤ q) :
    ∃ v : Fin (r+1) → Fin N, v 0 = u ∧ v (Fin.last r) = P.sink ∧ ∀ i : Fin r, ∃ s,
      P.Path (v i.castSucc) (v i.succ) s ∧ Program.Hits x s ∧ (support e s).card ≤ w := by
  induction r generalizing u l with
  | zero => omega
  | succ r ih =>
    by_cases hz : r = 0
    · subst r
      refine ⟨Fin.cons u (fun _ => P.sink), by simp, by simp, ?_⟩
      intro i
      have hi : i = 0 := by omega
      subst i
      exact ⟨l, by simpa using hp, hx, by simpa using hl.trans (by omega : (0+1)*q ≤ w)⟩
    have split : ∃ a b, l = a ++ b ∧ (support e a).card ≤ w ∧ (support e b).card ≤ r*q := by
      by_cases h : 2*q ≤ (support e l).card
      · obtain ⟨a, b, rfl, ha⟩ := prefix_of_card e l h
        refine ⟨a, b, rfl, ha.le.trans hw, ?_⟩
        rw [support_append, Nat.succ_mul] at hl
        have := hc a b rfl
        have := card_union_add_card_inter (support e a) (support e b)
        omega
      · exact ⟨l, [], by simp, by omega, by simp [support]⟩
    obtain ⟨a, b, rfl, ha, hb⟩ := split
    obtain ⟨z, h₁, h₂⟩ := hp.split a.length (by simp)
    rw [List.take_left] at h₁
    rw [List.drop_left] at h₂
    have hc' : ∀ c d, b = c ++ d → (support e c ∩ support e d).card ≤ q := by
      rintro c d rfl
      have h := hc (a ++ c) d (List.append_assoc ..).symm
      rw [support_append] at h
      exact le_trans (card_le_card fun i hi => mem_inter.mpr
        ⟨mem_union.mpr (.inr (mem_inter.mp hi).1), (mem_inter.mp hi).2⟩) h
    obtain ⟨v, hv, hv', seg⟩ := ih (by omega) h₂
      (fun j hj => hx j (List.mem_append_right _ hj)) hb hc'
    refine ⟨Fin.cons u v, by simp, by simpa using hv', ?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact ⟨a, by simpa [hv] using h₁, fun j hj => hx j (List.mem_append_left _ hj), ha⟩
    | succ i => simpa only [← Fin.succ_castSucc, Fin.cons_succ] using seg i

theorem cut_of_span {P : Program m N} {e : Fin n ↪ Fin m} {x : Input m} {l : List (Test m)}
    (hr : 0 < r) (hn : 2*r ≤ n) (hp : P.Path P.source P.sink l) (hx : Program.Hits x l)
    (hs : 4*r^2 * span e l ≤ n^2) :
    ∃ v : Fin (r+1) → Fin N, Cut P e (⌈(4:ℝ)*n/r⌉₊) v x := by
  let q := n / r + 1
  have hq : n < r*q := Nat.lt_mul_div_succ n hr
  have width : 2*q ≤ ⌈(4:ℝ)*n/r⌉₊ := by
    have bound : 2*q*r ≤ 4*n := by
      have := Nat.mul_div_le n r
      rw [Nat.mul_assoc, Nat.mul_comm q, show q = n / r + 1 from rfl, Nat.mul_add, Nat.mul_one]
      omega
    have h : (↑(2*q) : ℝ) ≤ 4*n/r := by
      apply (le_div_iff₀ (by exact_mod_cast hr : (0:ℝ) < r)).mpr
      exact_mod_cast bound
    exact_mod_cast h.trans (Nat.le_ceil _)
  apply cut_by_support width hr hp hx
  · exact (card_le_univ _).trans (by simpa using hq.le)
  · rintro a b rfl
    exact crossing_le e a b hq hs

#print axioms span
#print axioms cut_of_span
end Discovery
