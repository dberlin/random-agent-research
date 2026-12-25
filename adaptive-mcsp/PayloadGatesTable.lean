module

public import PayloadGates

@[expose] public section
namespace AdaptiveMCSP
open Finset

variable {D I K : Type} {S T : Bank D} {n : ℕ}

/-- An exact count of paid OR operations, including repeated outputs. -/
inductive OrBuild (S : Bank D) : ℕ → Bank D → Prop where
  | start : OrBuild S 0 S
  | add {n : ℕ} {T : Bank D} {a b : Wire D} : OrBuild S n T → a ∈ T → b ∈ T →
      OrBuild S (n+1) (insert (fun x => a x || b x) T)

theorem OrBuild.builds (h : OrBuild S n T) : Builds S n T := by
  induction h with
  | start => exact .start
  | add _ ha hb ih => exact .add ih (.disj ha hb)

open Classical in
def payloadOr (f : I → Wire D) (s : Finset I) : Wire D :=
  fun x => decide (∃ i ∈ s, f i x = true)

private theorem orFold {m : ℕ} {U : Bank D} (pre : OrBuild U m S)
    (f : I → Wire D) (hf : ∀ i, f i ∈ S) (s : Finset I) (hs : s.Nonempty) :
    ∃ T, OrBuild U (m + (s.card - 1)) T ∧ S ⊆ T ∧ payloadOr f s ∈ T := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert i s hi ih =>
    rcases s.eq_empty_or_nonempty with rfl | h
    · have e : payloadOr f {i} = f i := by ext; simp [payloadOr]
      simpa [e] using (show ∃ T, OrBuild U m T ∧ S ⊆ T ∧ f i ∈ T from
        ⟨S, pre, Set.Subset.rfl, hf i⟩)
    · obtain ⟨T, ht, sub, mem⟩ := ih h
      have e : payloadOr f (insert i s) = fun x => f i x || payloadOr f s x := by
        ext; simp [payloadOr]
      rw [e, card_insert_of_notMem hi, show m + (s.card + 1 - 1) = m + (s.card - 1) + 1 by
        have := card_pos.mpr h
        omega]
      exact ⟨_, .add ht (sub (hf i)) mem, sub.trans (Set.subset_insert _ _), Set.mem_insert _ _⟩

theorem orRows_exact [Fintype I] [Fintype K] (f : K → I → Wire D)
    (hi : 0 < Fintype.card I) (hf : ∀ k i, f k i ∈ S) :
    ∃ T, OrBuild S (Fintype.card K * (Fintype.card I - 1)) T ∧
      Set.range (fun k => payloadOr (f k) univ) ⊆ T := by
  classical
  have aux (s : Finset K) : ∃ T, OrBuild S (s.card * (Fintype.card I - 1)) T ∧
      ∀ k ∈ s, payloadOr (f k) univ ∈ T := by
    induction s using Finset.induction_on with
    | empty => exact ⟨S, by simp [OrBuild.start], by simp⟩
    | @insert k s hk ih =>
      obtain ⟨T, ht, old⟩ := ih
      obtain ⟨V, hv, sub, new⟩ := orFold ht (f k) (fun i => ht.builds.sub (hf k i)) univ
        (card_pos.mp (by simpa using hi))
      rw [card_insert_of_notMem hk, Nat.succ_mul]
      rw [card_univ] at hv
      refine ⟨V, hv, fun j hj => ?_⟩
      rcases mem_insert.mp hj with rfl | mem
      · exact new
      · exact sub (old j mem)
  obtain ⟨T, ht, hall⟩ := aux univ
  rw [card_univ] at ht
  exact ⟨T, ht, Set.range_subset_iff.mpr fun k => hall k (mem_univ _)⟩

variable {G L h r X Y t R : ℕ}

/-- Route each row to its chosen precomputed signals. The count is an exact
construction length, not a minimality assertion. -/
theorem columnVector_or_exact (s : ColumnSelector G L h Y) (A : ColumnPayload G L r h)
    (y : D → Fin Y) (hl : 0 < L) (hs : Set.range (payloadSignal s y) ⊆ S) :
    ∃ T, OrBuild S (G * r * (L - 1)) T ∧
      Set.range (fun j x => columnVector s A (y x) j) ⊆ T := by
  let f (j : Fin (G * r)) (l : Fin L) :=
    let p := finProdFinEquiv.symm j
    payloadSignal s y (p.1, l, A (p.1, l) p.2)
  have e (j : Fin (G * r)) : payloadOr (f j) univ = fun x => columnVector s A (y x) j := by
    ext x
    simp [payloadOr, f, payloadSignal, columnVector]
  obtain ⟨T, ht, sub⟩ := orRows_exact (S := S) f (by simpa using hl)
    (fun _ _ => hs (Set.mem_range_self _))
  simp only [Fintype.card_fin] at ht
  exact ⟨T, ht, Set.range_subset_iff.mpr fun j => sub ⟨j, e j⟩⟩

/-- One AND per row and one four-gate XOR per accumulator update, starting
with the free zero wire. No nonempty row assumption is needed. -/
theorem maskProduct_cost (b : Fin (X + R) → Bool) (v : Fin Y → Fin R → Bool)
    (a : D → Fin X × Fin Y) (hz : (fun _ => false) ∈ S)
    (hb : ∀ i, (fun x => b (windowIndex (a x).1 i)) ∈ S)
    (hv : ∀ i, (fun x => v (a x).2 i) ∈ S) :
    Cost S (5 * R) {fun x => maskProduct b v (a x)} := by
  let f (i : Fin R) : Wire D := fun x => v (a x).2 i && b (windowIndex (a x).1 i)
  have e : wireParity f univ = fun x => maskProduct b v (a x) := by
    funext x
    have hp : (∏ i, sign (f i x)) = sign (maskProduct b v (a x)) := by
      unfold maskProduct
      rw [← prod_sign_windowParity, prod_filter]
      refine prod_congr rfl fun i _ => ?_
      unfold f
      cases v (a x).2 i <;> simp [sign]
    unfold wireParity
    rw [hp]
    cases maskProduct b v (a x) <;> simp [sign]
  have h := (Cost.all f (fun i => (Step.conj (hv i) (hb i)).cost)).keep.trans
    (wireParity_cost f univ (Or.inl hz) (fun i => Or.inr (Set.mem_range_self i)))
  rw [e, card_univ, Fintype.card_fin, mul_one, show R + 4 * R = 5 * R by omega] at h
  exact h

/-- The payload stage starts after lookup of the selector bits and extraction
of the window. All choices of blocks use the same positional signal bank. -/
theorem payloadTable_cost (P : Type) {U : Bank (Address X Y P)}
    (b : Fin (X + G * r) → Bool) (s : ColumnSelector G L h Y) (A : ColumnPayload G L r h)
    (code : Fin L ↪ (Fin t → Bool)) (hl : 0 < L)
    (hz : (fun _ => false) ∈ U) (ho : (fun _ => true) ∈ U)
    (hj : ∀ g i, (fun x => code (s x.1.2 g).1 i) ∈ U)
    (hw : ∀ g i, (fun x => (s x.1.2 g).2 i) ∈ U)
    (hb : ∀ i, (fun x => b (windowIndex x.1.1 i)) ∈ U) :
    Cost U (G * ((2 ^ h - 1) * 4) + G * L * (2 * t) + G * (L * 2 ^ h) +
      G * r * (L - 1) + 5 * (G * r)) {payloadTable P b s A} := by
  let y (x : Address X Y P) := x.1.2
  have rows : Cost (Set.range (payloadSignal s y)) (G * r * (L - 1))
      (Set.range (fun j x => columnVector s A (y x) j)) := by
    intro V sub
    obtain ⟨T, ht, hr⟩ := columnVector_or_exact s A y hl sub
    exact ⟨_, le_rfl, T, ht.builds, hr⟩
  apply ((payloadSignals_cost s y code hz ho hj hw).trans rows).keep.trans
  exact maskProduct_cost b (columnVector s A) Prod.fst (Or.inl hz)
    (fun i => Or.inl (hb i)) (fun i => Or.inr (Set.mem_range_self i))

#check columnVector_or_exact
#check maskProduct_cost
#check payloadTable_cost
#print axioms columnVector_or_exact
#print axioms maskProduct_cost
#print axioms payloadTable_cost

end AdaptiveMCSP
