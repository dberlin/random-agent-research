module

public import Model

@[expose] public section

namespace Probes
noncomputable section
open Finset
open scoped Classical BigOperators

variable {X : Type} {A C : Set (Table X)} {f g : Table X} {s t : ℕ}

theorem Run.weaken (h : Run A s f) (hac : A ⊆ C) : Run C s f := by
  induction h generalizing C with
  | output ha => exact .output (hac ha)
  | step hg _ ih =>
    refine .step ?_ (ih (Set.insert_subset_insert hac))
    cases hg with
    | and ha hb => exact .and (hac ha) (hac hb)
    | or ha hb => exact .or (hac ha) (hac hb)
    | not ha => exact .not (hac ha)

theorem Run.mono (h : Run A s f) (hst : s ≤ t) : Run A t f := by
  induction h generalizing t with
  | output ha => exact .output ha
  | step hg _ ih =>
    cases t with
    | zero => omega
    | succ t => exact .step hg (ih (by omega))

theorem Run.bind (h : Run A s f) (k : Run (insert f A) t g) : Run A (s+t) g := by
  induction h with
  | output ha =>
    exact (k.weaken (Set.insert_subset_iff.mpr ⟨ha, Set.Subset.rfl⟩)).mono (by omega)
  | step hw _ ih =>
    rw [Nat.succ_add]
    exact .step hw (ih (k.weaken (Set.insert_subset_iff.mpr
      ⟨Set.mem_insert _ _, (Set.subset_insert _ _).trans (Set.subset_insert _ _)⟩)))

private theorem Run.orWire (h : Run A s f) (hg : g ∈ A) :
    Run A (s+1) (fun x => f x || g x) :=
  h.bind (.step (.or (Set.mem_insert _ _) (Set.subset_insert _ _ hg))
    (.output (Set.mem_insert _ _)))

private theorem mux {a : Table X} (ha : a ∈ A) (hf : f ∈ A) (hg : g ∈ A) :
    Run A 4 (fun x => if a x then f x else g x) := by
  have he : (fun x => if a x then f x else g x) =
      (fun x => (a x && f x) || (!a x && g x)) := by
    funext x
    cases a x <;> simp
  rw [he]
  refine .step (.not ha) (.step (.and (Set.subset_insert _ _ ha) (Set.subset_insert _ _ hf)) ?_)
  refine .step (.and (Set.subset_insert _ _ (Set.mem_insert _ _))
    (Set.subset_insert _ _ (Set.subset_insert _ _ hg))) ?_
  exact .step (.or (Set.subset_insert _ _ (Set.mem_insert _ _)) (Set.mem_insert _ _))
    (.output (Set.mem_insert _ _))

private theorem load {R : Type} {c : ℕ} (F : R → Table X) (hF : ∀ r, Run A c (F r))
    (S : Finset R) (h : Run (A ∪ F '' (S : Set R)) s f) : Run A (S.card * c + s) f := by
  induction S using Finset.induction_on generalizing s with
  | empty => simpa using h
  | @insert r S hr ih =>
    rw [card_insert_of_notMem hr, Nat.add_mul, one_mul, Nat.add_assoc]
    apply ih
    apply (Run.weaken (hF r) Set.subset_union_left).bind
    apply h.weaken
    rintro p (hp | ⟨i, hi, rfl⟩)
    · exact Set.subset_insert _ _ (Or.inl hp)
    rcases mem_insert.mp hi with rfl | hi
    · exact Set.mem_insert _ _
    · exact Set.subset_insert _ _ (Or.inr ⟨i, hi, rfl⟩)

private theorem loadAll {R : Type} [Fintype R] {c : ℕ} (F : R → Table X)
    (hF : ∀ r, Run A c (F r)) (h : Run (A ∪ Set.range F) s f) :
    Run A (Fintype.card R * c + s) f := by
  apply load F hF univ
  simpa using h

theorem library {n c : ℕ} {R : Type} [Fintype R] (F : R → Table (Addr n))
    (hF : ∀ r, Small c (F r)) {f : Table (Addr n)} {s : ℕ}
    (h : Run (inputs n ∪ Set.range F) s f) : Small (Fintype.card R * c + s) f :=
  loadAll F hF h

namespace Wiring
variable {n : ℕ} {K : Type} [Field K]

private def state (t : K) (S : Finset (Fin n)) (a : K) : Table (Addr n) :=
  fun x => decide ((∑ i ∈ S, if x i then t ^ i.val else 0) = a)

private theorem advance (t : K) (S : Finset (Fin n)) (i : Fin n) (hi : i ∉ S) (a : K) :
    Run (inputs n ∪ Set.range (state t S)) 4 (state t (insert i S) a) := by
  have he : state t (insert i S) a = fun x =>
      if x i then state t S (a - t ^ i.val) x else state t S a x := by
    funext x
    cases hb : x i <;> simp [state, sum_insert hi, hb, eq_sub_iff_add_eq, add_comm]
  rw [he]
  exact mux (a := fun x : Addr n => x i) (Or.inl (Or.inr ⟨i, rfl⟩))
    (Or.inr ⟨_, rfl⟩) (Or.inr ⟨_, rfl⟩)

/-- Load each complete layer once, retaining it for every mux of the next layer. -/
private theorem layers [Fintype K] (t : K) (S : Finset (Fin n)) {f : Table (Addr n)}
    (h : Run (inputs n ∪ Set.range (state t S)) s f) :
    Small (S.card * (Fintype.card K * 4) + s) f := by
  induction S using Finset.induction_on generalizing s with
  | empty =>
    rw [card_empty, zero_mul, zero_add]
    apply h.weaken
    rintro p (hp | ⟨a, rfl⟩)
    · exact hp
    · refine Or.inl ⟨decide ((0 : K) = a), ?_⟩
      funext x
      unfold state
      rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, sum_empty]
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi, Nat.add_mul, one_mul, Nat.add_assoc]
    apply ih
    apply loadAll _ (advance t S i hi)
    apply h.weaken
    rintro p (hp | hp)
    · exact Or.inl (Or.inl hp)
    · exact Or.inr hp

private theorem lookup (t : K) (S : Finset K) :
    Run (inputs n ∪ Set.range (state t univ)) S.card
      (fun x => decide (evalAddr t x ∈ S)) := by
  induction S using Finset.induction_on with
  | empty =>
    exact .output (Or.inl (Or.inl ⟨false, by funext x; simp⟩))
  | @insert a S ha ih =>
    rw [card_insert_of_notMem ha]
    have he : (fun x : Addr n => decide (evalAddr t x ∈ insert a S)) =
        fun x => decide (evalAddr t x ∈ S) || state t univ a x := by
      funext x
      unfold state
      rw [Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq,
        decide_eq_true_eq, mem_insert, or_comm]
      rfl
    rw [he]
    exact ih.orWire (Or.inr ⟨a, rfl⟩)

end Wiring

open Wiring in
theorem entry_small {B n : ℕ} (hB : 4 ≤ B) (hn : n ≤ B) {K : Type} [Field K] [Fintype K]
    (hk : Fintype.card K = B^10) {f : Table (Addr n)} {t : K} (he : Entry f t) :
    Small (B^38) f := by
  obtain ⟨g, hg⟩ := he
  let S := univ.filter (fun a => g a)
  have hf : f = fun x => decide (evalAddr t x ∈ S) := by
    funext x
    simp [S, hg]
  rw [hf]
  apply Run.mono (layers t univ (lookup t S))
  have hs := card_le_univ S
  rw [hk] at hs
  rw [card_univ, Fintype.card_fin, hk]
  calc
    _ ≤ B * (B^10 * B) + B^10 := by gcongr
    _ = B^10 * (B^2 + 1) := by ring
    _ ≤ B^10 * B^28 := by
      apply Nat.mul_le_mul_left
      have hp : B^3 ≤ B^28 := Nat.pow_le_pow_right (by omega) (by decide)
      have hm := Nat.mul_le_mul_left (B^2) hB
      have hb : 0 < B^2 := by positivity
      rw [pow_succ B 2] at hp
      omega
    _ = _ := by rw [← pow_add]

end
end Probes
