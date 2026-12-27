module

public import FilteredWords.ThinSpec

@[expose] public section

/-! # The layering of the rank sampler (note §2, first paragraph)

Records are sorted by decreasing mass (stable merge sort, so ties are broken by input order) and
placed greedily: each record goes to the first linearly independent layer admitting it, a new
layer being opened if necessary. Layers are numbered from `0` here (layer `m` is the note's layer
`m + 1`).

Main results:
* `layers_inv`: every layer is a nonempty linearly independent family without repetitions, and a
  record of layer `m` lies, for every `j < m`, in the span of the records of layer `j` of at least
  its mass;
* `flatten_layers`: the layers partition the input list;
* `descending_layer`: the descending-layer observation: a live record of weight `w` in the note's
  layer `i = m + 1` satisfies `i * w ≤ W`, `W` the live mass of the input. -/

namespace FilteredWords

open Finset

section Layers

variable {R : Type*} (F : Type*) {V : Type*} [Field F] [AddCommGroup V] [Module F V]
  (vec : R → V)

/-- Span of the vectors of the records of a list. -/
def vecSpan (l : List (R × ℝ)) : Submodule F V :=
  Submodule.span F ((fun q : R × ℝ => vec q.1) '' {q | q ∈ l})

open scoped Classical in
/-- Index of the first layer whose span does not contain the vector of `p` (`ls.length` if
none). -/
noncomputable def firstFree : List (List (R × ℝ)) → R × ℝ → ℕ
  | [], _ => 0
  | l :: ls, p => if vec p.1 ∈ vecSpan F vec l then firstFree ls p + 1 else 0

open scoped Classical in
/-- Place a record in the first independent layer admitting it (appended at the end of that
layer), opening a new layer if necessary. -/
noncomputable def place : List (List (R × ℝ)) → R × ℝ → List (List (R × ℝ))
  | [], p => [[p]]
  | l :: ls, p => if vec p.1 ∈ vecSpan F vec l then l :: place ls p else (l ++ [p]) :: ls

/-- Place the records of a list one after the other. -/
noncomputable def layersAux : List (List (R × ℝ)) → List (R × ℝ) → List (List (R × ℝ))
  | acc, [] => acc
  | acc, p :: ps => layersAux (place F vec acc p) ps

/-- Sort by decreasing mass; merge sort is stable, so ties keep the input order. -/
noncomputable def sortDesc (L : List (R × ℝ)) : List (R × ℝ) :=
  L.mergeSort (fun p q => decide (q.2 ≤ p.2))

/-- The layers of a list of records. -/
noncomputable def layers (L : List (R × ℝ)) : List (List (R × ℝ)) :=
  layersAux F vec [] (sortDesc L)

/-- Invariant of the layering. -/
structure LayInv (ls : List (List (R × ℝ))) : Prop where
  desc : ∀ j m, j < m → ∀ p ∈ ls.getD m [],
    vec p.1 ∈ Submodule.span F ((fun q : R × ℝ => vec q.1) '' {q | q ∈ ls.getD j [] ∧ p.2 ≤ q.2})
  ne : ∀ m < ls.length, ls.getD m [] ≠ []
  nodup : ∀ m, (ls.getD m []).Nodup
  indep : ∀ m, LinearIndepOn F (fun q : R × ℝ => vec q.1) {q | q ∈ ls.getD m []}

variable {F vec}

lemma mem_flatten_of_mem_getD {α : Type*} {ls : List (List α)} {m : ℕ} {q : α}
    (h : q ∈ ls.getD m []) : q ∈ ls.flatten := by
  induction ls generalizing m with
  | nil => simp at h
  | cons l ls ih =>
    cases m with
    | zero => simp only [List.getD_cons_zero] at h; simp [h]
    | succ m =>
      simp only [List.getD_cons_succ] at h
      exact List.mem_flatten.2 (by
        obtain ⟨l', hl', hq⟩ := List.mem_flatten.1 (ih h)
        exact ⟨l', List.mem_cons_of_mem _ hl', hq⟩)

lemma getD_place (ls : List (List (R × ℝ))) (p : R × ℝ) (m : ℕ) :
    (place F vec ls p).getD m [] =
      if m = firstFree F vec ls p then ls.getD m [] ++ [p] else ls.getD m [] := by
  induction ls generalizing m with
  | nil => cases m <;> simp [place, firstFree]
  | cons l ls ih =>
    by_cases h : vec p.1 ∈ vecSpan F vec l
    · cases m with
      | zero => simp [place, firstFree, h]
      | succ m =>
        simp only [place, firstFree, h, ite_true, List.getD_cons_succ, ih,
          Nat.add_right_cancel_iff]
    · cases m <;> simp [place, firstFree, h]

lemma mem_of_lt_firstFree (ls : List (List (R × ℝ))) (p : R × ℝ) :
    ∀ j < firstFree F vec ls p, vec p.1 ∈ vecSpan F vec (ls.getD j []) := by
  induction ls with
  | nil => simp [firstFree]
  | cons l ls ih =>
    intro j hj
    by_cases h : vec p.1 ∈ vecSpan F vec l
    · simp only [firstFree, h, ite_true] at hj
      cases j with
      | zero => simpa using h
      | succ j => simpa using ih j (by omega)
    · simp [firstFree, h] at hj

lemma not_mem_firstFree (ls : List (List (R × ℝ))) (p : R × ℝ) (hp : vec p.1 ≠ 0) :
    vec p.1 ∉ vecSpan F vec (ls.getD (firstFree F vec ls p) []) := by
  induction ls with
  | nil => simp [firstFree, vecSpan, hp]
  | cons l ls ih =>
    by_cases h : vec p.1 ∈ vecSpan F vec l
    · simpa [firstFree, h] using ih
    · simp [firstFree, h]

lemma firstFree_le (ls : List (List (R × ℝ))) (p : R × ℝ) :
    firstFree F vec ls p ≤ ls.length := by
  induction ls with
  | nil => simp [firstFree]
  | cons l ls ih =>
    by_cases h : vec p.1 ∈ vecSpan F vec l
    · simp [firstFree, h, ih]
    · simp [firstFree, h]

lemma length_place (ls : List (List (R × ℝ))) (p : R × ℝ) :
    (place F vec ls p).length = max ls.length (firstFree F vec ls p + 1) := by
  induction ls with
  | nil => simp [place, firstFree]
  | cons l ls ih =>
    by_cases h : vec p.1 ∈ vecSpan F vec l
    · simp only [place, firstFree, h, ite_true, List.length_cons, ih]
      omega
    · simp [place, firstFree, h]

lemma flatten_place (ls : List (List (R × ℝ))) (p : R × ℝ) :
    (place F vec ls p).flatten.Perm (ls.flatten ++ [p]) := by
  induction ls with
  | nil => simp [place]
  | cons l ls ih =>
    by_cases h : vec p.1 ∈ vecSpan F vec l
    · simp only [place, h, ite_true, List.flatten_cons, List.append_assoc]
      exact ih.append_left l
    · simp only [place, h, ite_false, List.flatten_cons, List.append_assoc]
      exact List.perm_append_comm.append_left l

lemma mem_getD_place_of_mem {ls : List (List (R × ℝ))} {p q : R × ℝ} {j : ℕ}
    (hq : q ∈ ls.getD j []) : q ∈ (place F vec ls p).getD j [] := by
  rw [getD_place]
  split_ifs
  · exact List.mem_append_left _ hq
  · exact hq

lemma place_inv {ls : List (List (R × ℝ))} {p : R × ℝ} (h : LayInv F vec ls)
    (hge : ∀ q ∈ ls.flatten, p.2 ≤ q.2) (hp : vec p.1 ≠ 0) : LayInv F vec (place F vec ls p) where
  desc := by
    intro j m hjm p' hp'
    rw [getD_place] at hp'
    have old : p' ∈ ls.getD m [] → vec p'.1 ∈ Submodule.span F ((fun q : R × ℝ => vec q.1) ''
        {q | q ∈ (place F vec ls p).getD j [] ∧ p'.2 ≤ q.2}) := by
      intro h1
      refine Submodule.span_mono (Set.image_mono ?_) (h.desc j m hjm p' h1)
      intro q hq
      exact ⟨mem_getD_place_of_mem hq.1, hq.2⟩
    split_ifs at hp' with hm
    · rcases List.mem_append.1 hp' with h1 | h1
      · exact old h1
      · rw [List.mem_singleton] at h1
        subst h1
        have hj : j < firstFree F vec ls p' := hm ▸ hjm
        refine Submodule.span_mono (Set.image_mono (fun q hq => ?_)) (mem_of_lt_firstFree ls p' j hj)
        exact ⟨mem_getD_place_of_mem hq, hge q (mem_flatten_of_mem_getD hq)⟩
    · exact old hp'
  ne := by
    intro m hm
    rw [getD_place]
    split_ifs with hm'
    · simp
    · apply h.ne
      have := length_place (F := F) (vec := vec) ls p
      have := firstFree_le (F := F) (vec := vec) ls p
      omega
  nodup := by
    intro m
    rw [getD_place]
    split_ifs with hm
    · have hnot : p ∉ ls.getD m [] := by
        intro hmem
        apply not_mem_firstFree (F := F) ls p hp
        rw [← hm]
        exact Submodule.subset_span ⟨p, hmem, rfl⟩
      rw [List.nodup_append]
      refine ⟨h.nodup m, List.nodup_singleton p, ?_⟩
      intro a ha b hb
      rw [List.mem_singleton] at hb
      subst hb
      rintro rfl
      exact hnot ha
    · exact h.nodup m
  indep := by
    intro m
    rw [getD_place]
    split_ifs with hm
    · have hnot : p ∉ {q | q ∈ ls.getD m []} := by
        intro hmem
        apply not_mem_firstFree (F := F) ls p hp
        rw [← hm]
        exact Submodule.subset_span ⟨p, hmem, rfl⟩
      have hset : {q | q ∈ ls.getD m [] ++ [p]} = insert p {q | q ∈ ls.getD m []} := by
        ext q
        simp [or_comm]
      rw [hset, linearIndepOn_insert hnot]
      refine ⟨h.indep m, ?_⟩
      have := not_mem_firstFree (F := F) ls p hp
      rw [← hm] at this
      exact this
    · exact h.indep m

lemma layInv_nil : LayInv F vec ([] : List (List (R × ℝ))) where
  desc := by simp
  ne := by simp
  nodup := by simp
  indep := by simp

lemma layersAux_spec (ps : List (R × ℝ)) : ∀ acc : List (List (R × ℝ)), LayInv F vec acc →
    (∀ q ∈ acc.flatten, ∀ p ∈ ps, p.2 ≤ q.2) → ps.Pairwise (fun p q => q.2 ≤ p.2) →
    (∀ p ∈ ps, vec p.1 ≠ 0) →
    LayInv F vec (layersAux F vec acc ps) ∧
      (layersAux F vec acc ps).flatten.Perm (acc.flatten ++ ps) := by
  induction ps with
  | nil => intro acc h _ _ _; simp [layersAux, h]
  | cons p ps ih =>
    intro acc h hge hsort hne
    rw [List.pairwise_cons] at hsort
    have hinv := place_inv h (fun q hq => hge q hq p List.mem_cons_self)
      (hne p List.mem_cons_self)
    have hge' : ∀ q ∈ (place F vec acc p).flatten, ∀ p' ∈ ps, p'.2 ≤ q.2 := by
      intro q hq p' hp'
      rcases List.mem_append.1 ((flatten_place acc p).subset hq) with h1 | h1
      · exact hge q h1 p' (List.mem_cons_of_mem _ hp')
      · rw [List.mem_singleton] at h1
        subst h1
        exact hsort.1 p' hp'
    obtain ⟨h1, h2⟩ := ih (place F vec acc p) hinv hge' hsort.2
      (fun p' hp' => hne p' (List.mem_cons_of_mem _ hp'))
    refine ⟨h1, ?_⟩
    simp only [layersAux]
    refine h2.trans ?_
    have := (flatten_place (F := F) (vec := vec) acc p).append_right ps
    simpa [List.append_assoc] using this

lemma pairwise_sortDesc (L : List (R × ℝ)) : (sortDesc L).Pairwise (fun p q => q.2 ≤ p.2) := by
  have h := List.pairwise_mergeSort (le := fun p q : R × ℝ => decide (q.2 ≤ p.2))
    (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; linarith)
    (fun a b => by
      rcases le_total a.2 b.2 with h | h <;> simp [h]) L
  exact h.imp (fun hab => by simpa using hab)

lemma perm_sortDesc (L : List (R × ℝ)) : (sortDesc L).Perm L :=
  List.mergeSort_perm L _

/-- The layers partition the input. -/
theorem flatten_layers (L : List (R × ℝ)) (hL : GoodList (F := F) vec L) :
    (layers F vec L).flatten.Perm L := by
  have h := (layersAux_spec (F := F) (vec := vec) (sortDesc L) [] layInv_nil (by simp)
    (pairwise_sortDesc L)
    (fun p hp => hL.ne p ((perm_sortDesc L).subset hp))).2
  simpa [layers] using h.trans (perm_sortDesc L)

/-- The layering invariant holds for the layers of a well-formed list. -/
theorem layers_inv (L : List (R × ℝ)) (hL : GoodList (F := F) vec L) :
    LayInv F vec (layers F vec L) :=
  (layersAux_spec (F := F) (vec := vec) (sortDesc L) [] layInv_nil (by simp)
    (pairwise_sortDesc L) (fun p hp => hL.ne p ((perm_sortDesc L).subset hp))).1

/-- Every record of a well-formed list lies in the span of the first layer. -/
theorem mem_span_layer_zero (L : List (R × ℝ)) (hL : GoodList (F := F) vec L) (p : R × ℝ)
    (hp : p ∈ L) : vec p.1 ∈ vecSpan F vec ((layers F vec L).getD 0 []) := by
  have hp' : p ∈ (layers F vec L).flatten := (flatten_layers L hL).symm.subset hp
  obtain ⟨l, hl, hpl⟩ := List.mem_flatten.1 hp'
  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hl
  have hpm : p ∈ (layers F vec L).getD m [] := by
    rw [List.getD_eq_getElem _ _ hm]; exact hpl
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0
    exact Submodule.subset_span ⟨p, hpm, rfl⟩
  · refine Submodule.span_mono (Set.image_mono ?_) ((layers_inv L hL).desc 0 m h0 p hpm)
    intro q hq
    exact hq.1

section Live

variable {W : Type*} [AddCommGroup W] [Module F W]

lemma liveMass_perm (ℓ : V →ₗ[F] W) {l l' : List (R × ℝ)} (h : l.Perm l') :
    liveMass vec ℓ l = liveMass vec ℓ l' := by
  unfold liveMass
  exact ((h.filter _).map _).sum_eq

lemma liveMass_append (ℓ : V →ₗ[F] W) (l l' : List (R × ℝ)) :
    liveMass vec ℓ (l ++ l') = liveMass vec ℓ l + liveMass vec ℓ l' := by
  unfold liveMass
  simp [List.filter_append]

lemma liveMass_flatten (ℓ : V →ₗ[F] W) (ls : List (List (R × ℝ))) :
    liveMass vec ℓ ls.flatten = (ls.map (liveMass vec ℓ)).sum := by
  induction ls with
  | nil => simp [liveMass]
  | cons l ls ih => rw [List.flatten_cons, liveMass_append, ih, List.map_cons, List.sum_cons]

lemma liveMass_nonneg (ℓ : V →ₗ[F] W) (l : List (R × ℝ)) (hl : ∀ q ∈ l, 0 ≤ q.2) :
    0 ≤ liveMass vec ℓ l := by
  unfold liveMass
  refine List.sum_nonneg (fun x hx => ?_)
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
  exact hl q (List.mem_of_mem_filter hq)

lemma le_liveMass (ℓ : V →ₗ[F] W) (l : List (R × ℝ)) (hl : ∀ q ∈ l, 0 ≤ q.2) {q : R × ℝ}
    (hq : q ∈ l) (hlive : ℓ (vec q.1) ≠ 0) : q.2 ≤ liveMass vec ℓ l := by
  unfold liveMass
  refine List.single_le_sum (fun x hx => ?_) _ (List.mem_map.2 ⟨q, ?_, rfl⟩)
  · obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hx
    exact hl q' (List.mem_of_mem_filter hq')
  · exact List.mem_filter.2 ⟨hq, by simpa using hlive⟩

lemma sum_ge_of_prefix (f : List (R × ℝ) → ℝ) (c : ℝ) :
    ∀ (ls : List (List (R × ℝ))) (m : ℕ), (∀ l ∈ ls, 0 ≤ f l) → m < ls.length →
      (∀ j ≤ m, c ≤ f (ls.getD j [])) → ((m : ℝ) + 1) * c ≤ (ls.map f).sum := by
  intro ls
  induction ls with
  | nil => intro m _ hm; simp at hm
  | cons l ls ih =>
    intro m hf hm hc
    have h0 := hc 0 (Nat.zero_le _)
    simp only [List.getD_cons_zero] at h0
    rw [List.map_cons, List.sum_cons]
    cases m with
    | zero =>
      have := List.sum_nonneg (l := ls.map f) (fun x hx => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact hf y (List.mem_cons_of_mem _ hy))
      simp only [Nat.cast_zero, zero_add, one_mul]
      linarith
    | succ m =>
      have := ih m (fun l' hl' => hf l' (List.mem_cons_of_mem _ hl')) (by simpa using hm)
        (fun j hj => by simpa using hc (j + 1) (by omega))
      push_cast
      linarith

/-- **Descending-layer observation** (note §2): a live record of weight `w` in the note's layer
`i = m + 1` satisfies `i * w ≤ W`, where `W` is the live mass of the input list. -/
theorem descending_layer (L : List (R × ℝ)) (hL : GoodList (F := F) vec L) (ℓ : V →ₗ[F] W)
    (m : ℕ) (p : R × ℝ) (hp : p ∈ (layers F vec L).getD m []) (hlive : ℓ (vec p.1) ≠ 0) :
    ((m : ℝ) + 1) * p.2 ≤ liveMass vec ℓ L := by
  have hperm := flatten_layers L hL
  have hpos : ∀ q ∈ (layers F vec L).flatten, 0 ≤ q.2 :=
    fun q hq => (hL.pos q (hperm.subset hq)).le
  rw [← liveMass_perm ℓ hperm, liveMass_flatten]
  have hm : m < (layers F vec L).length := by
    by_contra hcon
    rw [List.getD_eq_default _ _ (by omega)] at hp
    simp at hp
  refine sum_ge_of_prefix _ _ _ m (fun l hl => liveMass_nonneg ℓ l (fun q hq =>
    hpos q (List.mem_flatten.2 ⟨l, hl, hq⟩))) hm ?_
  · intro j hj
    have hposj : ∀ q ∈ (layers F vec L).getD j [], 0 ≤ q.2 :=
      fun q hq => hpos q (mem_flatten_of_mem_getD hq)
    rcases Nat.lt_or_ge j m with hjm | hjm
    · have hspan := (layers_inv L hL).desc j m hjm p hp
      by_contra hcon
      push Not at hcon
      apply hlive
      have hle : Submodule.span F ((fun q : R × ℝ => vec q.1) ''
          {q | q ∈ (layers F vec L).getD j [] ∧ p.2 ≤ q.2}) ≤ LinearMap.ker ℓ := by
        rw [Submodule.span_le]
        rintro _ ⟨q, ⟨hq, hpq⟩, rfl⟩
        by_contra hq0
        exact absurd (lt_of_le_of_lt (le_liveMass ℓ _ hposj hq hq0) hcon) (not_lt.2 hpq)
      exact hle hspan
    · have : j = m := le_antisymm hj hjm
      subst this
      exact le_liveMass ℓ _ hposj hp hlive

end Live

end Layers

end FilteredWords
