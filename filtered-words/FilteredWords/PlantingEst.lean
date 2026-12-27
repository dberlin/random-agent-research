module

public import FilteredWords.PlantingFlow
public import FilteredWords.PlantingProb

@[expose] public section

/-! # The estimator lists (note §2): unfolding, well-formedness, candidate measures

* `procX_eq`: the unfolding equation of `procX` (child lists are the thinned lists of the children,
  which have lower rank);
* `procX_good`: every list `X g ω` is a `GoodList` (distinct parses, positive masses, nonzero
  vectors) of parses at `g`, of length at most `nPar g`; the same holds for the candidate lists;
* `pl_meas_cand`: the candidate measure of a parse `t` at `g` is
  `[vec t ≠ 0] · Gop wt (child measures) t` ("for each parse there is at most one candidate
  record");
* dependence of the lists on the coins of the gates reachable from `g`. -/

namespace FilteredWords

open Finset

section Meas

variable {R : Type*} [DecidableEq R]

lemma pl_meas_nil (r : R) : meas ([] : List (R × ℝ)) r = 0 := rfl

lemma pl_meas_cons (p : R × ℝ) (L : List (R × ℝ)) (r : R) :
    meas (p :: L) r = (if p.1 = r then p.2 else 0) + meas L r := by
  unfold meas
  by_cases h : p.1 = r <;> simp [h]

lemma pl_meas_eq_sum (L : List (R × ℝ)) (r : R) :
    meas L r = (L.map (fun p => if p.1 = r then p.2 else 0)).sum := by
  induction L with
  | nil => rfl
  | cons p L ih => rw [pl_meas_cons, ih, List.map_cons, List.sum_cons]

lemma pl_meas_append (L₁ L₂ : List (R × ℝ)) (r : R) :
    meas (L₁ ++ L₂) r = meas L₁ r + meas L₂ r := by
  simp [pl_meas_eq_sum]

lemma pl_meas_flatMap {α : Type*} (l : List α) (f : α → List (R × ℝ)) (r : R) :
    meas (l.flatMap f) r = (l.map (fun x => meas (f x) r)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, pl_meas_append, ih, List.map_cons, List.sum_cons]

lemma pl_meas_eq_zero {L : List (R × ℝ)} {r : R} (h : ∀ p ∈ L, p.1 ≠ r) : meas L r = 0 := by
  rw [pl_meas_eq_sum]
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  simp [h p hp]

lemma pl_meas_nonneg {L : List (R × ℝ)} (h : ∀ p ∈ L, 0 ≤ p.2) (r : R) : 0 ≤ meas L r := by
  rw [pl_meas_eq_sum]
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  split_ifs
  · exact h p hp
  · exact le_rfl

lemma pl_mem_of_meas_ne {L : List (R × ℝ)} {r : R} (h : meas L r ≠ 0) : r ∈ L.map Prod.fst := by
  by_contra hc
  exact h (pl_meas_eq_zero fun p hp e => hc (List.mem_map.2 ⟨p, hp, e⟩))

/-- Filtered mass of a list whose identities lie in `s`, as a sum of measures over `s`. -/
lemma pl_sum_filter_eq (s : Finset R) (b : R → Bool) (L : List (R × ℝ))
    (hL : ∀ p ∈ L, p.1 ∈ s) :
    ((L.filter (fun p => b p.1)).map Prod.snd).sum = ∑ t ∈ s, if b t then meas L t else 0 := by
  induction L with
  | nil => simp [pl_meas_nil]
  | cons p L ih =>
    have hp := hL p (by simp)
    have ih' := ih (fun q hq => hL q (by simp [hq]))
    have e : ∀ t ∈ s, (if b t then meas (p :: L) t else 0) =
        (if p.1 = t then (if b p.1 then p.2 else 0) else 0) + (if b t then meas L t else 0) := by
      intro t _
      rw [pl_meas_cons]
      by_cases h1 : p.1 = t
      · subst h1; by_cases h2 : b p.1 <;> simp [h2]
      · by_cases h2 : b t <;> simp [h1, h2]
    rw [sum_congr rfl e, sum_add_distrib, sum_ite_eq s p.1, ite_eq_left hp, ← ih']
    by_cases h2 : b p.1 <;> simp [h2]

lemma pl_meas_map_div (L : List (R × ℝ)) (c : R → ℝ) (r : R) :
    meas (L.map (fun q => (q.1, q.2 / c q.1))) r = meas L r / c r := by
  induction L with
  | nil => simp [pl_meas_nil]
  | cons q L ih =>
    rw [List.map_cons, pl_meas_cons, pl_meas_cons, ih, add_div]
    congr 1
    by_cases h : q.1 = r
    · simp [h]
    · simp [h]

/-- Removing nonpositive masses and records with zero vector: a record with nonzero vector keeps
its measure (masses are nonnegative). -/
lemma pl_meas_filter_ne {V' : Type*} [Zero V'] (vec : R → V') (d : R × ℝ → Bool)
    (hd : ∀ p, d p = true ↔ (0 < p.2 ∧ vec p.1 ≠ 0)) (L : List (R × ℝ))
    (hL : ∀ p ∈ L, 0 ≤ p.2) {r : R} (hr : vec r ≠ 0) :
    meas (L.filter d) r = meas L r := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    have ih' := ih (fun q hq => hL q (by simp [hq]))
    have hp := hL p (by simp)
    rw [List.filter_cons, pl_meas_cons]
    by_cases h1 : p.1 = r
    · subst h1
      by_cases hpos : 0 < p.2
      · rw [ite_eq_left ((hd p).2 ⟨hpos, hr⟩), pl_meas_cons, ih']
      · rw [ite_eq_right (fun h => hpos ((hd p).1 h).1), ih']
        simp [le_antisymm (not_lt.1 hpos) hp]
    · by_cases hb : d p = true
      · rw [ite_eq_left hb, pl_meas_cons, ih']
      · rw [ite_eq_right hb, ih']
        simp [h1]

/-- A record with zero vector has measure zero after the filter. -/
lemma pl_meas_filter_zero {V' : Type*} [Zero V'] (vec : R → V') (d : R × ℝ → Bool)
    (hd : ∀ p, d p = true ↔ (0 < p.2 ∧ vec p.1 ≠ 0)) (L : List (R × ℝ)) {r : R}
    (hr : vec r = 0) : meas (L.filter d) r = 0 := by
  refine pl_meas_eq_zero fun p hp e => ?_
  rw [List.mem_filter, hd] at hp
  exact hp.2.2 (e ▸ hr)

end Meas

namespace Program

variable {F V Pos Sym G Pc : Type*} [Field F] [AddCommGroup V] [Module F V]
variable (P : Program F V Pos Sym G Pc)

lemma pl_flatMap_congr {α β : Type*} {l : List α} {f g : α → List β} (h : ∀ x ∈ l, f x = g x) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h a (by simp), ih (fun x hx => h x (by simp [hx]))]

variable [DecidableEq G] [Fintype Pos] [DecidableEq Pos] [Fintype Pc]

omit [DecidableEq Pos] in
lemma pl_mem_cand {wt : Pos → Sym → ℝ} {g : G} {Y : G → List (Tree Pc × ℝ)} {p : Tree Pc × ℝ} :
    p ∈ P.cand wt g Y ↔ ∃ π, P.owner π = g ∧ p ∈ P.pieceCands wt g Y π := by
  unfold cand
  simp

omit [DecidableEq G] [DecidableEq Pos] in
lemma pl_mem_pieceCands {wt : Pos → Sym → ℝ} {g : G} {Y : G → List (Tree Pc × ℝ)} {π : Pc}
    {p : Tree Pc × ℝ} (hp : p ∈ P.pieceCands wt g Y π) :
    0 < p.2 ∧ P.vec p.1 ≠ 0 ∧
    ((P.arity π = 0 ∧ p.1 = .leaf π) ∨
     (P.arity π = 1 ∧ ∃ q ∈ Y (P.child1 π), p.1 = .un π q.1) ∨
     (P.arity π ≠ 0 ∧ P.arity π ≠ 1 ∧ ∃ q₁ ∈ Y (P.child1 π), ∃ q₂ ∈ Y (P.child2 π),
        p.1 = .bin π q₁.1 q₂.1)) := by
  unfold pieceCands at hp
  rw [List.mem_filter] at hp
  obtain ⟨hm, hd⟩ := hp
  simp only [decide_eq_true_eq] at hd
  refine ⟨hd.1, hd.2, ?_⟩
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hm
  split_ifs at hr with h0 h1
  · simp only [List.mem_singleton] at hr
    subst hr
    exact Or.inl ⟨h0, rfl⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
    exact Or.inr (Or.inl ⟨h1, q, hq, rfl⟩)
  · obtain ⟨q₁, hq₁, hr'⟩ := List.mem_flatMap.1 hr
    obtain ⟨q₂, hq₂, rfl⟩ := List.mem_map.1 hr'
    exact Or.inr (Or.inr ⟨h0, h1, q₁, hq₁, q₂, hq₂, rfl⟩)

omit [DecidableEq G] [DecidableEq Pos] in
lemma pl_top_pieceCands {wt : Pos → Sym → ℝ} {g : G} {Y : G → List (Tree Pc × ℝ)} {π : Pc}
    {p : Tree Pc × ℝ} (hp : p ∈ P.pieceCands wt g Y π) : p.1.top = π := by
  obtain ⟨-, -, h⟩ := P.pl_mem_pieceCands hp
  rcases h with ⟨_, h⟩ | ⟨_, q, _, h⟩ | ⟨_, _, q₁, _, q₂, _, h⟩ <;> rw [h] <;> rfl

lemma pl_cand_congr (hP : P.WF) (wt : Pos → Sym → ℝ) (g : G) {Y Y' : G → List (Tree Pc × ℝ)}
    (h : ∀ c, P.Edge g c → Y c = Y' c) : P.cand wt g Y = P.cand wt g Y' := by
  unfold cand
  refine pl_flatMap_congr fun π hπ => ?_
  have hπ' : P.owner π = g := by simpa using hπ
  have har := hP.arity_le π
  unfold pieceCands
  split_ifs with h0 h1
  · rfl
  · rw [h _ ⟨π, hπ', Or.inl ⟨by omega, rfl⟩⟩]
  · rw [h _ ⟨π, hπ', Or.inl ⟨by omega, rfl⟩⟩, h _ ⟨π, hπ', Or.inr ⟨by omega, rfl⟩⟩]

/-- The unfolding equation of `procX`: the child lists are the thinned lists of the children. -/
theorem procX_eq (hP : P.WF) (wt : Pos → Sym → ℝ)
    (thin : (n : ℕ) → List (Tree Pc × ℝ) → Coin n → List (Tree Pc × ℝ)) (ω : P.Tape hP) (g : G) :
    P.procX hP wt thin ω g =
      thin (P.nPar hP g) (P.cand wt g (fun h => P.procX hP wt thin ω h)) (ω g) := by
  rw [procX]
  congr 1
  refine P.pl_cand_congr hP wt g fun c hc => ?_
  rw [ite_eq_left (P.pl_edge_rank hP hc)]

/-! ## Well-formedness of the lists -/

variable [DecidableEq Pc]

lemma pl_cand_good (hP : P.WF) (wt : Pos → Sym → ℝ) (g : G) (Y : G → List (Tree Pc × ℝ))
    (hY : ∀ c, P.Edge g c → GoodList (F := F) P.vec (Y c) ∧ ∀ p ∈ Y c, p.1 ∈ P.parses hP c) :
    GoodList (F := F) P.vec (P.cand wt g Y) ∧ (∀ p ∈ P.cand wt g Y, p.1 ∈ P.parses hP g) ∧
      (P.cand wt g Y).length ≤ P.nPar hP g := by
  -- membership
  have hmem : ∀ p ∈ P.cand wt g Y, p.1 ∈ P.parses hP g := by
    intro p hp
    obtain ⟨π, hπ, hp⟩ := P.pl_mem_cand.1 hp
    obtain ⟨-, -, h⟩ := P.pl_mem_pieceCands hp
    have har := hP.arity_le π
    rw [mem_parses]
    rcases h with ⟨h0, e⟩ | ⟨h1, q, hq, e⟩ | ⟨h0, h1, q₁, hq₁, q₂, hq₂, e⟩ <;> rw [e]
    · exact ⟨h0, hπ⟩
    · have := (hY _ ⟨π, hπ, Or.inl ⟨by omega, rfl⟩⟩).2 q hq
      rw [mem_parses] at this
      exact ⟨⟨h1, this.2, this.1⟩, hπ⟩
    · have m1 := (hY _ ⟨π, hπ, Or.inl ⟨by omega, rfl⟩⟩).2 q₁ hq₁
      have m2 := (hY _ ⟨π, hπ, Or.inr ⟨by omega, rfl⟩⟩).2 q₂ hq₂
      rw [mem_parses] at m1 m2
      exact ⟨⟨by omega, m1.2, m2.2, m1.1, m2.1⟩, hπ⟩
  -- distinct identities
  have hnd : ((P.cand wt g Y).map Prod.fst).Nodup := by
    unfold cand
    rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun π hπ => ?_, ?_⟩
    · have hπ' : P.owner π = g := by simpa using hπ
      have har := hP.arity_le π
      unfold pieceCands
      refine List.Nodup.sublist (List.Sublist.map _ (List.filter_sublist)) ?_
      rw [List.map_map]
      have e1 : (Prod.fst ∘ fun r : Tree Pc × ℝ => (r.1, r.2 / (P.mult g (P.word r.1) : ℝ))) =
          Prod.fst := rfl
      rw [e1]
      split_ifs with h0 h1
      · simp
      · rw [List.map_map]
        have := ((hY _ ⟨π, hπ', Or.inl ⟨by omega, rfl⟩⟩).1).nodup
        have e2 : (Prod.fst ∘ fun r : Tree Pc × ℝ => (Tree.un π r.1, r.2)) =
            Tree.un π ∘ Prod.fst := rfl
        rw [e2, ← List.map_map]
        exact this.map (fun a b h => (Tree.un.inj h).2)
      · rw [List.map_flatMap, List.nodup_flatMap]
        have n1 := ((hY _ ⟨π, hπ', Or.inl ⟨by omega, rfl⟩⟩).1).nodup
        have n2 := ((hY _ ⟨π, hπ', Or.inr ⟨by omega, rfl⟩⟩).1).nodup
        refine ⟨fun q₁ _ => ?_, ?_⟩
        · rw [List.map_map]
          have e2 : (Prod.fst ∘ fun r₂ : Tree Pc × ℝ => (Tree.bin π q₁.1 r₂.1, q₁.2 * r₂.2)) =
              Tree.bin π q₁.1 ∘ Prod.fst := rfl
          rw [e2, ← List.map_map]
          exact n2.map (fun a b h => (Tree.bin.inj h).2.2)
        · rw [List.Nodup, List.pairwise_map] at n1
          refine n1.imp fun {a b} hab => ?_
          rw [Function.onFun, List.disjoint_left]
          intro x hx hx'
          simp only [List.map_map, List.mem_map, Function.comp] at hx hx'
          obtain ⟨u, _, rfl⟩ := hx
          obtain ⟨v, _, hv⟩ := hx'
          exact hab (Tree.bin.inj hv).2.1.symm
    · refine List.Nodup.pairwise_of_forall_ne (Finset.nodup_toList _) fun a _ b _ hab => ?_
      rw [Function.onFun, List.disjoint_left]
      intro x hx hx'
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      obtain ⟨p', hp', e⟩ := List.mem_map.1 hx'
      have t1 := P.pl_top_pieceCands hp
      have t2 := P.pl_top_pieceCands hp'
      rw [e] at t2
      exact hab (t1.symm.trans t2)
  refine ⟨⟨hnd, fun p hp => ?_, fun p hp => ?_⟩, hmem, ?_⟩
  · obtain ⟨π, _, hp⟩ := P.pl_mem_cand.1 hp
    exact (P.pl_mem_pieceCands hp).1
  · obtain ⟨π, _, hp⟩ := P.pl_mem_cand.1 hp
    exact (P.pl_mem_pieceCands hp).2.1
  · rw [← List.length_map Prod.fst, ← List.toFinset_card_of_nodup hnd, nPar]
    refine Finset.card_le_card fun t ht => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ht)
    exact hmem p hp

omit [DecidableEq G] [Fintype Pos] in
lemma pl_good_length {g : G} (hP : P.WF) {L : List (Tree Pc × ℝ)}
    (hnd : (L.map Prod.fst).Nodup) (hmem : ∀ p ∈ L, p.1 ∈ P.parses hP g) :
    L.length ≤ P.nPar hP g := by
  rw [← List.length_map Prod.fst, ← List.toFinset_card_of_nodup hnd, nPar]
  refine Finset.card_le_card fun t ht => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ht)
  exact hmem p hp

variable {W : Type*} [AddCommGroup W] [Module F W]

/-- Every thinned list is a good list of distinct parses at its gate, of length at most
`nPar g`; so is every candidate list. -/
theorem procX_good (hP : P.WF) (wt : Pos → Sym → ℝ) {K : ℝ}
    {thin : (n : ℕ) → List (Tree Pc × ℝ) → Coin n → List (Tree Pc × ℝ)}
    (hthin : ThinProps F V W P.vec K thin) (ω : P.Tape hP) :
    ∀ g : G,
      (GoodList (F := F) P.vec (P.procX hP wt thin ω g) ∧
        (∀ p ∈ P.procX hP wt thin ω g, p.1 ∈ P.parses hP g) ∧
        (P.procX hP wt thin ω g).length ≤ P.nPar hP g) ∧
      (GoodList (F := F) P.vec (P.cand wt g (fun h => P.procX hP wt thin ω h)) ∧
        (∀ p ∈ P.cand wt g (fun h => P.procX hP wt thin ω h), p.1 ∈ P.parses hP g) ∧
        (P.cand wt g (fun h => P.procX hP wt thin ω h)).length ≤ P.nPar hP g) := by
  intro g
  induction hr : P.rank g using Nat.strong_induction_on generalizing g with
  | _ n ih =>
  have hc := P.pl_cand_good hP wt g (fun h => P.procX hP wt thin ω h) (fun c hc => by
    have := (ih (P.rank c) (hr ▸ P.pl_edge_rank hP hc) c rfl).1
    exact ⟨this.1, this.2.1⟩)
  refine ⟨?_, hc⟩
  rw [P.procX_eq hP wt thin ω g]
  have g1 := hthin.good _ _ hc.1 hc.2.2 (ω g)
  have hmem : ∀ p ∈ thin (P.nPar hP g) (P.cand wt g (fun h => P.procX hP wt thin ω h)) (ω g),
      p.1 ∈ P.parses hP g := by
    intro p hp
    obtain ⟨q, hq, e⟩ := List.mem_map.1 (hthin.sub _ _ hc.1 hc.2.2 (ω g) p hp)
    rw [← e]; exact hc.2.1 q hq
  exact ⟨g1, hmem, P.pl_good_length hP g1.nodup hmem⟩

end Program

end FilteredWords
