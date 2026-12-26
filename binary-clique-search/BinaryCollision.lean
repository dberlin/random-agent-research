module

public import Mathlib

/-!
# A one-sided almost-complete graph with a short block search protocol

For Definition 3.1 and Theorem 6.2 of doi:10.4230/LIPIcs.ICALP.2026.151,
take `N = 2^m`, block size `n = N²`, and `k = N+1`. A cross-block pair is
missing exactly when its Bob letters agree. Only the printed, one-sided
condition is asserted. The protocol uses no randomness or advice.
-/

@[expose] public section

namespace BinaryClique

abbrev Letter (m : ℕ) := Fin (2 ^ m)
abbrev Block (m : ℕ) := Fin (2 ^ m + 1)
abbrev Vertex (m : ℕ) := Block m × Letter m × Letter m
abbrev Input (m : ℕ) := Block m → Letter m
abbrev Edge (m : ℕ) := Vertex m × Vertex m

variable {m : ℕ}

def graph (m : ℕ) : SimpleGraph (Vertex m) where
  Adj u v := u.1 ≠ v.1 ∧ u.2.2 ≠ v.2.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem blockSize (m : ℕ) : Fintype.card (Letter m × Letter m) = (2 ^ m) ^ 2 := by
  simp [Letter, sq]

/-- The ordered block pair is arbitrary. Only Bob's second letter varies. -/
def OneSided (G : SimpleGraph (Vertex m)) (s : ℕ) : Prop :=
  ∀ i j : Block m, i ≠ j → ∀ a b c : Letter m,
    {d : Letter m | ¬ G.Adj (i, a, b) (j, c, d)}.ncard ≤ s

theorem missingLine {i j : Block m} (h : i ≠ j) (a b c : Letter m) :
    {d : Letter m | ¬ (graph m).Adj (i, a, b) (j, c, d)} = {b} := by
  ext d
  simp [graph, h, eq_comm]

theorem oneSided (m : ℕ) : OneSided (graph m) 1 := by
  intro i j h a b c
  rw [missingLine h, Set.ncard_singleton]

/-- With Bob's letters equal, *all* choices of the other Alice letter fail. -/
theorem reverseLine (i j : Block m) (a b : Letter m) :
    {c : Letter m | ¬ (graph m).Adj (i, a, b) (j, c, b)}.ncard = 2 ^ m := by
  simp [graph, Set.ncard_univ, Nat.card_eq_fintype_card, Letter]

def selected (x y : Input m) (i : Block m) : Vertex m := (i, x i, y i)

def collisions (y : Input m) : Finset (Block m ×ₗ Block m) :=
  Finset.univ.filter fun p => (ofLex p).1 < (ofLex p).2 ∧ y (ofLex p).1 = y (ofLex p).2

theorem collisions_nonempty (y : Input m) : (collisions y).Nonempty := by
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt y (by simp [Block, Letter])
  rcases hij.lt_or_gt with h | h
  · exact ⟨toLex (i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, he⟩⟩
  · exact ⟨toLex (j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, he.symm⟩⟩

/-- Bob takes the lexicographically first ordered collision. -/
def collision (y : Input m) : Block m × Block m :=
  ofLex ((collisions y).min' (collisions_nonempty y))

theorem collision_spec (y : Input m) :
    (collision y).1 < (collision y).2 ∧ y (collision y).1 = y (collision y).2 :=
  (Finset.mem_filter.mp ((collisions y).min'_mem (collisions_nonempty y))).2

theorem noTransversal (m : ℕ) :
    ¬ ∃ x y : Input m, (graph m).IsClique (Set.range (selected x y)) := by
  rintro ⟨x, y, h⟩
  obtain ⟨hlt, he⟩ := collision_spec y
  have hn : selected x y (collision y).1 ≠ selected x y (collision y).2 :=
    fun e => hlt.ne (congrArg Prod.fst e)
  exact (h (Set.mem_range_self _) (Set.mem_range_self _) hn).2 he

/-! Each field below is an actual fixed-width binary word. Unused index codes
are decoded to zero, making Alice's reply and the leaf label total functions. -/

abbrev BobWord (m : ℕ) := BitVec (m + 1) × BitVec (m + 1) × BitVec m
abbrev AliceWord (m : ℕ) := BitVec m × BitVec m
abbrev Transcript (m : ℕ) := BobWord m × AliceWord m

def pack (i : Block m) : BitVec (m + 1) :=
  BitVec.ofFin (i.castLE (by
    rw [pow_succ]
    have : 0 < 2 ^ m := by positivity
    omega))

def unpack (w : BitVec (m + 1)) : Block m :=
  if h : w.toFin.val < 2 ^ m + 1 then ⟨w.toFin.val, h⟩ else 0

private theorem unpack_pack (i : Block m) : unpack (pack i) = i := by
  simp [unpack, pack, i.isLt]

def bob (y : Input m) : BobWord m :=
  let p := collision y
  (pack p.1, pack p.2, BitVec.ofFin (y p.1))

def alice (x : Input m) (b : BobWord m) : AliceWord m :=
  (BitVec.ofFin (x (unpack b.1)), BitVec.ofFin (x (unpack b.2.1)))

def transcript (x y : Input m) : Transcript m :=
  let b := bob y
  (b, alice x b)

/-- A common label for both parties, with no input beyond the transcript. -/
def decode (t : Transcript m) : Edge m :=
  let b := t.1
  let a := t.2
  ((unpack b.1, a.1.toFin, b.2.2.toFin), (unpack b.2.1, a.2.toFin, b.2.2.toFin))

def Valid (G : SimpleGraph (Vertex m)) (x y : Input m) (e : Edge m) : Prop :=
  ∃ i j : Block m, i < j ∧ e = (selected x y i, selected x y j) ∧ ¬ G.Adj e.1 e.2

theorem correct (x y : Input m) : Valid (graph m) x y (decode (transcript x y)) := by
  obtain ⟨hlt, he⟩ := collision_spec y
  refine ⟨_, _, hlt, ?_, ?_⟩
  · simp [transcript, bob, alice, decode, unpack_pack, selected, he]
  · simp [transcript, bob, decode, graph]

private theorem card_word (w : ℕ) : Fintype.card (BitVec w) = 2 ^ w := by
  let e : BitVec w ≃ Fin (2 ^ w) :=
    ⟨BitVec.toFin, BitVec.ofFin, BitVec.ofFin_toFin, BitVec.toFin_ofFin⟩
  exact (Fintype.card_congr e).trans (Fintype.card_fin _)

/-- Count even the binary words that never occur, including unused index codes. -/
theorem transcriptCard (m : ℕ) : Fintype.card (Transcript m) = 2 ^ (5 * m + 2) := by
  simp only [Transcript, BobWord, AliceWord, Fintype.card_prod, card_word, ← pow_add]
  congr 1
  omega

theorem reachableBound (m : ℕ) :
    (Set.range (fun p : Input m × Input m => transcript p.1 p.2)).ncard ≤ 2 ^ (5 * m + 2) := by
  refine (Set.ncard_le_ncard (Set.subset_univ _)).trans ?_
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, transcriptCard]

open Filter

/-- The explicit bit budget beats every positive constant times the printed
`s = 1` lower-bound scale `sqrt(n^0.45)` for all sufficiently large `m`. -/
theorem belowScale (c : ℝ) (hc : 0 < c) :
    ∀ᶠ m : ℕ in atTop,
      (5 * m + 2 : ℝ) < c * Real.sqrt ((((2 : ℝ) ^ m) ^ (2 : ℕ)) ^ (9 / 20 : ℝ)) := by
  have hbase : 1 < (2 : ℝ) ^ (9 / 20 : ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt 1 hbase
  filter_upwards [hlim.eventually_lt_const (show 0 < c / 7 by positivity),
    eventually_gt_atTop (0 : ℕ)] with m hm hmpos
  rw [pow_one, div_lt_iff₀ (by positivity)] at hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hmpos
  have he : Real.sqrt ((((2 : ℝ) ^ m) ^ (2 : ℕ)) ^ (9 / 20 : ℝ)) =
      ((2 : ℝ) ^ (9 / 20 : ℝ)) ^ m := by
    rw [← Real.rpow_natCast_mul (by positivity), mul_comm, Real.rpow_mul_natCast (by positivity),
      Real.sqrt_sq (by positivity), ← Real.rpow_natCast_mul (by positivity), mul_comm,
      Real.rpow_mul_natCast (by positivity)]
  rw [he]
  linarith only [hm, hm1]

/-- A family of counterexamples to the one-sided statement, using the actual
Bob-then-Alice transcript and a single decoder for the two full vertices. -/
theorem counterexample (c : ℝ) (hc : 0 < c) :
    ∀ᶠ m : ℕ in atTop,
      OneSided (graph m) 1 ∧
      (¬ ∃ x y : Input m, (graph m).IsClique (Set.range (selected x y))) ∧
      (∀ x y : Input m, Valid (graph m) x y (decode (transcript x y))) ∧
      Fintype.card (Transcript m) = 2 ^ (5 * m + 2) ∧
      (5 * m + 2 : ℝ) < c * Real.sqrt ((((2 : ℝ) ^ m) ^ (2 : ℕ)) ^ (9 / 20 : ℝ)) := by
  filter_upwards [belowScale c hc] with m hm
  exact ⟨oneSided m, noTransversal m, correct, transcriptCard m, hm⟩

end BinaryClique
