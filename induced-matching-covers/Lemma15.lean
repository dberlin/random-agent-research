import Mathlib
import Hypercube

/-!
# Lemma 15: the largest induced matchings of `Q k` and `Qp k`

Let `k ≥ 2` and let `H` be a graph on `Cube k` containing the hypercube `Q k` (we use `H = Q k`
and `H = Qp k`). For an induced matching `M` of `H` let `X` (`cov M`) be the set of vertices it
covers, so `|X| = 2 |M|` (`card_cov`).

* A square `{x, x + e_i, x + e_j, x + e_i + e_j}` contains at most two vertices of `X`
  (`square_le`): three of its vertices contain a path `a b c` of `Q k`, and if all three are
  covered, then `ab` and `bc` are edges of `M` at `b`.
* The squares in two fixed directions `i ≠ j` partition the vertices, so `|X| ≤ 2^k / 2` and
  `|M| ≤ 2^k / 4` (`four_mul_card_le`).
* If `|M| = 2^k / 4`, every square contains exactly two vertices of `X` (`sq_eq_two`). If `M`
  contains an edge in direction `j`, the fibres in direction `j` are alternately full and empty,
  and `M = M_(j,p)` (`eq_cubeM_of_mem`). If `H = Qp k` and `M` has only antipodal edges, `X`
  contains no edge of `Q k`, so it is closed under changing two coordinates, hence a parity class,
  and `M` is an antipodal matching (`eq_antiM_of_mem`).

`lemma15_cube` and `lemma15_cubePlus` state Lemma 15. The paper deduces the statement for `Qp k`
from the one for `Q (k+1)` through the double cover (Lemma 14); here it is proved directly by the
same square argument, which applies to `Qp k` because `Qp k` contains `Q k`.
-/

namespace InducedMatchingCovers

open Finset

set_option linter.unusedSectionVars false

variable {k : ℕ}

lemma flp_comm (x : Cube k) (i j : Fin k) : flp (flp x i) j = flp (flp x j) i := by
  ext l
  by_cases hi : l = i
  · subst hi
    by_cases hj : l = j
    · subst hj; rfl
    · rw [flp_of_ne hj, flp_self, flp_self, flp_of_ne hj]
  · by_cases hj : l = j
    · subst hj; rw [flp_self, flp_of_ne hi, flp_of_ne hi, flp_self]
    · rw [flp_of_ne hj, flp_of_ne hi, flp_of_ne hi, flp_of_ne hj]

/-- Splitting a sum over a set closed under `flp · i` by the value of coordinate `i`. -/
lemma sum_split_coord (s : Finset (Cube k)) (i : Fin k) (hs : ∀ y ∈ s, flp y i ∈ s)
    (g : Cube k → ℕ) :
    ∑ y ∈ s, g y = ∑ y ∈ s.filter (fun y => y i = false), (g y + g (flp y i)) := by
  rw [← Finset.sum_filter_add_sum_filter_not s (fun y => y i = false), Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_nbij' (fun y => flp y i) (fun y => flp y i) ?_ ?_ ?_ ?_ ?_
  · intro y hy
    rw [Finset.mem_filter] at hy ⊢
    refine ⟨hs y hy.1, ?_⟩
    rw [flp_self]; simpa using hy.2
  · intro y hy
    rw [Finset.mem_filter] at hy ⊢
    refine ⟨hs y hy.1, ?_⟩
    rw [flp_self, hy.2]; simp
  · intro y _; exact flp_flp y i
  · intro y _; exact flp_flp y i
  · intro y _; rw [flp_flp]

lemma card_two_coords (i j : Fin k) (hij : i ≠ j) :
    4 * (univ.filter (fun x : Cube k => x i = false ∧ x j = false)).card = 2 ^ k := by
  rw [← card_coord_false i, ← Finset.filter_filter]
  have := card_halve (univ.filter (fun x : Cube k => x i = false)) (fun x => x j = false)
    (fun x => flp x j) (fun x hx => by
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, by rw [flp_of_ne hij]; exact hx.2⟩)
    (fun x => flp_flp x j) (fun x _ => by rw [flp_self]; cases x j <;> simp)
  omega

/-- Induction on the number of coordinates in `S` at which `y` differs from `a`. -/
lemma dist_induction (a : Cube k) (S : Finset (Fin k)) (P : Cube k → Prop)
    (h0 : ∀ y, (∀ l ∈ S, y l = a l) → P y)
    (hstep : ∀ y l, l ∈ S → y l ≠ a l → P (flp y l) → P y) : ∀ y, P y := by
  have key : ∀ d, ∀ y, (S.filter (fun l => y l ≠ a l)).card = d → P y := by
    intro d
    induction d with
    | zero =>
      intro y hy
      apply h0
      intro l hl
      by_contra hne
      have : l ∈ S.filter (fun l => y l ≠ a l) := Finset.mem_filter.mpr ⟨hl, hne⟩
      rw [Finset.card_eq_zero] at hy
      rw [hy] at this
      simp at this
    | succ d ih =>
      intro y hy
      obtain ⟨l, hl⟩ := Finset.card_pos.mp (by omega : 0 < (S.filter (fun l => y l ≠ a l)).card)
      rw [Finset.mem_filter] at hl
      refine hstep y l hl.1 hl.2 (ih _ ?_)
      have hset : S.filter (fun l' => flp y l l' ≠ a l') =
          (S.filter (fun l' => y l' ≠ a l')).erase l := by
        ext l'
        rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_filter]
        by_cases h : l' = l
        · subst h
          rw [flp_self]
          constructor
          · rintro ⟨-, h2⟩
            exact absurd (by cases hy' : y l' <;> cases ha : a l' <;> simp_all) h2
          · rintro ⟨h1, -⟩; exact absurd rfl h1
        · rw [flp_of_ne h]
          exact ⟨fun h' => ⟨h, h'⟩, fun h' => h'.2⟩
      rw [hset, Finset.card_erase_of_mem (Finset.mem_filter.mpr hl)]
      omega
  exact fun y => key _ y rfl

section Square

variable (H : SimpleGraph (Cube k)) (M : Finset (Sym2 (Cube k)))

open Classical in
/-- The vertices covered by `M`. -/
noncomputable def cov : Finset (Cube k) := univ.filter (fun x => ∃ e ∈ M, x ∈ e)

open Classical in
/-- Indicator of a covered vertex. -/
noncomputable def ind (x : Cube k) : ℕ := if x ∈ cov M then 1 else 0

/-- Number of covered vertices in the square at `x` in directions `i`, `j`. -/
noncomputable def sq (i j : Fin k) (x : Cube k) : ℕ :=
  ind M x + ind M (flp x i) + ind M (flp x j) + ind M (flp (flp x i) j)

lemma mem_cov {x : Cube k} : x ∈ cov M ↔ ∃ e ∈ M, x ∈ e := by
  classical
  simp [cov]

variable (hsub : ∀ e ∈ M, e ∈ H.edgeSet)
  (hmatch : ∀ e ∈ M, ∀ f ∈ M, ∀ x, x ∈ e → x ∈ f → e = f)
  (hind : ∀ u w, H.Adj u w → (∃ e ∈ M, u ∈ e) → (∃ f ∈ M, w ∈ f) → s(u, w) ∈ M)

include hsub hmatch in
/-- An induced matching covers `2 |M|` vertices. -/
lemma card_cov : (cov M).card = 2 * M.card := by
  classical
  have hU : cov M = M.biUnion (fun e => univ.filter (fun x => x ∈ e)) := by
    ext x; simp [cov]
  rw [hU, Finset.card_biUnion]
  · rw [Finset.sum_const_nat (m := 2), mul_comm]
    intro e he
    have h := hsub e he
    revert h
    induction e using Sym2.ind with
    | _ a b =>
      intro h
      rw [SimpleGraph.mem_edgeSet] at h
      have : univ.filter (fun x => x ∈ s(a, b)) = {a, b} := by
        ext x; simp [Sym2.mem_iff]
      rw [this, Finset.card_pair h.ne]
  · intro e he f hf hef
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    rw [Finset.mem_filter] at hx hx'
    exact hef (hmatch e he f hf x hx.2 hx'.2)

include hmatch hind in
lemma no_path {a b c : Cube k} (ha : a ∈ cov M) (hb : b ∈ cov M) (hc : c ∈ cov M)
    (hab : H.Adj a b) (hbc : H.Adj b c) (hac : a ≠ c) : False := by
  rw [mem_cov] at ha hb hc
  have e1 := hind a b hab ha hb
  have e2 := hind b c hbc hb hc
  have := hmatch _ e1 _ e2 b (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)
  rcases Sym2.eq_iff.mp this with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact hab.ne h1
  · exact hac h1

variable (hQH : Q k ≤ H)

include hmatch hind hQH in
/-- A square contains at most two covered vertices. -/
lemma square_le {i j : Fin k} (hij : i ≠ j) (x : Cube k) : sq M i j x ≤ 2 := by
  classical
  have a1 : H.Adj x (flp x i) := hQH ⟨i, rfl⟩
  have a2 : H.Adj x (flp x j) := hQH ⟨j, rfl⟩
  have a3 : H.Adj (flp x i) (flp (flp x i) j) := hQH ⟨j, rfl⟩
  have a4 : H.Adj (flp x j) (flp (flp x i) j) := hQH ⟨i, flp_comm x i j⟩
  have d1 : flp x i ≠ flp x j := fun h => hij (flp_index_inj h)
  have d2 : x ≠ flp (flp x i) j := fun h => hij (eq_of_flp_flp h.symm)
  unfold sq ind
  by_cases h1 : x ∈ cov M <;> by_cases h2 : flp x i ∈ cov M <;>
    by_cases h3 : flp x j ∈ cov M <;> by_cases h4 : flp (flp x i) j ∈ cov M <;>
    simp only [h1, h2, h3, h4, ite_true, ite_false] <;>
    first
    | omega
    | exact (no_path H M hmatch hind h2 h1 h3 a1.symm a2 d1).elim
    | exact (no_path H M hmatch hind h1 h2 h4 a1 a3 d2).elim
    | exact (no_path H M hmatch hind h1 h3 h4 a2 a4 d2).elim
    | exact (no_path H M hmatch hind h2 h4 h3 a3 a4.symm d1).elim

include hmatch hind hQH in
lemma sq_sum (i j : Fin k) (hij : i ≠ j) :
    (cov M).card = ∑ y ∈ univ.filter (fun x : Cube k => x i = false ∧ x j = false),
      sq M i j y := by
  classical
  have h1 : (cov M).card = ∑ y : Cube k, ind M y := by
    unfold ind; rw [Finset.sum_boole]; simp [cov]
  rw [h1, sum_split_coord univ i (fun _ _ => Finset.mem_univ _),
    sum_split_coord _ j (fun y hy => by
      rw [Finset.mem_filter] at hy ⊢
      exact ⟨Finset.mem_univ _, by rw [flp_of_ne hij]; exact hy.2⟩),
    Finset.filter_filter]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  unfold sq
  rw [flp_comm y j i]
  ring

include hsub hmatch hind hQH in
/-- **Lemma 15, bound.** An induced matching of a graph on `Cube k` containing `Q k` has at most
`2^k / 4` edges. -/
theorem four_mul_card_le (hk : 2 ≤ k) : 4 * M.card ≤ 2 ^ k := by
  set i : Fin k := ⟨0, by omega⟩
  set j : Fin k := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  have hc := card_cov H M hsub hmatch
  have hs := sq_sum H M hmatch hind hQH i j hij
  have hle : ∑ y ∈ univ.filter (fun x : Cube k => x i = false ∧ x j = false), sq M i j y ≤
      ∑ y ∈ univ.filter (fun x : Cube k => x i = false ∧ x j = false), 2 :=
    Finset.sum_le_sum (fun y _ => square_le H M hmatch hind hQH hij y)
  rw [Finset.sum_const, smul_eq_mul] at hle
  have := card_two_coords i j hij
  omega

lemma sq_flp_left (i j : Fin k) (x : Cube k) : sq M i j (flp x i) = sq M i j x := by
  unfold sq; rw [flp_flp]; ring

lemma sq_flp_right (i j : Fin k) (x : Cube k) : sq M i j (flp x j) = sq M i j x := by
  unfold sq
  rw [flp_flp, flp_comm (flp x j) i j, flp_flp, flp_comm x j i]
  ring

include hsub hmatch hind hQH in
/-- In the case of equality every square contains exactly two covered vertices. -/
theorem sq_eq_two (heq : 4 * M.card = 2 ^ k) {i j : Fin k} (hij : i ≠ j) (x : Cube k) :
    sq M i j x = 2 := by
  have hc := card_cov H M hsub hmatch
  have hs := sq_sum H M hmatch hind hQH i j hij
  have h4 := card_two_coords i j hij
  have hall : ∀ y ∈ univ.filter (fun x : Cube k => x i = false ∧ x j = false),
      sq M i j y = 2 := by
    have hle : ∀ y ∈ univ.filter (fun x : Cube k => x i = false ∧ x j = false),
        sq M i j y ≤ 2 := fun y _ => square_le H M hmatch hind hQH hij y
    refine (Finset.sum_eq_sum_iff_of_le hle).mp ?_
    rw [← hs, Finset.sum_const, smul_eq_mul]
    omega
  set x1 := if x i = false then x else flp x i with hx1
  have hx1i : x1 i = false := by
    rw [hx1]; split_ifs with h
    · exact h
    · rw [flp_self]; simpa using h
  have hsq1 : sq M i j x1 = sq M i j x := by
    rw [hx1]; split_ifs
    · rfl
    · exact sq_flp_left M i j x
  set x2 := if x1 j = false then x1 else flp x1 j with hx2
  have hx2i : x2 i = false := by
    rw [hx2]; split_ifs
    · exact hx1i
    · rw [flp_of_ne hij]; exact hx1i
  have hx2j : x2 j = false := by
    rw [hx2]; split_ifs with h
    · exact h
    · rw [flp_self]; simpa using h
  have hsq2 : sq M i j x2 = sq M i j x1 := by
    rw [hx2]; split_ifs
    · rfl
    · exact sq_flp_right M i j x1
  rw [← hsq1, ← hsq2]
  exact hall x2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx2i, hx2j⟩)

/-- Covered vertices in the fibre `{y, y + e_j}`. -/
noncomputable def fib (j : Fin k) (y : Cube k) : ℕ := ind M y + ind M (flp y j)

include hsub hmatch hind hQH in
/-- In the case of equality, an edge of `M` in direction `j` forces `M = M_(j,p)`. -/
theorem eq_cubeM_of_mem (heq : 4 * M.card = 2 ^ k) {a : Cube k} {j : Fin k}
    (ha : s(a, flp a j) ∈ M) : M = cubeM k j (rp a j) := by
  classical
  have hk : 2 ≤ k := by
    by_contra h
    have : k ≤ 1 := by omega
    have hM : 0 < M.card := Finset.card_pos.mpr ⟨_, ha⟩
    interval_cases k <;> omega
  have hnext : ∀ y l, l ≠ j → fib M j y + fib M j (flp y l) = 2 := by
    intro y l hl
    have := sq_eq_two H M hsub hmatch hind hQH heq hl y
    unfold sq at this; unfold fib
    omega
  have hfa : fib M j a = 2 := by
    unfold fib ind
    rw [ite_eq_left_of_eq_true _ _ (eq_true ((mem_cov M).mpr ⟨_, ha, Sym2.mem_mk_left _ _⟩)),
      ite_eq_left_of_eq_true _ _ (eq_true ((mem_cov M).mpr ⟨_, ha, Sym2.mem_mk_right _ _⟩))]
  have hfib_flp : ∀ y, fib M j (flp y j) = fib M j y := by
    intro y; unfold fib; rw [flp_flp]; ring
  have hrp_eq : ∀ y, (∀ l ∈ univ.erase j, y l = a l) → rp y j = rp a j := by
    intro y hy
    unfold rp ones
    congr 2
    exact Finset.filter_congr (fun l hl => by rw [hy l hl])
  have key : ∀ y, fib M j y = if rp y j = rp a j then 2 else 0 := by
    refine dist_induction a (univ.erase j) _ ?_ ?_
    · intro y hy
      rw [ite_eq_left_of_eq_true _ _ (eq_true (hrp_eq y hy))]
      have : y = a ∨ y = flp a j := by
        by_cases hj : y j = a j
        · left; ext l
          by_cases hl : l = j
          · rw [hl, hj]
          · exact hy l (Finset.mem_erase.mpr ⟨hl, Finset.mem_univ _⟩)
        · right; ext l
          by_cases hl : l = j
          · subst hl; rw [flp_self]; cases h1 : y l <;> cases h2 : a l <;> simp_all
          · rw [flp_of_ne hl]; exact hy l (Finset.mem_erase.mpr ⟨hl, Finset.mem_univ _⟩)
      rcases this with rfl | rfl
      · exact hfa
      · rw [hfib_flp, hfa]
    · intro y l hl _ ih
      have hlj : l ≠ j := Finset.ne_of_mem_erase hl
      have h2 := hnext y l hlj
      rw [ih, rp_flp_ne y hlj] at h2
      split_ifs at h2 ⊢ with h3 h4 h4 <;> simp_all
  have hsubset : cubeM k j (rp a j) ⊆ M := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := mem_cubeM.mp he
    have := key x
    rw [ite_eq_left_of_eq_true _ _ (eq_true hx)] at this
    unfold fib ind at this
    have h1 : x ∈ cov M := by by_contra h; simp only [h, ite_false] at this; split_ifs at this <;> omega
    have h2 : flp x j ∈ cov M := by
      by_contra h; simp only [h, ite_false] at this; split_ifs at this; omega
    exact hind x (flp x j) (hQH ⟨j, rfl⟩) ((mem_cov M).mp h1) ((mem_cov M).mp h2)
  refine (Finset.eq_of_subset_of_card_le hsubset ?_).symm
  have := cube_card hk j (rp a j)
  omega

include hsub hmatch hind in
/-- In the case of equality for `Qp k`, an antipodal edge of `M`, when `M` has no edge of `Q k`,
forces `M` to be an antipodal matching. -/
theorem eq_antiM_of_mem (hH : H = Qp k) (he : Even k) (heq : 4 * M.card = 2 ^ k)
    (hnodir : ∀ x i, s(x, flp x i) ∉ M) {a : Cube k} (ha : s(a, cmp a) ∈ M) :
    M = antiM k (wt a) := by
  classical
  subst hH
  have hQH : Q k ≤ Qp k := Q_le_Qp
  have hk : 2 ≤ k := by
    by_contra h
    have : k ≤ 1 := by omega
    have hM : 0 < M.card := Finset.card_pos.mpr ⟨_, ha⟩
    interval_cases k <;> omega
  -- `X` contains no edge of `Q k`
  have hindep : ∀ x i, x ∈ cov M → flp x i ∉ cov M := by
    intro x i hx hx'
    exact hnodir x i (hind x (flp x i) (hQH ⟨i, rfl⟩) ((mem_cov M).mp hx) ((mem_cov M).mp hx'))
  -- `X` is closed under changing two coordinates
  have hclosed : ∀ z l l', l ≠ l' → z ∈ cov M → flp (flp z l) l' ∈ cov M := by
    intro z l l' hll' hz
    have := sq_eq_two (Qp k) M hsub hmatch hind hQH heq hll' z
    unfold sq ind at this
    rw [ite_eq_left_of_eq_true _ _ (eq_true hz),
      ite_eq_right_of_eq_false _ _ (eq_false (hindep z l hz)),
      ite_eq_right_of_eq_false _ _ (eq_false (hindep z l' hz))] at this
    by_contra h
    rw [ite_eq_right_of_eq_false _ _ (eq_false h)] at this
    omega
  have hXa : a ∈ cov M := (mem_cov M).mpr ⟨_, ha, Sym2.mem_mk_left _ _⟩
  have key : ∀ y, (wt y = wt a → y ∈ cov M) ∧ (wt y ≠ wt a → ∀ l, flp y l ∈ cov M) := by
    refine dist_induction a univ _ ?_ ?_
    · intro y hy
      have hya : y = a := funext (fun l => hy l (Finset.mem_univ _))
      subst hya
      exact ⟨fun _ => hXa, fun h => absurd rfl h⟩
    · intro y l _ _ ih
      constructor
      · intro hw
        have := ih.2 (by rw [wt_flp, hw]; cases wt a <;> simp) l
        rwa [flp_flp] at this
      · intro hw l'
        have hz : flp y l ∈ cov M := ih.1 (by
          rw [wt_flp]; cases h1 : wt y <;> cases h2 : wt a <;> simp_all)
        by_cases hl : l' = l
        · rw [hl]; exact hz
        · have := hclosed (flp y l) l l' (Ne.symm hl) hz
          rwa [flp_flp] at this
  have hsubset : antiM k (wt a) ⊆ M := by
    intro e hem
    obtain ⟨x, hx, rfl⟩ := mem_antiM.mp hem
    have h1 := (key x).1 hx
    have h2 := (key (cmp x)).1 (by rw [wt_cmp he, hx])
    exact hind x (cmp x) ⟨(cmp_ne_self (by omega) x).symm, Or.inr rfl⟩
      ((mem_cov M).mp h1) ((mem_cov M).mp h2)
  refine (Finset.eq_of_subset_of_card_le hsubset ?_).symm
  have := antiM_card hk he (wt a)
  omega

end Square

/-- **Lemma 15 for the hypercube.** Let `k ≥ 2`. Every induced matching of `Q k` has at most
`2^k / 4` edges, with equality only for the `2k` matchings `M_(i,p)`. (Conversely these are
induced matchings of size `2^k / 4`: `cube_isList`, `cube_card`.) -/
theorem lemma15_cube (hk : 2 ≤ k) (M : Finset (Sym2 (Cube k)))
    (hsub : ∀ e ∈ M, e ∈ (Q k).edgeSet)
    (hmatch : ∀ e ∈ M, ∀ f ∈ M, ∀ x, x ∈ e → x ∈ f → e = f)
    (hind : ∀ u w, (Q k).Adj u w → (∃ e ∈ M, u ∈ e) → (∃ f ∈ M, w ∈ f) → s(u, w) ∈ M) :
    4 * M.card ≤ 2 ^ k ∧ (4 * M.card = 2 ^ k → ∃ i p, M = cubeM k i p) := by
  refine ⟨four_mul_card_le (Q k) M hsub hmatch hind le_rfl hk, fun heq => ?_⟩
  have hM : 0 < M.card := by
    have : 0 < 2 ^ k := by positivity
    omega
  obtain ⟨e, he⟩ := Finset.card_pos.mp hM
  obtain ⟨a, j, rfl⟩ := Q_edge.mp (hsub e he)
  exact ⟨j, rp a j, eq_cubeM_of_mem (Q k) M hsub hmatch hind le_rfl heq he⟩

/-- **Lemma 15 for the hypercube with the antipodal edges.** Let `k ≥ 2` be even. Every induced
matching of `Qp k` has at most `2^k / 4` edges, with equality only for its `2k + 2` matchings
`M_(i,p)` and the two antipodal matchings. (Conversely these are induced matchings of size
`2^k / 4`: `cubePlus_isList`, `cubePlus_card`.) -/
theorem lemma15_cubePlus (hk : 2 ≤ k) (he : Even k) (M : Finset (Sym2 (Cube k)))
    (hsub : ∀ e ∈ M, e ∈ (Qp k).edgeSet)
    (hmatch : ∀ e ∈ M, ∀ f ∈ M, ∀ x, x ∈ e → x ∈ f → e = f)
    (hind : ∀ u w, (Qp k).Adj u w → (∃ e ∈ M, u ∈ e) → (∃ f ∈ M, w ∈ f) → s(u, w) ∈ M) :
    4 * M.card ≤ 2 ^ k ∧
      (4 * M.card = 2 ^ k → (∃ i p, M = cubeM k i p) ∨ ∃ p, M = antiM k p) := by
  refine ⟨four_mul_card_le (Qp k) M hsub hmatch hind Q_le_Qp hk, fun heq => ?_⟩
  by_cases hdir : ∃ x i, s(x, flp x i) ∈ M
  · obtain ⟨a, j, ha⟩ := hdir
    exact Or.inl ⟨j, rp a j, eq_cubeM_of_mem (Qp k) M hsub hmatch hind Q_le_Qp heq ha⟩
  · push Not at hdir
    have hM : 0 < M.card := by
      have : 0 < 2 ^ k := by positivity
      omega
    obtain ⟨e, hem⟩ := Finset.card_pos.mp hM
    rcases Qp_edge.mp (hsub e hem) with ⟨x, i, rfl⟩ | ⟨a, -, rfl⟩
    · exact absurd hem (hdir x i)
    · exact Or.inr ⟨wt a, eq_antiM_of_mem (Qp k) M hsub hmatch hind rfl he heq hdir hem⟩

end InducedMatchingCovers

#print axioms InducedMatchingCovers.lemma15_cube
#print axioms InducedMatchingCovers.lemma15_cubePlus
