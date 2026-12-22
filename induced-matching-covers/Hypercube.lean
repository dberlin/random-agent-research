import Mathlib

/-!
# The hypercube examples (Section 7)

The hypercube `Q k` has the vertices `Cube k = Fin k → Bool`, two vertices being adjacent if they
differ in exactly one coordinate (`y = flp x i`). `Qp k` is `Q k` with the antipodal edges
`x (cmp x)` added (`cmp` complements every coordinate).

* `cubeM k i p` is the matching `M_(i,p)`: the edges in direction `i` whose endpoints have parity
  `p` on the coordinates other than `i` (`rp x i`); `antiM k p` is the antipodal matching
  `M_(k+1,p)`: the antipodal edges whose endpoints have weight parity `p` (`wt x`).
* `cube_isList`: the `2k` matchings `cubeM k i p` are induced matchings of `Q k` partitioning its
  edges; `cube_card`: each has `2^k / 4` edges (`k ≥ 2`); `cube_colorable`: `Q k` is bipartite.
* `cubePlus_isList`, `cubePlus_card`: for even `k ≥ 2`, the `2k + 2` matchings (`cubeM k i p` and
  `antiM k p`) are induced matchings of `Qp k` partitioning its edges, each of size `2^k / 4`.

The matchings are indexed by `Fin k × Bool`, respectively `Option (Fin k) × Bool` (`none` for
the antipodal direction). `IsInducedList G N` collects the properties used in the headline
theorems for a family `N` of sets of edges of a simple graph `G` indexed by a finite type.
-/

namespace InducedMatchingCovers

open Finset

set_option linter.unusedSectionVars false

/-- An induced matching partition of the edges of a simple graph `G`, indexed by any type. -/
structure IsInducedList {V ι : Type*} (G : SimpleGraph V) (N : ι → Finset (Sym2 V)) : Prop where
  /-- every class consists of edges of `G` -/
  sub : ∀ c, ∀ e ∈ N c, e ∈ G.edgeSet
  /-- two edges of one class sharing a vertex are equal -/
  matching : ∀ c, ∀ e ∈ N c, ∀ f ∈ N c, ∀ x, x ∈ e → x ∈ f → e = f
  /-- an edge of `G` joining two vertices covered by a class belongs to that class -/
  induced : ∀ c u w, G.Adj u w → (∃ e ∈ N c, u ∈ e) → (∃ f ∈ N c, w ∈ f) → s(u, w) ∈ N c
  /-- every edge lies in exactly one class -/
  part : ∀ e ∈ G.edgeSet, ∃! c, e ∈ N c

/-- Reindexing an induced matching partition along an equivalence. -/
lemma IsInducedList.comp {V ι κ : Type*} {G : SimpleGraph V} {N : ι → Finset (Sym2 V)}
    (h : IsInducedList G N) (σ : κ ≃ ι) : IsInducedList G (N ∘ σ) where
  sub c := h.sub (σ c)
  matching c := h.matching (σ c)
  induced c := h.induced (σ c)
  part e he := by
    obtain ⟨c, hc, hu⟩ := h.part e he
    refine ⟨σ.symm c, by simpa using hc, fun c' hc' => ?_⟩
    rw [← hu (σ c') hc', Equiv.symm_apply_apply]

variable {k : ℕ}

/-- Vertices of the hypercube. -/
abbrev Cube (k : ℕ) := Fin k → Bool

/-- Change coordinate `i`. -/
def flp (x : Cube k) (i : Fin k) : Cube k := Function.update x i (!x i)

/-- Complement every coordinate. -/
def cmp (x : Cube k) : Cube k := fun j => !x j

@[simp] lemma flp_self (x : Cube k) (i : Fin k) : flp x i i = !x i := by simp [flp]

@[simp] lemma flp_of_ne {x : Cube k} {i j : Fin k} (h : j ≠ i) : flp x i j = x j := by
  simp [flp, Function.update_of_ne h]

@[simp] lemma flp_flp (x : Cube k) (i : Fin k) : flp (flp x i) i = x := by
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

@[simp] lemma cmp_cmp (x : Cube k) : cmp (cmp x) = x := by ext j; simp [cmp]

lemma flp_ne_self (x : Cube k) (i : Fin k) : flp x i ≠ x := by
  intro h
  have := congrFun h i
  rw [flp_self] at this
  cases hx : x i <;> simp [hx] at this

lemma flp_index_inj {x : Cube k} {i j : Fin k} (h : flp x i = flp x j) : i = j := by
  by_contra hij
  have := congrFun h i
  rw [flp_self, flp_of_ne hij] at this
  cases hx : x i <;> simp [hx] at this

lemma eq_of_flp_flp {x : Cube k} {i j : Fin k} (h : flp (flp x i) j = x) : i = j := by
  by_contra hij
  have := congrFun h i
  rw [flp_of_ne hij, flp_self] at this
  cases hx : x i <;> simp [hx] at this

lemma exists_ne_of_two_le (hk : 2 ≤ k) (i : Fin k) : ∃ j : Fin k, j ≠ i := by
  by_cases h : i.val = 0
  · exact ⟨⟨1, by omega⟩, fun h' => by rw [Fin.ext_iff] at h'; simp at h'; omega⟩
  · exact ⟨⟨0, by omega⟩, fun h' => by rw [Fin.ext_iff] at h'; simp at h'; omega⟩

lemma cmp_ne_flp (hk : 2 ≤ k) (x : Cube k) (i : Fin k) : cmp x ≠ flp x i := by
  obtain ⟨j, hj⟩ := exists_ne_of_two_le hk i
  intro h
  have := congrFun h j
  rw [flp_of_ne hj] at this
  simp only [cmp] at this
  cases hx : x j <;> simp [hx] at this

lemma cmp_ne_self (hk : 1 ≤ k) (x : Cube k) : cmp x ≠ x := by
  intro h
  have := congrFun h ⟨0, by omega⟩
  simp only [cmp] at this
  cases hx : x ⟨0, by omega⟩ <;> simp [hx] at this

/-! ## Counting ones -/

/-- Number of coordinates in `S` at which `x` is `1`. -/
def ones (S : Finset (Fin k)) (x : Cube k) : ℕ := (S.filter (fun j => x j = true)).card

lemma ones_flp_of_notMem {S : Finset (Fin k)} {a : Fin k} (h : a ∉ S) (x : Cube k) :
    ones S (flp x a) = ones S x := by
  unfold ones
  congr 1
  refine Finset.filter_congr (fun j hj => ?_)
  rw [flp_of_ne (by rintro rfl; exact h hj)]

lemma ones_eq_erase (S : Finset (Fin k)) {a : Fin k} (h : a ∈ S) (x : Cube k) :
    ones S x = ones (S.erase a) x + (if x a = true then 1 else 0) := by
  unfold ones
  rw [Finset.filter_erase]
  by_cases hx : x a = true
  · have hm : a ∈ S.filter (fun j => x j = true) := Finset.mem_filter.mpr ⟨h, hx⟩
    rw [Finset.card_erase_of_mem hm]
    simp only [hx, ite_true]
    have := Finset.card_pos.mpr ⟨a, hm⟩
    omega
  · rw [Finset.erase_eq_of_notMem (s := S.filter (fun j => x j = true)) (a := a)
      (fun hm => hx (Finset.mem_filter.mp hm).2)]
    simp [hx]

lemma bodd_ones_flp_of_mem {S : Finset (Fin k)} {a : Fin k} (h : a ∈ S) (x : Cube k) :
    (ones S (flp x a)).bodd = !(ones S x).bodd := by
  rw [ones_eq_erase S h (flp x a), ones_eq_erase S h x,
    ones_flp_of_notMem (S := S.erase a) (by simp) x, flp_self]
  cases x a <;> simp

lemma ones_cmp_add (S : Finset (Fin k)) (x : Cube k) : ones S (cmp x) + ones S x = S.card := by
  unfold ones cmp
  have := Finset.card_filter_add_card_filter_not (s := S) (fun j => x j = true)
  rw [← this, add_comm]
  congr 2

lemma bodd_ones_cmp (S : Finset (Fin k)) (x : Cube k) :
    (ones S (cmp x)).bodd = xor S.card.bodd (ones S x).bodd := by
  rw [← ones_cmp_add S x, Nat.bodd_add]
  cases (ones S x).bodd <;> cases (ones S (cmp x)).bodd <;> rfl

/-- Parity of `x` on the coordinates other than `i`. -/
def rp (x : Cube k) (i : Fin k) : Bool := (ones (univ.erase i) x).bodd

/-- Parity of the weight of `x`. -/
def wt (x : Cube k) : Bool := (ones univ x).bodd

lemma rp_flp_self (x : Cube k) (i : Fin k) : rp (flp x i) i = rp x i := by
  unfold rp; rw [ones_flp_of_notMem (by simp)]

lemma rp_flp_ne (x : Cube k) {i j : Fin k} (h : j ≠ i) : rp (flp x j) i = !rp x i :=
  bodd_ones_flp_of_mem (by simp [h]) x

lemma wt_flp (x : Cube k) (j : Fin k) : wt (flp x j) = !wt x :=
  bodd_ones_flp_of_mem (Finset.mem_univ _) x

lemma bodd_pred_of_even {n : ℕ} (h : Even n) (h1 : 1 ≤ n) : (n - 1).bodd = true := by
  obtain ⟨m, hm⟩ := h
  have : n - 1 = 2 * (m - 1) + 1 := by omega
  rw [this]; simp [Nat.bodd_mul]

lemma bodd_of_even {n : ℕ} (h : Even n) : n.bodd = false := by
  obtain ⟨m, hm⟩ := h
  have : n = 2 * m := by omega
  rw [this]; simp [Nat.bodd_mul]

lemma rp_cmp (hk : Even k) (x : Cube k) (i : Fin k) : rp (cmp x) i = !rp x i := by
  unfold rp
  rw [bodd_ones_cmp, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin, bodd_pred_of_even hk (by have := i.isLt; omega)]
  cases (ones (univ.erase i) x).bodd <;> rfl

lemma wt_cmp (hk : Even k) (x : Cube k) : wt (cmp x) = wt x := by
  unfold wt
  rw [bodd_ones_cmp, Finset.card_univ, Fintype.card_fin, bodd_of_even hk]
  cases (ones univ x).bodd <;> rfl

/-! ## Halving -/

lemma card_halve {V : Type*} [DecidableEq V] (s : Finset V) (P : V → Prop) [DecidablePred P]
    (σ : V → V) (hσ : ∀ x ∈ s, σ x ∈ s) (hinv : ∀ x, σ (σ x) = x)
    (hP : ∀ x ∈ s, (P (σ x) ↔ ¬ P x)) :
    2 * (s.filter P).card = s.card := by
  have h1 : (s.filter P).card = (s.filter (fun x => ¬ P x)).card := by
    refine Finset.card_nbij' σ σ ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_filter] at hx ⊢
      exact ⟨hσ x hx.1, fun h => ((hP x hx.1).mp h) hx.2⟩
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_filter] at hx ⊢
      exact ⟨hσ x hx.1, by have := hP x hx.1; tauto⟩
    · intro x _; exact hinv x
    · intro x _; exact hinv x
  have h2 := Finset.card_filter_add_card_filter_not (s := s) P
  omega

lemma card_cube : (univ : Finset (Cube k)).card = 2 ^ k := by simp

lemma card_coord_false (i : Fin k) :
    2 * (univ.filter (fun x : Cube k => x i = false)).card = 2 ^ k := by
  rw [← card_cube]
  refine card_halve _ _ (fun x => flp x i) (fun _ _ => Finset.mem_univ _) (fun x => flp_flp x i)
    (fun x _ => ?_)
  rw [flp_self]; cases x i <;> simp

/-- `4 · #{x : x i = false, rp x i = p} = 2^k`. -/
lemma card_cubeM_base (hk : 2 ≤ k) (i : Fin k) (p : Bool) :
    4 * (univ.filter (fun x : Cube k => x i = false ∧ rp x i = p)).card = 2 ^ k := by
  obtain ⟨j, hj⟩ := exists_ne_of_two_le hk i
  rw [← card_coord_false i, ← Finset.filter_filter]
  have := card_halve (univ.filter (fun x : Cube k => x i = false)) (fun x => rp x i = p)
    (fun x => flp x j) (fun x hx => by
      rw [Finset.mem_filter] at hx ⊢; exact ⟨Finset.mem_univ _, by rw [flp_of_ne hj.symm]; exact hx.2⟩)
    (fun x => flp_flp x j) (fun x _ => by rw [rp_flp_ne x hj]; cases rp x i <;> cases p <;> simp)
  omega

lemma card_antiM_base (hk : 2 ≤ k) (i : Fin k) (p : Bool) :
    4 * (univ.filter (fun x : Cube k => x i = false ∧ wt x = p)).card = 2 ^ k := by
  obtain ⟨j, hj⟩ := exists_ne_of_two_le hk i
  rw [← card_coord_false i, ← Finset.filter_filter]
  have := card_halve (univ.filter (fun x : Cube k => x i = false)) (fun x => wt x = p)
    (fun x => flp x j) (fun x hx => by
      rw [Finset.mem_filter] at hx ⊢; exact ⟨Finset.mem_univ _, by rw [flp_of_ne hj.symm]; exact hx.2⟩)
    (fun x => flp_flp x j) (fun x _ => by rw [wt_flp]; cases wt x <;> cases p <;> simp)
  omega

/-! ## The graphs -/

/-- The hypercube. -/
def Q (k : ℕ) : SimpleGraph (Cube k) where
  Adj x y := ∃ i, y = flp x i
  symm := ⟨fun x y => by rintro ⟨i, rfl⟩; exact ⟨i, (flp_flp x i).symm⟩⟩
  loopless := ⟨fun x => by rintro ⟨i, h⟩; exact flp_ne_self x i h.symm⟩

instance (k : ℕ) : DecidableRel (Q k).Adj := fun x y =>
  inferInstanceAs (Decidable (∃ i, y = flp x i))

/-- The hypercube with the antipodal edges added. -/
def Qp (k : ℕ) : SimpleGraph (Cube k) where
  Adj x y := x ≠ y ∧ ((∃ i, y = flp x i) ∨ y = cmp x)
  symm := ⟨fun x y => by
    rintro ⟨hne, ⟨i, rfl⟩ | rfl⟩
    · exact ⟨hne.symm, Or.inl ⟨i, (flp_flp x i).symm⟩⟩
    · exact ⟨hne.symm, Or.inr (cmp_cmp x).symm⟩⟩
  loopless := ⟨fun x => by rintro ⟨h, -⟩; exact h rfl⟩

instance (k : ℕ) : DecidableRel (Qp k).Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ ((∃ i, y = flp x i) ∨ y = cmp x)))

lemma Q_le_Qp : Q k ≤ Qp k := by
  rintro x y ⟨i, rfl⟩
  exact ⟨(flp_ne_self x i).symm, Or.inl ⟨i, rfl⟩⟩

/-- The weight parity is a proper 2-colouring of `Q k`. -/
theorem cube_colorable : (Q k).Colorable 2 := by
  have C : (Q k).Coloring Bool := SimpleGraph.Coloring.mk (fun x => wt x) (by
    rintro x y ⟨i, rfl⟩
    rw [wt_flp]; cases wt x <;> simp)
  simpa using C.colorable

/-! ## The matchings -/

/-- `M_(i,p)`: edges in direction `i` whose endpoints have parity `p` on the other coordinates. -/
def cubeM (k : ℕ) (i : Fin k) (p : Bool) : Finset (Sym2 (Cube k)) :=
  (univ.filter (fun x : Cube k => x i = false ∧ rp x i = p)).image (fun x => s(x, flp x i))

/-- `M_(k+1,p)`: antipodal edges whose endpoints have weight parity `p`. -/
def antiM (k : ℕ) (p : Bool) : Finset (Sym2 (Cube k)) :=
  (univ.filter (fun x : Cube k => wt x = p)).image (fun x => s(x, cmp x))

lemma edge_mem_cubeM (x : Cube k) (i : Fin k) : s(x, flp x i) ∈ cubeM k i (rp x i) := by
  unfold cubeM
  rw [Finset.mem_image]
  by_cases hx : x i = false
  · exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, rfl⟩, rfl⟩
  · refine ⟨flp x i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, rp_flp_self x i⟩, ?_⟩
    · rw [flp_self]; simpa using hx
    · rw [flp_flp, Sym2.eq_swap]

lemma mem_cubeM {e : Sym2 (Cube k)} {i : Fin k} {p : Bool} :
    e ∈ cubeM k i p ↔ ∃ x, rp x i = p ∧ e = s(x, flp x i) := by
  constructor
  · intro h
    unfold cubeM at h
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
    exact ⟨x, (Finset.mem_filter.mp hx).2.2, rfl⟩
  · rintro ⟨x, rfl, rfl⟩
    exact edge_mem_cubeM x i

lemma mem_antiM {e : Sym2 (Cube k)} {p : Bool} :
    e ∈ antiM k p ↔ ∃ x, wt x = p ∧ e = s(x, cmp x) := by
  unfold antiM
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
    exact ⟨x, (Finset.mem_filter.mp hx).2, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩

lemma flp_edge_eq {u z : Cube k} {i : Fin k} (h : u ∈ s(z, flp z i)) :
    s(z, flp z i) = s(u, flp u i) := by
  rcases Sym2.mem_iff.mp h with rfl | rfl
  · rfl
  · rw [flp_flp, Sym2.eq_swap]

lemma cmp_edge_eq {u z : Cube k} (h : u ∈ s(z, cmp z)) : s(z, cmp z) = s(u, cmp u) := by
  rcases Sym2.mem_iff.mp h with rfl | rfl
  · rfl
  · rw [cmp_cmp, Sym2.eq_swap]

lemma covered_cubeM {u : Cube k} {i : Fin k} {p : Bool} :
    (∃ e ∈ cubeM k i p, u ∈ e) ↔ rp u i = p := by
  constructor
  · rintro ⟨e, he, hu⟩
    obtain ⟨x, rfl, rfl⟩ := mem_cubeM.mp he
    rcases Sym2.mem_iff.mp hu with rfl | rfl
    · rfl
    · exact rp_flp_self x i
  · rintro rfl
    exact ⟨_, edge_mem_cubeM u i, Sym2.mem_mk_left _ _⟩

lemma covered_antiM (hk : Even k) {u : Cube k} {p : Bool} :
    (∃ e ∈ antiM k p, u ∈ e) ↔ wt u = p := by
  constructor
  · rintro ⟨e, he, hu⟩
    obtain ⟨x, rfl, rfl⟩ := mem_antiM.mp he
    rcases Sym2.mem_iff.mp hu with rfl | rfl
    · rfl
    · exact wt_cmp hk x
  · rintro rfl
    exact ⟨_, mem_antiM.mpr ⟨u, rfl, rfl⟩, Sym2.mem_mk_left _ _⟩

lemma cubeM_matching (i : Fin k) (p : Bool) :
    ∀ e ∈ cubeM k i p, ∀ f ∈ cubeM k i p, ∀ x, x ∈ e → x ∈ f → e = f := by
  intro e he f hf x hxe hxf
  obtain ⟨z, -, rfl⟩ := mem_cubeM.mp he
  obtain ⟨z', -, rfl⟩ := mem_cubeM.mp hf
  rw [flp_edge_eq hxe, flp_edge_eq hxf]

lemma antiM_matching (p : Bool) :
    ∀ e ∈ antiM k p, ∀ f ∈ antiM k p, ∀ x, x ∈ e → x ∈ f → e = f := by
  intro e he f hf x hxe hxf
  obtain ⟨z, -, rfl⟩ := mem_antiM.mp he
  obtain ⟨z', -, rfl⟩ := mem_antiM.mp hf
  rw [cmp_edge_eq hxe, cmp_edge_eq hxf]

lemma Q_edge {e : Sym2 (Cube k)} : e ∈ (Q k).edgeSet ↔ ∃ x i, e = s(x, flp x i) := by
  induction e using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.mem_edgeSet]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨a, i, rfl⟩
    · rintro ⟨x, i, h⟩
      rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨i, rfl⟩
      · exact ⟨i, (flp_flp _ i).symm⟩

lemma Qp_edge {e : Sym2 (Cube k)} : e ∈ (Qp k).edgeSet ↔
    (∃ x i, e = s(x, flp x i)) ∨ (∃ x, x ≠ cmp x ∧ e = s(x, cmp x)) := by
  induction e using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.mem_edgeSet]
    constructor
    · rintro ⟨hne, ⟨i, rfl⟩ | rfl⟩
      · exact Or.inl ⟨a, i, rfl⟩
      · exact Or.inr ⟨a, hne, rfl⟩
    · rintro (⟨x, i, h⟩ | ⟨x, hx, h⟩)
      · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨(flp_ne_self _ i).symm, Or.inl ⟨i, rfl⟩⟩
        · exact ⟨flp_ne_self _ i, Or.inl ⟨i, (flp_flp _ i).symm⟩⟩
      · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hx, Or.inr rfl⟩
        · exact ⟨fun h' => hx h'.symm, Or.inr (cmp_cmp _).symm⟩

/-- The direction and parity of an edge are determined by the edge. -/
lemma flp_edge_inj {a z : Cube k} {i j : Fin k} (h : s(a, flp a i) = s(z, flp z j)) :
    i = j ∧ rp z j = rp a i := by
  rcases Sym2.eq_iff.mp h with ⟨rfl, h2⟩ | ⟨h1, rfl⟩
  · exact ⟨flp_index_inj h2, by rw [flp_index_inj h2]⟩
  · have hij : i = j := eq_of_flp_flp (x := a) (by rw [← h1])
    subst hij
    exact ⟨rfl, rp_flp_self a i⟩

lemma flp_edge_ne_cmp_edge (hk : 2 ≤ k) {a z : Cube k} {i : Fin k} :
    s(a, flp a i) ≠ s(z, cmp z) := by
  intro h
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact cmp_ne_flp hk a i (by rw [h2, h1])
  · apply cmp_ne_flp hk a i
    rw [h2, h1, cmp_cmp]

/-- **The hypercube example.** The `2k` matchings `M_(i,p)` are induced matchings of `Q k`
partitioning its edges. -/
theorem cube_isList : IsInducedList (Q k) (fun c : Fin k × Bool => cubeM k c.1 c.2) where
  sub c e he := by
    obtain ⟨x, -, rfl⟩ := mem_cubeM.mp he
    exact Q_edge.mpr ⟨x, c.1, rfl⟩
  matching c := cubeM_matching c.1 c.2
  induced c u w hadj hu hw := by
    obtain ⟨j, rfl⟩ := hadj
    rw [covered_cubeM] at hu hw
    by_cases hj : j = c.1
    · subst hj; rw [← hu]; exact edge_mem_cubeM u _
    · rw [rp_flp_ne u hj, hu] at hw
      cases c.2 <;> simp at hw
  part e he := by
    obtain ⟨a, i, rfl⟩ := Q_edge.mp he
    refine ⟨(i, rp a i), edge_mem_cubeM a i, fun c hc => ?_⟩
    obtain ⟨z, hz, hze⟩ := mem_cubeM.mp hc
    obtain ⟨h1, h2⟩ := flp_edge_inj hze
    exact Prod.ext h1.symm (hz.symm.trans h2)

/-- Each `M_(i,p)` has `2^k / 4` edges. -/
theorem cube_card (hk : 2 ≤ k) (i : Fin k) (p : Bool) : 4 * (cubeM k i p).card = 2 ^ k := by
  unfold cubeM
  rw [Finset.card_image_of_injOn, card_cubeM_base hk i p]
  intro x hx y hy hxy
  rw [Finset.mem_coe, Finset.mem_filter] at hx hy
  rcases Sym2.eq_iff.mp hxy with ⟨h, -⟩ | ⟨h, -⟩
  · exact h
  · have := congrFun h i
    rw [flp_self, hx.2.1, hy.2.1] at this
    simp at this

/-- **The antipodal example.** For even `k ≥ 2`, the `2k + 2` matchings `M_(i,p)` and the
antipodal matchings are induced matchings of `Qp k` partitioning its edges. -/
theorem cubePlus_isList (hk : 2 ≤ k) (he : Even k) :
    IsInducedList (Qp k) (fun c : Option (Fin k) × Bool =>
      match c.1 with
      | none => antiM k c.2
      | some i => cubeM k i c.2) where
  sub c e hce := by
    rcases c with ⟨_ | i, p⟩
    · obtain ⟨x, -, rfl⟩ := mem_antiM.mp hce
      exact Qp_edge.mpr (Or.inr ⟨x, (cmp_ne_self (by omega) x).symm, rfl⟩)
    · obtain ⟨x, -, rfl⟩ := mem_cubeM.mp hce
      exact Qp_edge.mpr (Or.inl ⟨x, i, rfl⟩)
  matching c := by
    rcases c with ⟨_ | i, p⟩
    · exact antiM_matching p
    · exact cubeM_matching i p
  induced c u w hadj hu hw := by
    rcases c with ⟨_ | i, p⟩
    · simp only at hu hw ⊢
      rw [covered_antiM he] at hu hw
      obtain ⟨-, ⟨j, rfl⟩ | rfl⟩ := hadj
      · rw [wt_flp, hu] at hw; cases p <;> simp at hw
      · exact mem_antiM.mpr ⟨u, hu, rfl⟩
    · simp only at hu hw ⊢
      rw [covered_cubeM] at hu hw
      obtain ⟨-, ⟨j, rfl⟩ | rfl⟩ := hadj
      · by_cases hj : j = i
        · subst hj; rw [← hu]; exact edge_mem_cubeM u _
        · rw [rp_flp_ne u hj, hu] at hw
          cases p <;> simp at hw
      · rw [rp_cmp he, hu] at hw; cases p <;> simp at hw
  part e hce := by
    rcases Qp_edge.mp hce with ⟨a, i, rfl⟩ | ⟨a, -, rfl⟩
    · refine ⟨(some i, rp a i), edge_mem_cubeM a i, fun c hc => ?_⟩
      rcases c with ⟨_ | j, q⟩
      · obtain ⟨z, -, hz⟩ := mem_antiM.mp hc
        exact absurd hz (flp_edge_ne_cmp_edge hk)
      · obtain ⟨z, hz, hze⟩ := mem_cubeM.mp hc
        obtain ⟨h1, h2⟩ := flp_edge_inj hze
        subst h1
        simp only at hz
        rw [← hz, h2]
    · refine ⟨(none, wt a), mem_antiM.mpr ⟨a, rfl, rfl⟩, fun c hc => ?_⟩
      rcases c with ⟨_ | j, q⟩
      · obtain ⟨z, hz, hze⟩ := mem_antiM.mp hc
        simp only at hz
        rcases Sym2.eq_iff.mp hze with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · rw [hz]
        · rw [← hz, wt_cmp he]
      · obtain ⟨z, -, hz⟩ := mem_cubeM.mp hc
        exact absurd hz.symm (flp_edge_ne_cmp_edge hk)

/-- Each antipodal matching has `2^k / 4` edges (`k` even, `k ≥ 2`). -/
theorem antiM_card (hk : 2 ≤ k) (he : Even k) (p : Bool) : 4 * (antiM k p).card = 2 ^ k := by
  set i0 : Fin k := ⟨0, by omega⟩
  have himg : antiM k p =
      (univ.filter (fun x : Cube k => x i0 = false ∧ wt x = p)).image (fun x => s(x, cmp x)) := by
    ext e
    rw [mem_antiM, Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases h0 : x i0 = false
      · exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, hx⟩, rfl⟩
      · refine ⟨cmp x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, by rw [wt_cmp he, hx]⟩, ?_⟩
        · simp only [cmp]; simpa using h0
        · rw [cmp_cmp, Sym2.eq_swap]
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, (Finset.mem_filter.mp hx).2.2, rfl⟩
  rw [himg, Finset.card_image_of_injOn, card_antiM_base hk i0 p]
  intro x hx y hy hxy
  rw [Finset.mem_coe, Finset.mem_filter] at hx hy
  rcases Sym2.eq_iff.mp hxy with ⟨h, -⟩ | ⟨h, -⟩
  · exact h
  · have := congrFun h i0
    simp only [cmp] at this
    rw [hx.2.1, hy.2.1] at this
    simp at this

/-- Each of the `2k + 2` matchings of `Qp k` has `2^k / 4` edges. -/
theorem cubePlus_card (hk : 2 ≤ k) (he : Even k) (c : Option (Fin k) × Bool) :
    4 * (match c.1 with
      | none => antiM k c.2
      | some i => cubeM k i c.2).card = 2 ^ k := by
  rcases c with ⟨_ | i, p⟩
  · exact antiM_card hk he p
  · exact cube_card hk i p

end InducedMatchingCovers
