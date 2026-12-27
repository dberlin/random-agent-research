module

public import Mathlib
public import PfDefs
public import PfRim
public import PfStrips
public import Concentration
public import PfCountStmt

@[expose] public section

/-!
# Matching tests and counting (subsection "Matching tests and counting" of the paper)

We prove the three counting bounds stated in `PfCountStmt.lean`:

* `mixedBound_holds : MixedBound` (a sparse and a dense shifted graph),
* `sparseBound_holds : SparseBound` (two sparse shifted graphs),
* `denseBound_holds : DenseBound` (two dense shifted graphs).

The proof follows the paper.

1. *Matchings.*  A greedy lemma (`greedy`): if every vertex `v` of a set `Hi` may be matched to
   the elements of `Lo` below a threshold `p v`, and for each `v` the number of elements of `Hi`
   at or above `v` is at most the number of admissible partners, then `Hi` can be matched
   injectively into `Lo`.  Together with cliques this gives the *sparse test*
   (`sparse_side`) and the *dense test* (`dense_side`, `dense_del`) of the paper; the tests are
   stable under deleting whole rim pairs, so they imply `Admissible`.
2. *Counting.*  The tests are implied by the concentration of finitely many counts
   (`Concentration.lean`); the failure probabilities are summed over all tests (union bound,
   no independence needed) and are below `1/4`.  Then `card_le_of_admissible` (Lemma `le:rim`)
   bounds the cut rank from below.

In the both-dense case we use the same paired-rim lemma (`card_le_of_admissible`) with a center
block `[0, c_d)`, `c_d = 2 ⌊n/7⌋`, containing every tested prefix, instead of the paper's shift
supported on the tail; a uniformly random subset `T ⊆ [m]` gives the index
`(T ∩ C, T ∩ D)`, and both `T` and its partner `(C \ T) ∪ σ(T ∩ D)` are uniform subsets of `[m]`.

Constants: `K₀ = 10^9`, `n₀ = 10^13` as in the paper.  Vertices are `Fin n` (0-indexed).
-/

namespace DetOrbit

open Finset

/-! ### Matchings -/

section Match

variable {n : ℕ}

/-- Symmetric adjacency in a graph `G` of edges `(x, y)`, `x < y`. -/
def Adj (G : Finset (Edge n)) (x y : Fin n) : Prop :=
  (∃ h : x < y, (⟨(x, y), h⟩ : Edge n) ∈ G) ∨ (∃ h : y < x, (⟨(y, x), h⟩ : Edge n) ∈ G)

lemma Adj.symm {G : Finset (Edge n)} {x y : Fin n} (h : Adj G x y) : Adj G y x := Or.symm h

lemma adj_of_lt {G : Finset (Edge n)} {x y : Fin n} (h : x < y) (he : (⟨(x, y), h⟩ : Edge n) ∈ G) :
    Adj G x y := Or.inl ⟨h, he⟩

lemma hasPM_empty (G : Finset (Edge n)) : HasPM G ∅ :=
  ⟨∅, mem_pms.mpr ⟨by simp, by simp, by simp⟩, by simp⟩

/-- Adding an edge `ab` of `G` to a matching. -/
lemma hasPM_insert {G : Finset (Edge n)} {S : Finset (Fin n)} {a b : Fin n} (h : HasPM G S)
    (ha : a ∉ S) (hb : b ∉ S) (hab : a ≠ b) (hadj : Adj G a b) :
    HasPM G (insert a (insert b S)) := by
  obtain ⟨M, hM, hG⟩ := h
  have hM' := mem_pms.mp hM
  have hd : Disjoint ({a, b} : Finset (Fin n)) S := by
    rw [Finset.disjoint_left]
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl <;> assumption
  have hU := (isPM_sp hab).union hM' hd
  have heq : ({a, b} : Finset (Fin n)) ∪ S = insert a (insert b S) := by
    ext v; simp
  rw [heq] at hU
  refine ⟨{sp a b} ∪ M, mem_pms.mpr hU, fun e he => ?_⟩
  rcases mem_union.mp he with he | he
  · rw [mem_singleton] at he
    subst he
    rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have e : sp a b = (a, b) := by simp [sp, h1]
      rw [e]; exact ⟨h1, h2⟩
    · have e : sp a b = (b, a) := by simp [sp, not_lt.mpr h1.le]
      rw [e]; exact ⟨h1, h2⟩
  · exact hG e he

/-- An even clique has a perfect matching. -/
lemma hasPM_clique (G : Finset (Edge n)) :
    ∀ (k : ℕ) (S : Finset (Fin n)), S.card = 2 * k →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → Adj G x y) → HasPM G S := by
  intro k
  induction k with
  | zero =>
    intro S hS _
    rw [card_eq_zero.mp (show S.card = 0 by omega)]
    exact hasPM_empty G
  | succ k ih =>
    intro S hS hcl
    have hne : S.Nonempty := card_pos.mp (by omega)
    obtain ⟨a, ha⟩ := hne
    have h1 : (S.erase a).card = 2 * k + 1 := by rw [card_erase_of_mem ha]; omega
    obtain ⟨b, hb⟩ := card_pos.mp (show 0 < (S.erase a).card by omega)
    have h2 : ((S.erase a).erase b).card = 2 * k := by rw [card_erase_of_mem hb]; omega
    have hba : b ≠ a := (mem_erase.mp hb).1
    have hbS : b ∈ S := (mem_erase.mp hb).2
    have hS' : S = insert a (insert b ((S.erase a).erase b)) := by
      rw [insert_erase hb, insert_erase ha]
    rw [hS']
    refine hasPM_insert (ih _ h2 fun x hx y hy hxy => hcl x ?_ y ?_ hxy) ?_ ?_ hba.symm
      (hcl a ha b hbS hba.symm)
    · exact (mem_erase.mp (mem_erase.mp hx).2).2
    · exact (mem_erase.mp (mem_erase.mp hy).2).2
    · intro h; exact (mem_erase.mp (mem_erase.mp h).2).1 rfl
    · intro h; exact (mem_erase.mp h).1 rfl

lemma hasPM_clique' (G : Finset (Edge n)) (S : Finset (Fin n)) (hS : Even S.card)
    (hcl : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Adj G x y) : HasPM G S := by
  obtain ⟨k, hk⟩ := hS
  exact hasPM_clique G k S (by omega) hcl

/-- A matching of `Hi` into the complement (given by an injective partner map `f`) together
with a perfect matching of a disjoint rest `R` is a perfect matching of the union. -/
lemma hasPM_of_injOn (G : Finset (Edge n)) (f : Fin n → Fin n) (R : Finset (Fin n))
    (hR : HasPM G R) : ∀ Hi : Finset (Fin n), Set.InjOn f Hi → (∀ v ∈ Hi, f v ∉ Hi) →
      (∀ v ∈ Hi, Adj G v (f v)) → Disjoint R (Hi ∪ Hi.image f) →
      HasPM G (Hi ∪ Hi.image f ∪ R) := by
  intro Hi
  induction Hi using Finset.induction_on with
  | empty => intro _ _ _ _; simpa using hR
  | insert a H haH ih =>
    intro hinj hout hadj hdis
    have hinj' : Set.InjOn f H := hinj.mono (by simp)
    have hout' : ∀ v ∈ H, f v ∉ H := fun v hv h =>
      hout v (mem_insert_of_mem hv) (mem_insert_of_mem h)
    have hdis' : Disjoint R (H ∪ H.image f) := by
      refine Finset.disjoint_of_subset_right ?_ hdis
      intro x hx
      simp only [mem_union, mem_image, mem_insert] at hx ⊢
      rcases hx with hx | ⟨v, hv, rfl⟩
      · exact Or.inl (Or.inr hx)
      · exact Or.inr ⟨v, Or.inr hv, rfl⟩
    have hrec := ih hinj' hout' (fun v hv => hadj v (mem_insert_of_mem hv)) hdis'
    have heq : insert a H ∪ (insert a H).image f ∪ R = insert a (insert (f a) (H ∪ H.image f ∪ R)) := by
      ext x; simp only [mem_union, mem_insert, image_insert]; tauto
    rw [heq]
    have hfa : f a ∉ insert a H := hout a (mem_insert_self _ _)
    refine hasPM_insert hrec ?_ ?_ ?_ (hadj a (mem_insert_self _ _))
    · simp only [mem_union, mem_image, not_or, not_exists, not_and]
      refine ⟨⟨haH, fun v hv hfv => ?_⟩, fun h => ?_⟩
      · exact hout v (mem_insert_of_mem hv) (hfv ▸ mem_insert_self _ _)
      · exact Finset.disjoint_left.mp hdis h (by simp)
    · simp only [mem_union, mem_image, not_or, not_exists, not_and]
      refine ⟨⟨fun h => hfa (mem_insert_of_mem h), fun v hv hfv => ?_⟩, fun h => ?_⟩
      · have := hinj (by simp [hv]) (by simp) hfv
        exact haH (this ▸ hv)
      · exact Finset.disjoint_left.mp hdis h (by simp)
    · intro h; exact hfa (h ▸ mem_insert_self _ _)

/-- **Greedy matching.**  If for every `v ∈ Hi` the number of elements of `Hi` at or above `v`
is at most the number of elements `x ∈ Lo` with `x < p v`, then there is an injective map
`f : Hi → Lo` with `f v < p v`. -/
lemma greedy (p : Fin n → ℕ) : ∀ (k : ℕ) (Hi Lo : Finset (Fin n)), Hi.card = k →
    (∀ v ∈ Hi, (Hi.filter fun u => v ≤ u).card ≤ (Lo.filter fun x => x.val < p v).card) →
    ∃ f : Fin n → Fin n, (∀ v ∈ Hi, f v ∈ Lo ∧ (f v).val < p v) ∧ Set.InjOn f Hi := by
  intro k
  induction k with
  | zero =>
    intro Hi Lo hk _
    rw [card_eq_zero.mp hk]
    exact ⟨id, by simp, by simp⟩
  | succ k ih =>
    intro Hi Lo hk hcnt
    have hne : Hi.Nonempty := card_pos.mp (by omega)
    set v₁ := Hi.max' hne with hv₁
    have hv₁m : v₁ ∈ Hi := max'_mem _ _
    have hle : ∀ v ∈ Hi, v ≤ v₁ := fun v hv => le_max' _ _ hv
    -- the admissible partners of any `v ∈ Hi` are nonempty
    have hpos : ∀ v ∈ Hi, (Lo.filter fun x => x.val < p v).Nonempty := by
      intro v hv
      refine card_pos.mp (lt_of_lt_of_le ?_ (hcnt v hv))
      exact card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, le_rfl⟩⟩
    have hLo : Lo.Nonempty := by
      obtain ⟨x, hx⟩ := hpos v₁ hv₁m
      exact ⟨x, (mem_filter.mp hx).1⟩
    set ℓ := Lo.min' hLo with hℓ
    have hℓm : ℓ ∈ Lo := min'_mem _ _
    have hℓp : ∀ v ∈ Hi, ℓ.val < p v := by
      intro v hv
      obtain ⟨x, hx⟩ := hpos v hv
      rw [mem_filter] at hx
      exact lt_of_le_of_lt (Fin.le_def.mp (min'_le _ _ hx.1)) hx.2
    obtain ⟨f, hf, hinj⟩ := ih (Hi.erase v₁) (Lo.erase ℓ) (by rw [card_erase_of_mem hv₁m]; omega)
      (by
        intro v hv
        have hvH := (mem_erase.mp hv).2
        rw [filter_erase, filter_erase, card_erase_of_mem (mem_filter.mpr ⟨hv₁m, hle v hvH⟩),
          card_erase_of_mem (mem_filter.mpr ⟨hℓm, hℓp v hvH⟩)]
        exact Nat.sub_le_sub_right (hcnt v hvH) 1)
    refine ⟨Function.update f v₁ ℓ, fun v hv => ?_, fun x hx y hy hxy => ?_⟩
    · by_cases hv' : v = v₁
      · subst hv'; simp only [Function.update_self]; exact ⟨hℓm, hℓp _ hv⟩
      · rw [Function.update_of_ne hv']
        have := hf v (mem_erase.mpr ⟨hv', hv⟩)
        exact ⟨(mem_erase.mp this.1).2, this.2⟩
    · have hx' : x ∈ Hi := hx
      have hy' : y ∈ Hi := hy
      by_cases hxv : x = v₁ <;> by_cases hyv : y = v₁
      · rw [hxv, hyv]
      · rw [hxv, Function.update_self, Function.update_of_ne hyv] at hxy
        exact absurd hxy.symm (mem_erase.mp (hf y (mem_erase.mpr ⟨hyv, hy'⟩)).1).1
      · rw [hyv, Function.update_self, Function.update_of_ne hxv] at hxy
        exact absurd hxy (mem_erase.mp (hf x (mem_erase.mpr ⟨hxv, hx'⟩)).1).1
      · rw [Function.update_of_ne hxv, Function.update_of_ne hyv] at hxy
        exact hinj (mem_erase.mpr ⟨hxv, hx'⟩) (mem_erase.mpr ⟨hyv, hy'⟩) hxy

end Match

/-! ### Intervals of vertices -/

section Ivl

variable {n : ℕ}

/-- The vertices `v` with `lo ≤ v < hi`. -/
def ivl (n lo hi : ℕ) : Finset (Fin n) := univ.filter fun v => lo ≤ v.val ∧ v.val < hi

lemma mem_ivl {lo hi : ℕ} {v : Fin n} : v ∈ ivl n lo hi ↔ lo ≤ v.val ∧ v.val < hi := by
  simp [ivl]

lemma card_ivl {lo hi : ℕ} (h : hi ≤ n) : (ivl n lo hi).card = hi - lo := by
  rw [← Nat.card_Ico lo hi]
  refine card_bij (fun v _ => v.val) ?_ ?_ ?_
  · intro v hv; rw [mem_ivl] at hv; rw [mem_Ico]; exact hv
  · intro a _ b _ hab; exact Fin.ext hab
  · intro k hk
    rw [mem_Ico] at hk
    exact ⟨⟨k, by omega⟩, mem_ivl.mpr hk, rfl⟩

lemma ctr_eq_ivl (k : ℕ) : ctr n k = ivl n 0 k := by
  ext v; simp [ctr, ivl]

lemma rim_eq_ivl (c r : ℕ) : rim n c r = ivl n c (c + r) := by
  ext v; simp [rim, ivl]

lemma card_ctr' {k : ℕ} (h : k ≤ n) : (ctr n k).card = k := by
  rw [ctr_eq_ivl, card_ivl h]; omega

lemma card_rim' {c r : ℕ} (h : c + r ≤ n) : (rim n c r).card = r := by
  rw [rim_eq_ivl, card_ivl h]; omega

end Ivl

/-! ### The sparse and the dense test imply matchings -/

section Tests

variable {n : ℕ}

/-- **Sparse test ⇒ matchings.**  Centers `A ⊆ [0, c)` and rim vertices `S ⊆ [c, …)` with
`|A| = |S|`; the center `c - t` is adjacent to the rim vertices below `c + q t`, the centers
form a clique, and the first `q t` rim positions contain at least as many elements of `S` as
the last `t` centers contain elements of `A`.  Then `A ∪ (S \ P)` has a perfect matching for
every `P ⊆ S` of even size (deleting rim pairs frees an even number of centers, which are
paired in the center clique). -/
lemma sparse_side (G : Finset (Edge n)) (c : ℕ) (q : ℕ → ℕ) {A S : Finset (Fin n)}
    (hA : ∀ v ∈ A, v.val < c) (hS : ∀ v ∈ S, c ≤ v.val) (hcard : A.card = S.card)
    (htest : ∀ t ∈ Icc 1 c, (A ∩ ivl n (c - t) c).card ≤ (S ∩ ivl n c (c + q t)).card)
    (hadj : ∀ v x : Fin n, v.val < c → c ≤ x.val → x.val < c + q (c - v.val) → Adj G v x)
    (hcl : ∀ x y : Fin n, x.val < c → y.val < c → x ≠ y → Adj G x y)
    {P : Finset (Fin n)} (hP : P ⊆ S) (hPe : Even P.card) : HasPM G (A ∪ (S \ P)) := by
  classical
  obtain ⟨f, hf, hinj⟩ := greedy (fun v => c + q (c - v.val)) A.card A S rfl (by
    intro v hv
    have hvc := hA v hv
    have ht : c - v.val ∈ Icc 1 c := mem_Icc.mpr ⟨by omega, by omega⟩
    refine le_trans (card_le_card ?_) (le_trans (htest _ ht) (card_le_card ?_))
    · intro u hu
      rw [mem_filter] at hu
      refine mem_inter.mpr ⟨hu.1, mem_ivl.mpr ⟨?_, hA u hu.1⟩⟩
      have := Fin.le_def.mp hu.2; omega
    · intro u hu
      rw [mem_inter, mem_ivl] at hu
      exact mem_filter.mpr ⟨hu.1, hu.2.2⟩)
  have hfS : ∀ v ∈ A, f v ∈ S := fun v hv => (hf v hv).1
  have himg : A.image f = S := by
    refine eq_of_subset_of_card_le (fun y hy => ?_) ?_
    · obtain ⟨v, hv, rfl⟩ := mem_image.mp hy; exact hfS v hv
    · rw [card_image_of_injOn hinj, hcard]
  set A1 := A.filter fun v => f v ∉ P with hA1
  set R := A.filter fun v => f v ∈ P with hR
  have himg1 : A1.image f = S \ P := by
    ext y
    simp only [mem_image, mem_sdiff, hA1, mem_filter]
    constructor
    · rintro ⟨v, ⟨hv, hvP⟩, rfl⟩; exact ⟨hfS v hv, hvP⟩
    · rintro ⟨hy, hyP⟩
      rw [← himg] at hy
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
      exact ⟨v, ⟨hv, hyP⟩, rfl⟩
  have hRimg : R.image f = P := by
    ext y
    simp only [mem_image, hR, mem_filter]
    constructor
    · rintro ⟨v, ⟨_, hvP⟩, rfl⟩; exact hvP
    · intro hy
      have hy' := hP hy
      rw [← himg] at hy'
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hy'
      exact ⟨v, ⟨hv, hy⟩, rfl⟩
  have hRcard : R.card = P.card := by
    rw [← hRimg, card_image_of_injOn (hinj.mono (filter_subset _ _))]
  have hRpm : HasPM G R := hasPM_clique' G R (hRcard ▸ hPe) fun x hx y hy hxy =>
    hcl x y (hA x (mem_filter.mp hx).1) (hA y (mem_filter.mp hy).1) hxy
  have hmain := hasPM_of_injOn G f R hRpm A1 (hinj.mono (filter_subset _ _))
    (fun v hv h => by
      have h1 := hA _ (mem_filter.mp h).1
      have h2 := hS _ (hfS v (mem_filter.mp hv).1)
      omega)
    (fun v hv => by
      have hvA := (mem_filter.mp hv).1
      exact hadj v (f v) (hA v hvA) (hS _ (hfS v hvA)) (hf v hvA).2)
    (by
      rw [Finset.disjoint_left]
      intro x hx hx'
      rcases mem_union.mp hx' with h | h
      · exact (mem_filter.mp h).2 (mem_filter.mp hx).2
      · rw [himg1] at h
        have h1 := hA x (mem_filter.mp hx).1
        have h2 := hS x (mem_sdiff.mp h).1
        omega)
  rw [himg1] at hmain
  convert hmain using 1
  ext x
  simp only [mem_union, mem_sdiff, hA1, hR, mem_filter]
  tauto

/-- **Dense test ⇒ matching.**  `U ⊆ [0, m)` of even size; the vertices below `L` form a
clique; a vertex `v ≥ L` is adjacent to all vertices below `p (m - v)` (with `p t ≤ L`); and
for `1 ≤ t ≤ m - L` the prefix `[0, p t)` contains at least as many elements of `U` as the last
`t` positions of `[0, m)`.  Then `U` has a perfect matching. -/
lemma dense_side (G : Finset (Edge n)) (L m : ℕ) (p : ℕ → ℕ) {U : Finset (Fin n)}
    (hU : ∀ v ∈ U, v.val < m) (heven : Even U.card)
    (htest : ∀ t ∈ Icc 1 (m - L), (U ∩ ivl n (m - t) m).card ≤ (U ∩ ctr n (p t)).card)
    (hpL : ∀ t ∈ Icc 1 (m - L), p t ≤ L)
    (hcl : ∀ x y : Fin n, x.val < L → y.val < L → x ≠ y → Adj G x y)
    (hadj : ∀ v x : Fin n, L ≤ v.val → v.val < m → x.val < p (m - v.val) → Adj G v x) :
    HasPM G U := by
  classical
  set Hi := U.filter fun v => L ≤ v.val with hHi
  set Lo := U.filter fun v => ¬ L ≤ v.val with hLo
  obtain ⟨f, hf, hinj⟩ := greedy (fun v => p (m - v.val)) Hi.card Hi Lo rfl (by
    intro v hv
    have hv' := mem_filter.mp hv
    have hvm := hU v hv'.1
    have ht : m - v.val ∈ Icc 1 (m - L) := mem_Icc.mpr ⟨by omega, by omega⟩
    refine le_trans (card_le_card ?_) (le_trans (htest _ ht) (card_le_card ?_))
    · intro u hu
      rw [mem_filter] at hu
      have hu1 := mem_filter.mp hu.1
      refine mem_inter.mpr ⟨hu1.1, mem_ivl.mpr ⟨?_, hU u hu1.1⟩⟩
      have := Fin.le_def.mp hu.2; omega
    · intro u hu
      rw [mem_inter, mem_ctr] at hu
      have := hpL _ ht
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hu.1, by omega⟩, hu.2⟩)
  have himgLo : Hi.image f ⊆ Lo := fun y hy => by
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hy; exact (hf v hv).1
  set R := Lo \ Hi.image f with hR
  have hsplit : Hi.card + Lo.card = U.card := card_filter_add_card_filter_not _
  have hcimg : (Hi.image f).card = Hi.card := card_image_of_injOn hinj
  have hle : Hi.card ≤ Lo.card := hcimg ▸ card_le_card himgLo
  have hRcard : R.card = Lo.card - Hi.card := by
    rw [hR, card_sdiff_of_subset himgLo, hcimg]
  have hRe : Even R.card := by
    rw [hRcard]
    obtain ⟨k, hk⟩ := heven
    exact ⟨k - Hi.card, by omega⟩
  have hRpm : HasPM G R := hasPM_clique' G R hRe fun x hx y hy hxy => by
    have h1 := (mem_filter.mp (mem_sdiff.mp hx).1).2
    have h2 := (mem_filter.mp (mem_sdiff.mp hy).1).2
    exact hcl x y (by omega) (by omega) hxy
  have hmain := hasPM_of_injOn G f R hRpm Hi hinj
    (fun v hv h => (mem_filter.mp (hf v hv).1).2 (mem_filter.mp h).2)
    (fun v hv => by
      have hv' := mem_filter.mp hv
      have h1 := (hf v hv).2
      exact (hadj v (f v) hv'.2 (hU v hv'.1) h1).symm.symm)
    (by
      rw [Finset.disjoint_left]
      intro x hx hx'
      have hxLo := (mem_sdiff.mp hx).1
      rcases mem_union.mp hx' with h | h
      · exact (mem_filter.mp hxLo).2 (mem_filter.mp h).2
      · exact (mem_sdiff.mp hx).2 h)
  convert hmain using 1
  ext x
  have := @himgLo x
  simp only [mem_union, mem_sdiff, hR, hHi, hLo, mem_filter] at this ⊢
  constructor
  · intro hx
    by_cases h : L ≤ x.val
    · exact Or.inl (Or.inl ⟨hx, h⟩)
    · by_cases h' : x ∈ Hi.image f
      · exact Or.inl (Or.inr h')
      · exact Or.inr ⟨⟨hx, h⟩, h'⟩
  · rintro ((h | h) | h)
    · exact h.1
    · exact (this h).1
    · exact h.1.1

/-- **Dense test with deletions.**  If the tested prefixes lie below `cc ≤ L`, deleting from
`U` an even set `P` of vertices `≥ cc` keeps the test, so `U \ P` has a perfect matching. -/
lemma dense_del (G : Finset (Edge n)) (L m cc : ℕ) (p : ℕ → ℕ) {U P : Finset (Fin n)}
    (hU : ∀ v ∈ U, v.val < m) (heven : Even U.card)
    (htest : ∀ t ∈ Icc 1 (m - L), (U ∩ ivl n (m - t) m).card ≤ (U ∩ ctr n (p t)).card)
    (hpc : ∀ t ∈ Icc 1 (m - L), p t ≤ cc) (hcL : cc ≤ L)
    (hcl : ∀ x y : Fin n, x.val < L → y.val < L → x ≠ y → Adj G x y)
    (hadj : ∀ v x : Fin n, L ≤ v.val → v.val < m → x.val < p (m - v.val) → Adj G v x)
    (hPU : P ⊆ U) (hPc : ∀ v ∈ P, cc ≤ v.val) (hPe : Even P.card) : HasPM G (U \ P) := by
  refine dense_side G L m p (fun v hv => hU v (mem_sdiff.mp hv).1) ?_ (fun t ht => ?_)
    (fun t ht => (hpc t ht).trans hcL) hcl hadj
  · rw [card_sdiff_of_subset hPU]
    exact (Nat.even_sub (card_le_card hPU)).mpr (iff_of_true heven hPe)
  · refine le_trans (card_le_card ?_) (le_trans (htest t ht) (le_of_eq (congrArg card ?_)))
    · intro x hx; rw [mem_inter] at hx ⊢; exact ⟨(mem_sdiff.mp hx.1).1, hx.2⟩
    · ext x
      simp only [mem_inter, mem_sdiff, mem_ctr]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨⟨h1, fun hx => ?_⟩, h2⟩
        have := hPc x hx; have := hpc t ht; omega
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩

end Tests

/-! ### The tests imply admissibility -/

section Adm

variable {n : ℕ}

lemma mate_mem_ivl (hn : Even n) {lo hi : ℕ} (hlo : Even lo) (hhi : Even hi) (v : Fin n) :
    mate v ∈ ivl n lo hi ↔ v ∈ ivl n lo hi := by
  obtain ⟨a, ha⟩ := hlo; obtain ⟨b, hb⟩ := hhi
  rw [mem_ivl, mem_ivl, mate_val hn]
  split_ifs <;> omega

lemma image_mate_inter (hn : Even n) {lo hi : ℕ} (hlo : Even lo) (hhi : Even hi)
    (U : Finset (Fin n)) : U.image mate ∩ ivl n lo hi = (U ∩ ivl n lo hi).image mate := by
  ext y
  simp only [mem_inter, mem_image]
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, hy⟩
    exact ⟨u, ⟨hu, (mate_mem_ivl hn hlo hhi u).mp hy⟩, rfl⟩
  · rintro ⟨u, ⟨hu, hu'⟩, rfl⟩
    exact ⟨⟨u, hu, rfl⟩, (mate_mem_ivl hn hlo hhi u).mpr hu'⟩

/-- Counting inside an interval with even endpoints is invariant under `mate`. -/
lemma card_image_mate_inter (hn : Even n) {lo hi : ℕ} (hlo : Even lo) (hhi : Even hi)
    (U : Finset (Fin n)) : (U.image mate ∩ ivl n lo hi).card = (U ∩ ivl n lo hi).card := by
  rw [image_mate_inter hn hlo hhi, card_image_of_injective _ (mate_injective hn)]

lemma image_mate_image_mate (hn : Even n) (U : Finset (Fin n)) : (U.image mate).image mate = U := by
  rw [image_image]
  have : (mate ∘ mate : Fin n → Fin n) = id := funext fun v => mate_mate hn v
  rw [this, image_id]

lemma inter_rim_eq_sdiff {c r : ℕ} {T : Finset (Fin n)} (hT : T ⊆ ctr n (c + r)) :
    T ∩ rim n c r = T \ ctr n c := by
  ext x
  simp only [mem_inter, mem_sdiff, mem_rim, mem_ctr]
  constructor
  · rintro ⟨h1, h2, _⟩; exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩; have := mem_ctr.mp (hT h1); exact ⟨h1, by omega, this⟩

/-- The last `t` centers split between `U` and its complement in the centers. -/
lemma card_ctr_sdiff_inter {c t : ℕ} (hcn : c ≤ n) (htc : t ≤ c) (U : Finset (Fin n)) :
    ((ctr n c \ U) ∩ ivl n (c - t) c).card + (U ∩ ivl n (c - t) c).card = t := by
  have e : (ctr n c \ U) ∩ ivl n (c - t) c = ivl n (c - t) c \ U := by
    ext x; simp only [mem_inter, mem_sdiff, mem_ctr, mem_ivl]; tauto
  have h := card_sdiff_add_card_inter (ivl n (c - t) c) U
  rw [card_ivl hcn] at h
  rw [e, inter_comm U]
  omega

lemma rim_inter_ivl {c r q : ℕ} (hq : q ≤ r) : rim n c r ∩ ivl n c (c + q) = ivl n c (c + q) := by
  refine inter_eq_right.mpr fun x hx => ?_
  rw [mem_ivl] at hx; rw [mem_rim]; omega

lemma inter_ivl_rim {c r : ℕ} {S : Finset (Fin n)} (hS : S ⊆ rim n c r) :
    S ∩ ivl n c (c + r) = S := by
  refine inter_eq_left.mpr fun x hx => ?_
  rw [mem_ivl]; exact mem_rim.mp (hS hx)

/-- **Mixed pair: the tests imply admissibility.**  For a `c`-subset `T` of `[0, c + r)`, the
index `(A, S) = (C \ T, σ(T ∩ D))` is admissible if the sparse test holds for `(A, S)` (stated
through `T`) in `G₁` and the dense test holds for `T` (the partner set `J`) in `G₂`. -/
lemma mixed_admissible (hn : Even n) {c r L : ℕ} (hc : Even c) (hr : Even r) (hmn : c + r ≤ n)
    {G₁ G₂ : Finset (Edge n)} (q p : ℕ → ℕ) (hqe : ∀ t, Even (q t)) (hqr : ∀ t, q t ≤ r)
    (hpc : ∀ t ∈ Icc 1 (c + r - L), p t ≤ c) (hcL : c ≤ L)
    (hcl₁ : ∀ x y : Fin n, x.val < c → y.val < c → x ≠ y → Adj G₁ x y)
    (hadj₁ : ∀ v x : Fin n, v.val < c → c ≤ x.val → x.val < c + q (c - v.val) → Adj G₁ v x)
    (hcl₂ : ∀ x y : Fin n, x.val < L → y.val < L → x ≠ y → Adj G₂ x y)
    (hadj₂ : ∀ v x : Fin n, L ≤ v.val → v.val < c + r → x.val < p (c + r - v.val) → Adj G₂ v x)
    {T : Finset (Fin n)} (hT : T ⊆ ctr n (c + r)) (hTc : T.card = c)
    (hts : ∀ t ∈ Icc 1 c, q t < r →
      t ≤ (T ∩ ivl n (c - t) c).card + (T ∩ ivl n c (c + q t)).card)
    (htd : ∀ t ∈ Icc 1 (c + r - L),
      (T ∩ ivl n (c + r - t) (c + r)).card ≤ (T ∩ ctr n (p t)).card) :
    Admissible G₁ G₂ c r (ctr n c \ T) ((T ∩ rim n c r).image mate) := by
  classical
  have hcn : c ≤ n := by omega
  set D := rim n c r with hD
  set S := (T ∩ D).image mate with hS
  have hSD : S ⊆ D := by
    intro y hy
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hy
    exact (mate_mem_rim hn hc hr).mpr (mem_inter.mp hu).2
  refine ⟨sdiff_subset, hSD, fun P hP hPcl => ?_⟩
  have hPm : ∀ v ∈ P, mate v ∈ P := fun v hv => by
    rw [← rimSwap_eq_mate hc (hSD (hP hv))]; exact hPcl v hv
  have hPe : Even P.card := even_card_of_closed hn hPm
  have hTsplit : (T ∩ ctr n c).card + (T ∩ D).card = c := by
    rw [hD, inter_rim_eq_sdiff hT, card_inter_add_card_sdiff, hTc]
  have hAcard : (ctr n c \ T).card + (T ∩ ctr n c).card = c := by
    have h := card_sdiff_add_card_inter (ctr n c) T
    rw [card_ctr' hcn, inter_comm] at h
    exact h
  have hScard : S.card = (T ∩ D).card := card_image_of_injective _ (mate_injective hn)
  constructor
  · refine sparse_side G₁ c q (fun v hv => mem_ctr.mp (mem_sdiff.mp hv).1)
      (fun v hv => (mem_rim.mp (hSD hv)).1) (by omega) (fun t ht => ?_) hadj₁ hcl₁ hP hPe
    have htc := mem_Icc.mp ht
    have hLt := card_ctr_sdiff_inter hcn htc.2 T
    have hRq : (S ∩ ivl n c (c + q t)).card = (T ∩ ivl n c (c + q t)).card := by
      rw [hS, card_image_mate_inter hn hc (hc.add (hqe t)), inter_assoc, hD,
        rim_inter_ivl (hqr t)]
    rcases lt_or_eq_of_le (hqr t) with hlt | heq
    · have := hts t ht hlt
      omega
    · rw [heq, inter_ivl_rim hSD]
      have := card_le_card (inter_subset_left (s₁ := ctr n c \ T) (s₂ := ivl n (c - t) c))
      omega
  · rw [sdiff_sdiff_right_self, image_rimSwap hc (sdiff_subset.trans hSD),
      image_sdiff _ _ (mate_injective hn), hS, image_mate_image_mate hn]
    set P' := P.image mate with hP'
    have hP'T : P' ⊆ T ∩ D := by
      have := image_subset_image (f := mate) hP
      rwa [hS, image_mate_image_mate hn] at this
    have hP'c : ∀ v ∈ P', c ≤ v.val := fun v hv => (mem_rim.mp (mem_inter.mp (hP'T hv)).2).1
    have heq : ctr n c ⊓ T ∪ (T ∩ D) \ P' = T \ P' := by
      ext x
      simp only [mem_union, mem_inter, mem_sdiff, mem_ctr]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨⟨h1, _⟩, h3⟩)
        · exact ⟨h2, fun h => by have := hP'c x h; omega⟩
        · exact ⟨h1, h3⟩
      · rintro ⟨h1, h2⟩
        by_cases hx : x.val < c
        · exact Or.inl ⟨hx, h1⟩
        · refine Or.inr ⟨⟨h1, ?_⟩, h2⟩
          rw [hD, mem_rim]; have := mem_ctr.mp (hT h1); omega
    rw [heq]
    refine dense_del G₂ L (c + r) c p (fun v hv => mem_ctr.mp (hT hv)) (hTc ▸ hc) htd hpc hcL
      hcl₂ hadj₂ (hP'T.trans inter_subset_left) hP'c ?_
    rw [hP', card_image_of_injective _ (mate_injective hn)]; exact hPe

/-- **Two sparse graphs: the tests imply admissibility.**  `A ⊆ C`, `S ⊆ D` with
`|A| = |S| = c/2`; the sparse test for `(A, S)` in `G₁` and for `(C \ A, σ S)` in `G₂`. -/
lemma sparse_admissible (hn : Even n) {c r : ℕ} (hc : Even c) (hr : Even r) (hmn : c + r ≤ n)
    {G₁ G₂ : Finset (Edge n)} (q : ℕ → ℕ) (hqe : ∀ t, Even (q t)) (hqr : ∀ t, q t ≤ r)
    (hcl₁ : ∀ x y : Fin n, x.val < c → y.val < c → x ≠ y → Adj G₁ x y)
    (hadj₁ : ∀ v x : Fin n, v.val < c → c ≤ x.val → x.val < c + q (c - v.val) → Adj G₁ v x)
    (hcl₂ : ∀ x y : Fin n, x.val < c → y.val < c → x ≠ y → Adj G₂ x y)
    (hadj₂ : ∀ v x : Fin n, v.val < c → c ≤ x.val → x.val < c + q (c - v.val) → Adj G₂ v x)
    {A S : Finset (Fin n)} (hA : A ⊆ ctr n c) (hS : S ⊆ rim n c r) (hAc : A.card = c / 2)
    (hSc : S.card = c / 2)
    (ht1 : ∀ t ∈ Icc 1 c, q t < r →
      (A ∩ ivl n (c - t) c).card ≤ (S ∩ ivl n c (c + q t)).card)
    (ht2 : ∀ t ∈ Icc 1 c, q t < r →
      t ≤ (A ∩ ivl n (c - t) c).card + (S ∩ ivl n c (c + q t)).card) :
    Admissible G₁ G₂ c r A S := by
  classical
  have hcn : c ≤ n := by omega
  refine ⟨hA, hS, fun P hP hPcl => ?_⟩
  have hPm : ∀ v ∈ P, mate v ∈ P := fun v hv => by
    rw [← rimSwap_eq_mate hc (hS (hP hv))]; exact hPcl v hv
  have hPe : Even P.card := even_card_of_closed hn hPm
  constructor
  · refine sparse_side G₁ c q (fun v hv => mem_ctr.mp (hA hv))
      (fun v hv => (mem_rim.mp (hS hv)).1) (hAc.trans hSc.symm) (fun t ht => ?_) hadj₁ hcl₁ hP hPe
    rcases lt_or_eq_of_le (hqr t) with hlt | heq
    · exact ht1 t ht hlt
    · rw [heq, inter_ivl_rim hS, hSc, ← hAc]
      exact card_le_card inter_subset_left
  · rw [image_rimSwap hc (sdiff_subset.trans hS), image_sdiff _ _ (mate_injective hn)]
    have hS' : S.image mate ⊆ rim n c r := by
      intro y hy
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hy
      exact (mate_mem_rim hn hc hr).mpr (hS hu)
    have hA'c : (ctr n c \ A).card = c / 2 := by
      rw [card_sdiff_of_subset hA, card_ctr' hcn, hAc]
      obtain ⟨k, hk⟩ := hc; omega
    have hS'c : (S.image mate).card = c / 2 := by
      rw [card_image_of_injective _ (mate_injective hn), hSc]
    refine sparse_side G₂ c q (fun v hv => mem_ctr.mp (mem_sdiff.mp hv).1)
      (fun v hv => (mem_rim.mp (hS' hv)).1) (hA'c.trans hS'c.symm) (fun t ht => ?_) hadj₂ hcl₂
      (image_subset_image hP) ?_
    · have htc := mem_Icc.mp ht
      have hLt := card_ctr_sdiff_inter hcn htc.2 A
      have hRq : (S.image mate ∩ ivl n c (c + q t)).card = (S ∩ ivl n c (c + q t)).card :=
        card_image_mate_inter hn hc (hc.add (hqe t)) S
      rcases lt_or_eq_of_le (hqr t) with hlt | heq
      · have := ht2 t ht hlt
        omega
      · rw [heq, inter_ivl_rim hS', hS'c, ← hA'c]
        exact card_le_card inter_subset_left
    · rw [card_image_of_injective _ (mate_injective hn)]; exact hPe

/-- The partner set `(C \ T) ∪ σ(T ∩ D)` of a subset `T` of `[0, m)`. -/
def partner (n cc r : ℕ) (T : Finset (Fin n)) : Finset (Fin n) :=
  (ctr n cc \ T) ∪ (T ∩ rim n cc r).image mate

/-- **Two dense graphs: the tests imply admissibility.**  For an even `T ⊆ [0, cc + r)`, the
index `(T ∩ C, T ∩ D)` is admissible if `T` passes the dense test in `G₁` and its partner set
passes the dense test in `G₂`. -/
lemma dense_admissible (hn : Even n) {cc r L : ℕ} (hc : Even cc) (hr : Even r)
    (hmn : cc + r ≤ n) {G₁ G₂ : Finset (Edge n)} (p : ℕ → ℕ)
    (hpc : ∀ t ∈ Icc 1 (cc + r - L), p t ≤ cc) (hcL : cc ≤ L)
    (hcl₁ : ∀ x y : Fin n, x.val < L → y.val < L → x ≠ y → Adj G₁ x y)
    (hadj₁ : ∀ v x : Fin n, L ≤ v.val → v.val < cc + r → x.val < p (cc + r - v.val) → Adj G₁ v x)
    (hcl₂ : ∀ x y : Fin n, x.val < L → y.val < L → x ≠ y → Adj G₂ x y)
    (hadj₂ : ∀ v x : Fin n, L ≤ v.val → v.val < cc + r → x.val < p (cc + r - v.val) → Adj G₂ v x)
    {T : Finset (Fin n)} (hT : T ⊆ ctr n (cc + r)) (hTe : Even T.card)
    (ht1 : ∀ t ∈ Icc 1 (cc + r - L),
      (T ∩ ivl n (cc + r - t) (cc + r)).card ≤ (T ∩ ctr n (p t)).card)
    (ht2 : ∀ t ∈ Icc 1 (cc + r - L),
      (partner n cc r T ∩ ivl n (cc + r - t) (cc + r)).card ≤
        (partner n cc r T ∩ ctr n (p t)).card) :
    Admissible G₁ G₂ cc r (T ∩ ctr n cc) (T ∩ rim n cc r) := by
  classical
  set D := rim n cc r with hD
  refine ⟨inter_subset_right, inter_subset_right, fun P hP hPcl => ?_⟩
  have hPD : P ⊆ D := hP.trans inter_subset_right
  have hPm : ∀ v ∈ P, mate v ∈ P := fun v hv => by
    rw [← rimSwap_eq_mate hc (hPD hv)]; exact hPcl v hv
  have hPe : Even P.card := even_card_of_closed hn hPm
  have hPc : ∀ v ∈ P, cc ≤ v.val := fun v hv => (mem_rim.mp (hPD hv)).1
  constructor
  · have heq : T ∩ ctr n cc ∪ (T ∩ D) \ P = T \ P := by
      ext x
      simp only [mem_union, mem_inter, mem_sdiff, mem_ctr]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨⟨h1, _⟩, h3⟩)
        · exact ⟨h1, fun h => by have := hPc x h; omega⟩
        · exact ⟨h1, h3⟩
      · rintro ⟨h1, h2⟩
        by_cases hx : x.val < cc
        · exact Or.inl ⟨h1, hx⟩
        · refine Or.inr ⟨⟨h1, ?_⟩, h2⟩
          rw [hD, mem_rim]; have := mem_ctr.mp (hT h1); omega
    rw [heq]
    exact dense_del G₁ L (cc + r) cc p (fun v hv => mem_ctr.mp (hT hv)) hTe ht1 hpc hcL hcl₁ hadj₁
      (hP.trans inter_subset_left) hPc hPe
  · rw [image_rimSwap hc (sdiff_subset.trans inter_subset_right),
      image_sdiff _ _ (mate_injective hn)]
    set P' := P.image mate with hP'
    have hP'D : P' ⊆ D := by
      intro y hy
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hy
      exact (mate_mem_rim hn hc hr).mpr (hPD hu)
    have hP'c : ∀ v ∈ P', cc ≤ v.val := fun v hv => (mem_rim.mp (hP'D hv)).1
    have heq : ctr n cc \ (T ∩ ctr n cc) ∪ ((T ∩ D).image mate \ P') =
        partner n cc r T \ P' := by
      ext x
      simp only [partner, mem_union, mem_inter, mem_sdiff, mem_ctr, hD]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h3⟩)
        · exact ⟨Or.inl ⟨h1, fun h => h2 ⟨h, h1⟩⟩, fun h => by have := hP'c x h; omega⟩
        · exact ⟨Or.inr h1, h3⟩
      · rintro ⟨h1 | h1, h2⟩
        · exact Or.inl ⟨h1.1, fun h => h1.2 h.1⟩
        · exact Or.inr ⟨h1, h2⟩
    rw [heq]
    have hpartM : partner n cc r T ⊆ ctr n (cc + r) := by
      intro x hx
      rcases mem_union.mp hx with h | h
      · rw [mem_ctr]; have := mem_ctr.mp (mem_sdiff.mp h).1; omega
      · obtain ⟨u, hu, rfl⟩ := mem_image.mp h
        have := (mate_mem_rim hn hc hr).mpr (mem_inter.mp hu).2
        rw [mem_ctr]; exact (mem_rim.mp this).2
    have hpartE : Even (partner n cc r T).card := by
      have hdis : Disjoint (ctr n cc \ T) ((T ∩ D).image mate) := by
        rw [Finset.disjoint_left]
        intro x hx hx'
        obtain ⟨u, hu, rfl⟩ := mem_image.mp hx'
        have h1 := (mate_mem_rim hn hc hr).mpr (mem_inter.mp hu).2
        have h2 := mem_ctr.mp (mem_sdiff.mp hx).1
        have := (mem_rim.mp h1).1
        omega
      have hTsplit : (T ∩ ctr n cc).card + (T ∩ D).card = T.card := by
        rw [hD, inter_rim_eq_sdiff hT, card_inter_add_card_sdiff]
      have hA : (ctr n cc \ T).card + (T ∩ ctr n cc).card = cc := by
        have h := card_sdiff_add_card_inter (ctr n cc) T
        rw [inter_comm, card_ctr' (by omega)] at h
        exact h
      have hle1 : (T ∩ ctr n cc).card ≤ T.card := card_le_card inter_subset_left
      rw [partner, card_union_of_disjoint hdis, card_image_of_injective _ (mate_injective hn)]
      obtain ⟨a, ha⟩ := hc
      obtain ⟨b, hb⟩ := hTe
      exact ⟨a + b - (T ∩ ctr n cc).card, by omega⟩
    refine dense_del G₂ L (cc + r) cc p (fun v hv => mem_ctr.mp (hpartM hv)) hpartE ht2 hpc hcL
      hcl₂ hadj₂ ((image_subset_image hP).trans subset_union_right) hP'c ?_
    rw [hP', card_image_of_injective _ (mate_injective hn)]; exact hPe

end Adm

/-! ### Analytic helpers: tail sums, deviations, floors -/

section Analytic

open Real

/-- Two counts within `z` of their means `e₁ + 2z ≤ e₂` are ordered. -/
lemma le_of_dev {X Y e₁ e₂ z : ℝ} (h1 : |X - e₁| < z) (h2 : |Y - e₂| < z)
    (h : e₁ + 2 * z ≤ e₂) : X ≤ Y := by
  have := (abs_lt.mp h1).2; have := (abs_lt.mp h2).1; linarith

/-- Geometric tail: `∑_{t=1}^N e^{-(K+t)/(6·10^6)} ≤ (6·10^6 + 1) e^{-K/(6·10^6)}`. -/
lemma tail_sum_le (K : ℝ) (N : ℕ) :
    ∑ t ∈ Icc 1 N, exp (-(K + t) / 6000000) ≤ 6000001 * exp (-K / 6000000) := by
  set y := exp (-1 / 6000000) with hy
  have hy0 : 0 ≤ y := (exp_pos _).le
  have hy1 : 1 / 6000001 ≤ 1 - y := by
    have h := add_one_le_exp (1 / 6000000 : ℝ)
    have e : y = (exp (1 / 6000000))⁻¹ := by rw [hy, ← exp_neg]; ring_nf
    have : y ≤ 6000000 / 6000001 := by
      rw [e]
      rw [inv_le_comm₀ (exp_pos _) (by norm_num)]
      calc (6000000 / 6000001 : ℝ)⁻¹ = 1 / 6000000 + 1 := by norm_num
        _ ≤ _ := h
    linarith
  have hterm : ∀ t : ℕ, exp (-(K + t) / 6000000) = exp (-K / 6000000) * y ^ t := by
    intro t
    rw [hy, ← exp_nat_mul, ← exp_add]; congr 1; ring
  simp_rw [hterm]
  rw [← mul_sum, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  have hsub : ∑ t ∈ Icc 1 N, y ^ t ≤ ∑ t ∈ range (N + 1), y ^ t :=
    sum_le_sum_of_subset_of_nonneg (fun t ht => by
      rw [mem_Icc] at ht; rw [mem_range]; omega) (fun t _ _ => pow_nonneg hy0 t)
  have hgeom := geom_sum_mul_neg y (N + 1)
  set S := ∑ t ∈ range (N + 1), y ^ t with hS
  have hS0 : 0 ≤ S := sum_nonneg fun t _ => pow_nonneg hy0 t
  have h1 : S * (1 - y) ≤ 1 := by rw [hgeom]; linarith [pow_nonneg hy0 (N + 1)]
  have h2 := mul_le_mul_of_nonneg_left hy1 hS0
  linarith

/-- The numerical union bound: `(6·10^6 + 1) e^{-10^9/(6·10^6)} ≤ 1/64`. -/
lemma tail_small : 6000001 * exp (-((10 : ℝ) ^ 9) / 6000000) ≤ 1 / 64 := by
  have h2 : (2 : ℝ) ^ 100 ≤ exp 100 := by
    have := exp_nat_mul 1 100
    rw [show ((100 : ℕ) : ℝ) * 1 = 100 by norm_num] at this
    rw [this]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (1 : ℝ)]) 100
  have h3 : exp (-((10 : ℝ) ^ 9) / 6000000) ≤ exp (-100) := exp_le_exp.mpr (by norm_num)
  have h4 : exp (-100) ≤ ((2 : ℝ) ^ 100)⁻¹ := by
    rw [exp_neg]; exact inv_anti₀ (by positivity) h2
  have : 6000001 * exp (-((10 : ℝ) ^ 9) / 6000000) ≤ 6000001 * ((2 : ℝ) ^ 100)⁻¹ := by
    gcongr; exact h3.trans h4
  refine this.trans ?_
  norm_num

lemma exp_dev_le {l K t : ℝ} (hl : 0 < l) (hKt : 0 < K + t) (hlt : l ≤ 3 * (K + t)) :
    exp (-2 * (0.0005 * (K + t)) ^ 2 / l) ≤ exp (-(K + t) / 6000000) := by
  apply exp_le_exp.mpr
  rw [div_le_div_iff₀ hl (by norm_num)]
  nlinarith [mul_le_mul_of_nonneg_left hlt hKt.le]

/-- Hypergeometric tail with deviation `0.0005 (K + t)` over at most `3 (K + t)` positions. -/
lemma dev_hyper {α : Type*} [DecidableEq α] (G P : Finset α) (m c l : ℕ) (hG : G.card = m)
    (hc : c ≤ m) (hm : 0 < m) (hP : P ⊆ G) (hl : P.card = l) (hl0 : 0 < l) {K t : ℝ}
    (hKt : 0 < K + t) (hlt : (l : ℝ) ≤ 3 * (K + t)) :
    (((G.powersetCard c).filter fun T =>
        0.0005 * (K + t) ≤ |((T ∩ P).card : ℝ) - (c : ℝ) / m * l|).card : ℝ) ≤
      2 * (m.choose c) * exp (-(K + t) / 6000000) := by
  refine (card_powersetCard_dev_le G P m c l hG hc hm hP hl hl0 (by positivity)).trans ?_
  exact mul_le_mul_of_nonneg_left (exp_dev_le (by exact_mod_cast hl0) hKt hlt) (by positivity)

/-- Uniform-subset tail with deviation `0.0005 (K + t)` over at most `3 (K + t)` positions. -/
lemma dev_unif {α : Type*} [DecidableEq α] (G P : Finset α) (l : ℕ) (hP : P ⊆ G)
    (hl : P.card = l) (hl0 : 0 < l) {K t : ℝ} (hKt : 0 < K + t) (hlt : (l : ℝ) ≤ 3 * (K + t)) :
    ((G.powerset.filter fun T =>
        0.0005 * (K + t) ≤ |((T ∩ P).card : ℝ) - l / 2|).card : ℝ) ≤
      2 * 2 ^ G.card * exp (-(K + t) / 6000000) := by
  refine (card_powerset_dev_le G P hP l hl hl0 (by positivity)).trans ?_
  exact mul_le_mul_of_nonneg_left (exp_dev_le (by exact_mod_cast hl0) hKt hlt) (by positivity)

lemma nat_div_ge (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b - 1 ≤ ((a / b : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := a) hb
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h' : (a : ℝ) < ((a / b : ℕ) : ℝ) * b + b := by exact_mod_cast h
  rw [sub_le_iff_le_add, div_le_iff₀ hb']
  linarith

lemma two_floor_le {x : ℝ} (hx : 0 ≤ x) : ((2 * ⌊x / 2⌋₊ : ℕ) : ℝ) ≤ x := by
  push_cast
  have := Nat.floor_le (show 0 ≤ x / 2 by linarith)
  linarith

lemma two_floor_gt (x : ℝ) : x - 2 < ((2 * ⌊x / 2⌋₊ : ℕ) : ℝ) := by
  push_cast
  have := Nat.lt_floor_add_one (x / 2)
  linarith

/-- Half of the subsets of a nonempty set are even. -/
lemma card_even_powerset {α : Type*} [DecidableEq α] (M : Finset α) {v₀ : α} (hv₀ : v₀ ∈ M) :
    2 * (M.powerset.filter fun T => Even T.card).card = 2 ^ M.card := by
  have hsplit := card_filter_add_card_filter_not (s := M.powerset) fun T => Even T.card
  rw [card_powerset] at hsplit
  set tog : Finset α → Finset α := fun T => if v₀ ∈ T then T.erase v₀ else insert v₀ T with htog
  have htt : ∀ T, tog (tog T) = T := by
    intro T
    by_cases h : v₀ ∈ T
    · simp only [htog, h, ↓reduceIte, mem_erase, ne_eq, not_true_eq_false, false_and,
        insert_erase h]
    · simp only [htog, h, ↓reduceIte, mem_insert, true_or, erase_insert h]
  have hsub : ∀ T ∈ M.powerset, tog T ∈ M.powerset := by
    intro T hT
    rw [mem_powerset] at hT ⊢
    by_cases h : v₀ ∈ T
    · simp only [htog, h, ↓reduceIte]; exact (erase_subset _ _).trans hT
    · simp only [htog, h, ↓reduceIte]; exact insert_subset hv₀ hT
  have hpar : ∀ T, (Even (tog T).card ↔ ¬ Even T.card) := by
    intro T
    by_cases h : v₀ ∈ T
    · simp only [htog, h, ↓reduceIte]
      have h1 := card_erase_add_one h
      rw [← h1, Nat.even_add_one, not_not]
    · simp only [htog, h, ↓reduceIte]
      rw [card_insert_of_notMem h, Nat.even_add_one]
  have heq : (M.powerset.filter fun T => Even T.card).card =
      (M.powerset.filter fun T => ¬ Even T.card).card := by
    refine card_nbij' tog tog ?_ ?_ (fun T _ => htt T) (fun T _ => htt T)
    · intro T hT
      rw [mem_coe, mem_filter] at hT ⊢
      exact ⟨hsub T hT.1, fun h => (hpar T).mp h hT.2⟩
    · intro T hT
      rw [mem_coe, mem_filter] at hT ⊢
      exact ⟨hsub T hT.1, (hpar T).mpr hT.2⟩
  omega

end Analytic

/-! ### Counting: the tests pass for at least `7/8` of the indices -/

section Counting

open Real

variable {n : ℕ}

/-- Everything outside the bad set is good. -/
lemma count_assemble {β : Type*} [DecidableEq β] (𝒰 bad : Finset β) (good : β → Prop)
    [DecidablePred good] (hgood : ∀ x ∈ 𝒰, x ∉ bad → good x) :
    (𝒰.card : ℝ) - bad.card ≤ (𝒰.filter good).card := by
  have h1 := card_le_card_sdiff_add_card (s := 𝒰) (t := bad)
  have h2 : 𝒰 \ bad ⊆ 𝒰.filter good := fun x hx => by
    rw [mem_sdiff] at hx; exact mem_filter.mpr ⟨hx.1, hgood x hx.1 hx.2⟩
  have h3 := card_le_card h2
  have : (𝒰.card : ℝ) ≤ (𝒰.filter good).card + bad.card := by exact_mod_cast h1.trans (by omega)
  linarith

/-- Summing the per-test bounds over `1 ≤ t ≤ N`. -/
lemma sum_tail_bound (B K : ℝ) (hB : 0 ≤ B) (N : ℕ) (f : ℕ → ℝ)
    (hf : ∀ t ∈ Icc 1 N, f t ≤ 4 * B * exp (-(K + t) / 6000000)) :
    ∑ t ∈ Icc 1 N, f t ≤ 4 * B * (6000001 * exp (-K / 6000000)) := by
  refine (sum_le_sum hf).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (tail_sum_le K N) (by positivity)

/-- **Counting in the mixed case.**  `T` uniform among the `c`-subsets of `[0, m)`, `m = c + r`:
the sparse test (through `T`) and the dense test (for `T`) hold for at least `7/8` of them. -/
lemma mixed_count {c r L : ℕ} (K : ℝ) (hK : 0 < K) (q p : ℕ → ℕ) (hc0 : 0 < c)
    (hmn : c + r ≤ n) (hcm : 0.2 * ((c : ℝ) + r) ≤ c)
    (hq1 : ∀ t ∈ Icc 1 c, 1 ≤ q t)
    (hqlo : ∀ t ∈ Icc 1 c, q t < r → (r : ℝ) * t / c + (K + t) / 200 ≤ q t)
    (hqhi : ∀ t ∈ Icc 1 c, q t < r → (q t : ℝ) ≤ 3 * (K + t))
    (hpc : ∀ t ∈ Icc 1 (c + r - L), p t ≤ c)
    (hplo : ∀ t ∈ Icc 1 (c + r - L), (t : ℝ) + (K + t) / 200 ≤ p t)
    (hphi : ∀ t ∈ Icc 1 (c + r - L), (p t : ℝ) ≤ 3 * (K + t))
    (htail : 6000001 * exp (-K / 6000000) ≤ 1 / 64) :
    ∃ F : Finset (Finset (Fin n)), (∀ T ∈ F, T ⊆ ctr n (c + r) ∧ T.card = c ∧
      (∀ t ∈ Icc 1 c, q t < r →
        t ≤ (T ∩ ivl n (c - t) c).card + (T ∩ ivl n c (c + q t)).card) ∧
      (∀ t ∈ Icc 1 (c + r - L),
        (T ∩ ivl n (c + r - t) (c + r)).card ≤ (T ∩ ctr n (p t)).card)) ∧
      (7 / 8 : ℝ) * ((c + r).choose c : ℕ) ≤ F.card := by
  classical
  set m := c + r with hm
  set 𝒰 := (ctr n m).powersetCard c with h𝒰
  set B := m.choose c with hB
  have hM : (ctr n m).card = m := card_ctr' hmn
  have hcmle : c ≤ m := by omega
  have hm0 : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc0
  have hmc : (m : ℝ) = c + r := by rw [hm]; push_cast; ring
  set ρ : ℝ := (c : ℝ) / m with hρ
  have hρ2 : 0.2 ≤ ρ := by rw [hρ, le_div_iff₀ hmR, hmc]; linarith
  have hρ0 : 0 ≤ ρ := by linarith
  have hB0 : (0 : ℝ) ≤ B := by positivity
  set dev : Finset (Fin n) → ℕ → ℕ → Finset (Finset (Fin n)) := fun P l t =>
    𝒰.filter fun T => 0.0005 * (K + t) ≤ |((T ∩ P).card : ℝ) - (c : ℝ) / m * l| with hdev
  have hdevB : ∀ (P : Finset (Fin n)) (l t : ℕ), P ⊆ ctr n m → P.card = l → 0 < l →
      (l : ℝ) ≤ 3 * (K + t) → ((dev P l t).card : ℝ) ≤ 2 * B * exp (-(K + t) / 6000000) := by
    intro P l t hP hl hl0 hlt
    exact dev_hyper (ctr n m) P m c l hM hcmle hm0 hP hl hl0 (by positivity) hlt
  set b1 : ℕ → Finset (Finset (Fin n)) := fun t => dev (ivl n (c - t) c) t t ∪
    (if q t < r then dev (ivl n c (c + q t)) (q t) t else ∅) with hb1
  set b2 : ℕ → Finset (Finset (Fin n)) := fun t => dev (ivl n (m - t) m) t t ∪
    dev (ctr n (p t)) (p t) t with hb2
  set bad := (Icc 1 c).biUnion b1 ∪ (Icc 1 (m - L)).biUnion b2 with hbad
  have hKt : ∀ t : ℕ, 0 < K + t := fun t => by positivity
  have hb1B : ∀ t ∈ Icc 1 c, ((b1 t).card : ℝ) ≤ 4 * B * exp (-(K + t) / 6000000) := by
    intro t ht
    have htc := mem_Icc.mp ht
    have h1 : ((dev (ivl n (c - t) c) t t).card : ℝ) ≤ 2 * B * exp (-(K + t) / 6000000) :=
      hdevB _ t t (fun x hx => by rw [mem_ivl] at hx; rw [mem_ctr]; omega)
        (by rw [card_ivl (by omega)]; omega) (by omega) (by linarith [hKt t])
    have h2 : (((if q t < r then dev (ivl n c (c + q t)) (q t) t else ∅) :
        Finset (Finset (Fin n))).card : ℝ) ≤ 2 * B * exp (-(K + t) / 6000000) := by
      split_ifs with hq
      · exact hdevB _ (q t) t (fun x hx => by rw [mem_ivl] at hx; rw [mem_ctr]; omega)
          (by rw [card_ivl (by omega)]; omega) (hq1 t ht) (hqhi t ht hq)
      · simp only [card_empty, Nat.cast_zero]; positivity
    have := card_union_le (dev (ivl n (c - t) c) t t)
      (if q t < r then dev (ivl n c (c + q t)) (q t) t else ∅)
    have h3 : ((b1 t).card : ℝ) ≤ ((dev (ivl n (c - t) c) t t).card : ℝ) +
        (((if q t < r then dev (ivl n c (c + q t)) (q t) t else ∅) :
          Finset (Finset (Fin n))).card : ℝ) := by exact_mod_cast this
    linarith
  have hb2B : ∀ t ∈ Icc 1 (m - L), ((b2 t).card : ℝ) ≤ 4 * B * exp (-(K + t) / 6000000) := by
    intro t ht
    have htc := mem_Icc.mp ht
    have hpt := hpc t ht
    have hpt1 : 1 ≤ p t := by
      have := hplo t ht
      have : (1 : ℝ) ≤ p t := by
        have : (1 : ℝ) ≤ t := by exact_mod_cast htc.1
        linarith [hKt t]
      exact_mod_cast this
    have h1 : ((dev (ivl n (m - t) m) t t).card : ℝ) ≤ 2 * B * exp (-(K + t) / 6000000) :=
      hdevB _ t t (fun x hx => by rw [mem_ivl] at hx; rw [mem_ctr]; omega)
        (by rw [card_ivl (by omega)]; omega) (by omega) (by linarith [hKt t])
    have h2 : ((dev (ctr n (p t)) (p t) t).card : ℝ) ≤ 2 * B * exp (-(K + t) / 6000000) :=
      hdevB _ (p t) t (fun x hx => by rw [mem_ctr] at hx ⊢; omega)
        (card_ctr' (by omega)) (by omega) (hphi t ht)
    have := card_union_le (dev (ivl n (m - t) m) t t) (dev (ctr n (p t)) (p t) t)
    have h3 : ((b2 t).card : ℝ) ≤ ((dev (ivl n (m - t) m) t t).card : ℝ) +
        ((dev (ctr n (p t)) (p t) t).card : ℝ) := by exact_mod_cast this
    linarith
  have hbadB : (bad.card : ℝ) ≤ B / 8 := by
    have h1 : bad.card ≤ ∑ t ∈ Icc 1 c, (b1 t).card + ∑ t ∈ Icc 1 (m - L), (b2 t).card :=
      (card_union_le _ _).trans (add_le_add card_biUnion_le card_biUnion_le)
    have h1' : (bad.card : ℝ) ≤ ∑ t ∈ Icc 1 c, ((b1 t).card : ℝ) +
        ∑ t ∈ Icc 1 (m - L), ((b2 t).card : ℝ) := by exact_mod_cast h1
    have h2 := sum_tail_bound B K hB0 c (fun t => ((b1 t).card : ℝ)) hb1B
    have h3 := sum_tail_bound B K hB0 (m - L) (fun t => ((b2 t).card : ℝ)) hb2B
    nlinarith
  have hgood : ∀ T ∈ 𝒰, T ∉ bad →
      (∀ t ∈ Icc 1 c, q t < r →
        t ≤ (T ∩ ivl n (c - t) c).card + (T ∩ ivl n c (c + q t)).card) ∧
      (∀ t ∈ Icc 1 (m - L),
        (T ∩ ivl n (m - t) m).card ≤ (T ∩ ctr n (p t)).card) := by
    intro T hT hTb
    have hnd : ∀ (P : Finset (Fin n)) (l t : ℕ), T ∉ dev P l t →
        |((T ∩ P).card : ℝ) - ρ * l| < 0.0005 * (K + t) := by
      intro P l t h
      rw [hdev, mem_filter, not_and, not_le] at h
      exact h hT
    constructor
    · intro t ht hq
      have hT1 : T ∉ b1 t := fun h => hTb (mem_union_left _ (mem_biUnion.mpr ⟨t, ht, h⟩))
      rw [hb1, mem_union, not_or, ite_eq_left_of_eq_true _ _ (eq_true hq)] at hT1
      have d1 := hnd _ _ _ hT1.1
      have d2 := hnd _ _ _ hT1.2
      have hqt := hqlo t ht hq
      have hkey : ρ * ((r : ℝ) * t / c) = t - ρ * t := by
        rw [hρ]; field_simp; rw [hmc]; ring
      have hcond : ((t : ℝ) - ρ * t) + 2 * (0.0005 * (K + t)) ≤ ρ * q t := by
        have := mul_le_mul_of_nonneg_left hqt hρ0
        nlinarith [hKt t]
      have := le_of_dev (X := (t : ℝ) - (T ∩ ivl n (c - t) c).card)
        (by rw [show (t : ℝ) - ((T ∩ ivl n (c - t) c).card : ℝ) - ((t : ℝ) - ρ * t) =
          -(((T ∩ ivl n (c - t) c).card : ℝ) - ρ * t) by ring, abs_neg]; exact d1) d2 hcond
      have : (t : ℝ) ≤ ((T ∩ ivl n (c - t) c).card : ℝ) + ((T ∩ ivl n c (c + q t)).card : ℝ) := by
        linarith
      exact_mod_cast this
    · intro t ht
      have hT2 : T ∉ b2 t := fun h => hTb (mem_union_right _ (mem_biUnion.mpr ⟨t, ht, h⟩))
      rw [hb2, mem_union, not_or] at hT2
      have d1 := hnd _ _ _ hT2.1
      have d2 := hnd _ _ _ hT2.2
      have hpt := hplo t ht
      have hcond : ρ * t + 2 * (0.0005 * (K + t)) ≤ ρ * p t := by
        have := mul_le_mul_of_nonneg_left hpt hρ0
        nlinarith [hKt t]
      have := le_of_dev d1 d2 hcond
      exact_mod_cast this
  have hasm := count_assemble 𝒰 bad _ hgood
  have hU : (𝒰.card : ℝ) = B := by rw [h𝒰, card_powersetCard, hM]
  rw [hU] at hasm
  have key : (7 / 8 : ℝ) * B ≤ (B : ℝ) - bad.card := by linarith
  refine ⟨_, fun T hT => ?_, key.trans hasm⟩
  rw [mem_filter, h𝒰, mem_powersetCard] at hT
  exact ⟨hT.1.1, hT.1.2, hT.2.1, hT.2.2⟩

/-- **Counting for two sparse graphs.**  `A ⊆ C`, `S ⊆ D` independent uniform `c/2`-subsets: the
sparse tests for `(A, S)` and for `(C \ A, σ S)` hold for at least `7/8` of the pairs. -/
lemma sparse_count {c r : ℕ} (K : ℝ) (hK : 0 < K) (q : ℕ → ℕ) (hc : Even c) (hc0 : 0 < c)
    (hmn : c + r ≤ n) (hcr : c / 2 ≤ r) (hrc : 0.4 * (r : ℝ) ≤ c)
    (hq1 : ∀ t ∈ Icc 1 c, 1 ≤ q t) (hqr : ∀ t, q t ≤ r)
    (hqlo : ∀ t ∈ Icc 1 c, q t < r → (r : ℝ) * t / c + (K + t) / 200 ≤ q t)
    (hqhi : ∀ t ∈ Icc 1 c, q t < r → (q t : ℝ) ≤ 3 * (K + t))
    (htail : 6000001 * exp (-K / 6000000) ≤ 1 / 64) :
    ∃ F : Finset (Finset (Fin n) × Finset (Fin n)), (∀ x ∈ F,
      (x.1 ⊆ ctr n c ∧ x.1.card = c / 2) ∧ (x.2 ⊆ rim n c r ∧ x.2.card = c / 2) ∧
        (∀ t ∈ Icc 1 c, q t < r →
          (x.1 ∩ ivl n (c - t) c).card ≤ (x.2 ∩ ivl n c (c + q t)).card) ∧
        (∀ t ∈ Icc 1 c, q t < r →
          t ≤ (x.1 ∩ ivl n (c - t) c).card + (x.2 ∩ ivl n c (c + q t)).card)) ∧
      (7 / 8 : ℝ) * ((c.choose (c / 2) * r.choose (c / 2) : ℕ) : ℝ) ≤ F.card := by
  classical
  set 𝒰A := (ctr n c).powersetCard (c / 2) with h𝒰A
  set 𝒰S := (rim n c r).powersetCard (c / 2) with h𝒰S
  set 𝒰 := 𝒰A ×ˢ 𝒰S with h𝒰
  set BA := c.choose (c / 2) with hBA
  set BS := r.choose (c / 2) with hBS
  have hC : (ctr n c).card = c := card_ctr' (by omega)
  have hD : (rim n c r).card = r := card_rim' hmn
  have hr0 : 0 < r := by obtain ⟨k, hk⟩ := hc; omega
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc0
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr0
  have hc2 : ((c / 2 : ℕ) : ℝ) * 2 = c := by
    obtain ⟨k, hk⟩ := hc
    rw [show c / 2 = k by omega, hk]; push_cast; ring
  set ρA : ℝ := ((c / 2 : ℕ) : ℝ) / c with hρA
  set ρS : ℝ := ((c / 2 : ℕ) : ℝ) / r with hρS
  have hρA2 : ρA = 1 / 2 := by rw [hρA]; field_simp; linarith
  have hρS2 : 0.2 ≤ ρS := by rw [hρS, le_div_iff₀ hrR]; linarith
  have hρS0 : 0 ≤ ρS := by linarith
  have hBA0 : (0 : ℝ) ≤ BA := by positivity
  have hBS0 : (0 : ℝ) ≤ BS := by positivity
  have hKt : ∀ t : ℕ, 0 < K + t := fun t => by positivity
  set dA : ℕ → Finset (Finset (Fin n) × Finset (Fin n)) := fun t =>
    𝒰.filter fun x => 0.0005 * (K + t) ≤ |((x.1 ∩ ivl n (c - t) c).card : ℝ) - ρA * t| with hdA
  set dS : ℕ → Finset (Finset (Fin n) × Finset (Fin n)) := fun t =>
    if q t < r then 𝒰.filter fun x =>
      0.0005 * (K + t) ≤ |((x.2 ∩ ivl n c (c + q t)).card : ℝ) - ρS * (q t : ℕ)| else ∅ with hdS
  set bad := (Icc 1 c).biUnion fun t => dA t ∪ dS t with hbad
  have hdAB : ∀ t ∈ Icc 1 c, ((dA t).card : ℝ) ≤ 2 * (BA * BS : ℕ) * exp (-(K + t) / 6000000) := by
    intro t ht
    have htc := mem_Icc.mp ht
    have e : dA t = (𝒰A.filter fun A =>
        0.0005 * (K + t) ≤ |((A ∩ ivl n (c - t) c).card : ℝ) - ρA * t|) ×ˢ 𝒰S := by
      rw [hdA, h𝒰]; exact filter_product_left (fun A =>
        0.0005 * (K + t) ≤ |((A ∩ ivl n (c - t) c).card : ℝ) - ρA * t|)
    rw [e, card_product]
    have h1 := dev_hyper (ctr n c) (ivl n (c - t) c) c (c / 2) t hC (Nat.div_le_self _ _) hc0
      (fun x hx => by rw [mem_ivl] at hx; rw [mem_ctr]; omega) (by rw [card_ivl (by omega)]; omega)
      (by omega) (hKt t) (by linarith [hKt t])
    have h2 : (𝒰S.card : ℝ) = BS := by rw [h𝒰S, card_powersetCard, hD]
    push_cast
    rw [h2]
    have h3 := mul_le_mul_of_nonneg_right h1 hBS0
    calc _ ≤ 2 * (BA : ℝ) * exp (-(K + t) / 6000000) * BS := h3
      _ = _ := by ring
  have hdSB : ∀ t ∈ Icc 1 c, ((dS t).card : ℝ) ≤ 2 * (BA * BS : ℕ) * exp (-(K + t) / 6000000) := by
    intro t ht
    have htc := mem_Icc.mp ht
    simp only [hdS]
    split_ifs with hq
    · have e : (𝒰.filter fun x => 0.0005 * (K + t) ≤
          |((x.2 ∩ ivl n c (c + q t)).card : ℝ) - ρS * (q t : ℕ)|) =
          𝒰A ×ˢ (𝒰S.filter fun S =>
            0.0005 * (K + t) ≤ |((S ∩ ivl n c (c + q t)).card : ℝ) - ρS * (q t : ℕ)|) := by
        rw [h𝒰]; exact filter_product_right (fun S =>
          0.0005 * (K + t) ≤ |((S ∩ ivl n c (c + q t)).card : ℝ) - ρS * (q t : ℕ)|)
      rw [e, card_product]
      have h1 := dev_hyper (rim n c r) (ivl n c (c + q t)) r (c / 2) (q t) hD hcr hr0
        (fun x hx => by rw [mem_ivl] at hx; rw [mem_rim]; have := hqr t; omega)
        (by rw [card_ivl (by have := hqr t; omega)]; omega) (hq1 t ht) (hKt t) (hqhi t ht hq)
      have h2 : (𝒰A.card : ℝ) = BA := by rw [h𝒰A, card_powersetCard, hC]
      push_cast
      rw [h2]
      have h3 := mul_le_mul_of_nonneg_left h1 hBA0
      calc _ ≤ (BA : ℝ) * (2 * BS * exp (-(K + t) / 6000000)) := h3
        _ = _ := by ring
    · simp only [card_empty, Nat.cast_zero]; positivity
  have hbadB : (bad.card : ℝ) ≤ (BA * BS : ℕ) / 8 := by
    have h1 : bad.card ≤ ∑ t ∈ Icc 1 c, ((dA t).card + (dS t).card) :=
      card_biUnion_le.trans (sum_le_sum fun t _ => card_union_le _ _)
    have h1' : (bad.card : ℝ) ≤ ∑ t ∈ Icc 1 c, (((dA t).card : ℝ) + ((dS t).card : ℝ)) := by
      exact_mod_cast h1
    have h2 := sum_tail_bound ((BA * BS : ℕ) : ℝ) K (by positivity) c
      (fun t => ((dA t).card : ℝ) + ((dS t).card : ℝ))
      (fun t ht => by have := hdAB t ht; have := hdSB t ht; linarith)
    have h0 : (0 : ℝ) ≤ ((BA * BS : ℕ) : ℝ) := by positivity
    nlinarith
  have hgood : ∀ x ∈ 𝒰, x ∉ bad →
      (∀ t ∈ Icc 1 c, q t < r →
        (x.1 ∩ ivl n (c - t) c).card ≤ (x.2 ∩ ivl n c (c + q t)).card) ∧
      (∀ t ∈ Icc 1 c, q t < r →
        t ≤ (x.1 ∩ ivl n (c - t) c).card + (x.2 ∩ ivl n c (c + q t)).card) := by
    intro x hx hxb
    have hdev : ∀ t ∈ Icc 1 c, q t < r →
        |((x.1 ∩ ivl n (c - t) c).card : ℝ) - ρA * t| < 0.0005 * (K + t) ∧
        |((x.2 ∩ ivl n c (c + q t)).card : ℝ) - ρS * (q t : ℕ)| < 0.0005 * (K + t) := by
      intro t ht hq
      have h1 : x ∉ dA t := fun h' => hxb (mem_biUnion.mpr ⟨t, ht, mem_union_left _ h'⟩)
      have h2 : x ∉ dS t := fun h' => hxb (mem_biUnion.mpr ⟨t, ht, mem_union_right _ h'⟩)
      simp only [hdA, hdS, hq, ↓reduceIte, mem_filter, not_and, not_le] at h1 h2
      exact ⟨h1 hx, h2 hx⟩
    have hcond : ∀ t ∈ Icc 1 c, q t < r → ρA * t + 2 * (0.0005 * (K + t)) ≤ ρS * (q t : ℕ) := by
      intro t ht hq
      have hqt := hqlo t ht hq
      have hkey : ρS * ((r : ℝ) * t / c) = ρA * t := by
        rw [hρS, hρA]; field_simp
      have := mul_le_mul_of_nonneg_left hqt hρS0
      nlinarith [hKt t]
    constructor
    · intro t ht hq
      have d := hdev t ht hq
      have := le_of_dev d.1 d.2 (hcond t ht hq)
      exact_mod_cast this
    · intro t ht hq
      have d := hdev t ht hq
      have h1 : |((t : ℝ) - (x.1 ∩ ivl n (c - t) c).card) - ρA * t| < 0.0005 * (K + t) := by
        rw [show (t : ℝ) - ((x.1 ∩ ivl n (c - t) c).card : ℝ) - ρA * t =
          -(((x.1 ∩ ivl n (c - t) c).card : ℝ) - ρA * t) by rw [hρA2]; ring, abs_neg]
        exact d.1
      have := le_of_dev h1 d.2 (hcond t ht hq)
      have : (t : ℝ) ≤ ((x.1 ∩ ivl n (c - t) c).card : ℝ) +
          ((x.2 ∩ ivl n c (c + q t)).card : ℝ) := by linarith
      exact_mod_cast this
  have hasm := count_assemble 𝒰 bad _ hgood
  have hU : (𝒰.card : ℝ) = ((BA * BS : ℕ) : ℝ) := by
    rw [h𝒰, card_product, h𝒰A, h𝒰S, card_powersetCard, card_powersetCard, hC, hD]
  rw [hU] at hasm
  have key : (7 / 8 : ℝ) * ((BA * BS : ℕ) : ℝ) ≤ ((BA * BS : ℕ) : ℝ) - bad.card := by linarith
  refine ⟨_, fun x hx => ?_, key.trans hasm⟩
  rw [mem_filter, h𝒰, mem_product, h𝒰A, h𝒰S, mem_powersetCard, mem_powersetCard] at hx
  exact ⟨hx.1.1, hx.1.2, hx.2.1, hx.2.2⟩

/-- Membership in the partner set: a center is in it iff it is not in `T`. -/
lemma mem_partner_ctr (hn : Even n) {cc r : ℕ} (hc : Even cc) (hr : Even r)
    {T : Finset (Fin n)} {x : Fin n} (hx : x.val < cc) : x ∈ partner n cc r T ↔ x ∉ T := by
  unfold partner
  rw [mem_union, mem_sdiff, mem_ctr]
  constructor
  · rintro (h | h)
    · exact h.2
    · obtain ⟨u, hu, rfl⟩ := mem_image.mp h
      have := (mem_rim.mp ((mate_mem_rim hn hc hr).mpr (mem_inter.mp hu).2)).1
      omega
  · intro h; exact Or.inl ⟨hx, h⟩

/-- Membership in the partner set: a rim vertex is in it iff its mate is in `T`. -/
lemma mem_partner_rim (hn : Even n) {cc r : ℕ} (hc : Even cc) (hr : Even r)
    {T : Finset (Fin n)} {x : Fin n} (hx : x ∈ rim n cc r) :
    x ∈ partner n cc r T ↔ mate x ∈ T := by
  unfold partner
  rw [mem_union, mem_sdiff, mem_ctr, mem_image_mate hn, mem_inter]
  have h1 := (mem_rim.mp hx).1
  have h2 := (mate_mem_rim hn hc hr).mpr hx
  constructor
  · rintro (h | h)
    · omega
    · exact h.1
  · intro h; exact Or.inr ⟨h, h2⟩

lemma partner_subset (hn : Even n) {cc r : ℕ} (hc : Even cc) (hr : Even r) (T : Finset (Fin n)) :
    partner n cc r T ⊆ ctr n (cc + r) := by
  intro x hx
  rcases mem_union.mp hx with h | h
  · rw [mem_ctr]; have := mem_ctr.mp (mem_sdiff.mp h).1; omega
  · obtain ⟨u, hu, rfl⟩ := mem_image.mp h
    have := (mate_mem_rim hn hc hr).mpr (mem_inter.mp hu).2
    rw [mem_ctr]; exact (mem_rim.mp this).2

/-- The partner map is an involution on the subsets of `[0, cc + r)`. -/
lemma partner_partner (hn : Even n) {cc r : ℕ} (hc : Even cc) (hr : Even r)
    {T : Finset (Fin n)} (hT : T ⊆ ctr n (cc + r)) : partner n cc r (partner n cc r T) = T := by
  ext x
  by_cases hx : x.val < cc
  · rw [mem_partner_ctr hn hc hr hx, mem_partner_ctr hn hc hr hx, not_not]
  · by_cases hx' : x.val < cc + r
    · have hxr : x ∈ rim n cc r := mem_rim.mpr ⟨by omega, hx'⟩
      have hmr : mate x ∈ rim n cc r := (mate_mem_rim hn hc hr).mpr hxr
      rw [mem_partner_rim hn hc hr hxr, mem_partner_rim hn hc hr hmr, mate_mate hn]
    · constructor
      · intro h; have := mem_ctr.mp (partner_subset hn hc hr _ h); omega
      · intro h; have := mem_ctr.mp (hT h); omega

/-- **Counting for two dense graphs.**  `T` uniform among the subsets of `[0, m)`,
`m = cc + r`: `T` is even and both `T` and its partner pass the dense test for at least
`2^m / 4` of them. -/
lemma dense_count (hn : Even n) {cc r L : ℕ} (K : ℝ) (hK : 0 < K) (p : ℕ → ℕ) (hc : Even cc)
    (hr : Even r) (hmn : cc + r ≤ n) (hm0 : 0 < cc + r)
    (hpc : ∀ t ∈ Icc 1 (cc + r - L), p t ≤ cc + r)
    (hplo : ∀ t ∈ Icc 1 (cc + r - L), (t : ℝ) + (K + t) / 200 ≤ p t)
    (hphi : ∀ t ∈ Icc 1 (cc + r - L), (p t : ℝ) ≤ 3 * (K + t))
    (htail : 6000001 * exp (-K / 6000000) ≤ 1 / 64) :
    ∃ F : Finset (Finset (Fin n)), (∀ T ∈ F, T ⊆ ctr n (cc + r) ∧ Even T.card ∧
      (∀ t ∈ Icc 1 (cc + r - L),
        (T ∩ ivl n (cc + r - t) (cc + r)).card ≤ (T ∩ ctr n (p t)).card) ∧
      (∀ t ∈ Icc 1 (cc + r - L),
        (partner n cc r T ∩ ivl n (cc + r - t) (cc + r)).card ≤
          (partner n cc r T ∩ ctr n (p t)).card)) ∧
      (2 : ℝ) ^ (cc + r) / 4 ≤ F.card := by
  classical
  set m := cc + r with hm
  set M := ctr n m with hMdef
  have hM : M.card = m := card_ctr' hmn
  have hKt : ∀ t : ℕ, 0 < K + t := fun t => by positivity
  have h2m : (0 : ℝ) ≤ 2 ^ m := by positivity
  set dev : Finset (Fin n) → ℕ → ℕ → Finset (Finset (Fin n)) := fun P l t =>
    M.powerset.filter fun T => 0.0005 * (K + t) ≤ |((T ∩ P).card : ℝ) - l / 2| with hdev
  set devP : Finset (Fin n) → ℕ → ℕ → Finset (Finset (Fin n)) := fun P l t =>
    M.powerset.filter fun T => 0.0005 * (K + t) ≤ |((partner n cc r T ∩ P).card : ℝ) - l / 2|
    with hdevP
  have hdevB : ∀ (P : Finset (Fin n)) (l t : ℕ), P ⊆ M → P.card = l → 0 < l →
      (l : ℝ) ≤ 3 * (K + t) → ((dev P l t).card : ℝ) ≤ 2 * 2 ^ m * exp (-(K + t) / 6000000) := by
    intro P l t hP hl hl0 hlt
    have := dev_unif M P l hP hl hl0 (hKt t) hlt
    rw [hM] at this; exact this
  have hdevPeq : ∀ (P : Finset (Fin n)) (l t : ℕ), (devP P l t).card = (dev P l t).card := by
    intro P l t
    refine card_nbij' (partner n cc r) (partner n cc r) ?_ ?_ ?_ ?_
    · intro T hT
      rw [mem_coe, hdevP, mem_filter, mem_powerset] at hT
      rw [mem_coe, hdev, mem_filter, mem_powerset]
      exact ⟨partner_subset hn hc hr T, hT.2⟩
    · intro T hT
      rw [mem_coe, hdev, mem_filter, mem_powerset] at hT
      rw [mem_coe, hdevP, mem_filter, mem_powerset, partner_partner hn hc hr hT.1]
      exact ⟨partner_subset hn hc hr T, hT.2⟩
    · intro T hT
      rw [mem_coe, hdevP, mem_filter, mem_powerset] at hT
      exact partner_partner hn hc hr hT.1
    · intro T hT
      rw [mem_coe, hdev, mem_filter, mem_powerset] at hT
      exact partner_partner hn hc hr hT.1
  set b : ℕ → Finset (Finset (Fin n)) := fun t =>
    (dev (ivl n (m - t) m) t t ∪ dev (ctr n (p t)) (p t) t) ∪
    (devP (ivl n (m - t) m) t t ∪ devP (ctr n (p t)) (p t) t) with hb
  set bad := (Icc 1 (m - L)).biUnion b with hbad
  have hbB : ∀ t ∈ Icc 1 (m - L), ((b t).card : ℝ) ≤ 4 * (2 * 2 ^ m) * exp (-(K + t) / 6000000) := by
    intro t ht
    have htc := mem_Icc.mp ht
    have hpt := hpc t ht
    have hpt1 : 1 ≤ p t := by
      have := hplo t ht
      have : (1 : ℝ) ≤ p t := by
        have : (1 : ℝ) ≤ t := by exact_mod_cast htc.1
        linarith [hKt t]
      exact_mod_cast this
    have h1 := hdevB (ivl n (m - t) m) t t (fun x hx => by rw [mem_ivl] at hx; rw [mem_ctr]; omega)
        (by rw [card_ivl (by omega)]; omega) (by omega) (by linarith [hKt t])
    have h2 := hdevB (ctr n (p t)) (p t) t (fun x hx => by rw [mem_ctr] at hx ⊢; omega)
        (card_ctr' (by omega)) (by omega) (hphi t ht)
    have e1 := hdevPeq (ivl n (m - t) m) t t
    have e2 := hdevPeq (ctr n (p t)) (p t) t
    have hu := (card_union_le _ _).trans (add_le_add (card_union_le
      (dev (ivl n (m - t) m) t t) (dev (ctr n (p t)) (p t) t))
      (card_union_le (devP (ivl n (m - t) m) t t) (devP (ctr n (p t)) (p t) t)))
    rw [e1, e2] at hu
    have hu' : ((b t).card : ℝ) ≤ 2 * (((dev (ivl n (m - t) m) t t).card : ℝ) +
        ((dev (ctr n (p t)) (p t) t).card : ℝ)) := by
      have : (b t).card ≤ 2 * ((dev (ivl n (m - t) m) t t).card +
          (dev (ctr n (p t)) (p t) t).card) := by simp only [hb]; omega
      exact_mod_cast this
    linarith
  have hbadB : (bad.card : ℝ) ≤ 2 ^ m / 8 := by
    have h1 : (bad.card : ℝ) ≤ ∑ t ∈ Icc 1 (m - L), ((b t).card : ℝ) := by
      exact_mod_cast card_biUnion_le
    have h2 := sum_tail_bound (2 * 2 ^ m) K (by positivity) (m - L) _ hbB
    nlinarith
  set 𝒰 := M.powerset.filter fun T => Even T.card with h𝒰
  have hU : 2 * 𝒰.card = 2 ^ m := by
    obtain ⟨v₀, hv₀⟩ : M.Nonempty := card_pos.mp (by omega)
    rw [h𝒰, card_even_powerset M hv₀, hM]
  have hU' : (𝒰.card : ℝ) = 2 ^ m / 2 := by
    have : ((2 * 𝒰.card : ℕ) : ℝ) = ((2 ^ m : ℕ) : ℝ) := by rw [hU]
    push_cast at this; linarith
  have hgood : ∀ T ∈ 𝒰, T ∉ bad →
      (∀ t ∈ Icc 1 (m - L), (T ∩ ivl n (m - t) m).card ≤ (T ∩ ctr n (p t)).card) ∧
      (∀ t ∈ Icc 1 (m - L),
        (partner n cc r T ∩ ivl n (m - t) m).card ≤ (partner n cc r T ∩ ctr n (p t)).card) := by
    intro T hT hTb
    have hTM : T ∈ M.powerset := (mem_filter.mp hT).1
    have hcond : ∀ t ∈ Icc 1 (m - L), (t : ℝ) / 2 + 2 * (0.0005 * (K + t)) ≤ (p t : ℝ) / 2 := by
      intro t ht; have := hplo t ht; nlinarith [hKt t]
    constructor
    · intro t ht
      have d1 : T ∉ dev (ivl n (m - t) m) t t := fun h' => hTb (mem_biUnion.mpr
        ⟨t, ht, mem_union_left _ (mem_union_left _ h')⟩)
      have d2 : T ∉ dev (ctr n (p t)) (p t) t := fun h' => hTb (mem_biUnion.mpr
        ⟨t, ht, mem_union_left _ (mem_union_right _ h')⟩)
      simp only [hdev, mem_filter, not_and, not_le] at d1 d2
      have := le_of_dev (d1 hTM) (d2 hTM) (hcond t ht)
      exact_mod_cast this
    · intro t ht
      have d1 : T ∉ devP (ivl n (m - t) m) t t := fun h' => hTb (mem_biUnion.mpr
        ⟨t, ht, mem_union_right _ (mem_union_left _ h')⟩)
      have d2 : T ∉ devP (ctr n (p t)) (p t) t := fun h' => hTb (mem_biUnion.mpr
        ⟨t, ht, mem_union_right _ (mem_union_right _ h')⟩)
      simp only [hdevP, mem_filter, not_and, not_le] at d1 d2
      have := le_of_dev (d1 hTM) (d2 hTM) (hcond t ht)
      exact_mod_cast this
  have hasm := count_assemble 𝒰 bad _ hgood
  rw [hU'] at hasm
  have key : (2 : ℝ) ^ m / 4 ≤ 2 ^ m / 2 - bad.card := by linarith
  refine ⟨_, fun T hT => ?_, key.trans hasm⟩
  rw [mem_filter, h𝒰, mem_filter, mem_powerset] at hT
  exact ⟨hT.1.1, hT.1.2, hT.2.1, hT.2.2⟩

end Counting

/-! ### Parameters of the tests and numerical facts -/

section Params

open Real

/-- The rim prefix length `q_t` of the sparse test: even, at most `r`, and (when below `r`)
at least `(r/c) t + 0.005 (K₀ + t) + 1`. -/
def qs (c r K0 t : ℕ) : ℕ := min r (2 * ((r * t / c + (K0 + t) / 200) / 2 + 2))

/-- The prefix length `p_t ≥ t + 0.005 (K₀ + t)` of the dense test. -/
def pd (K0 t : ℕ) : ℕ := t + (K0 + t) / 200 + 1

lemma qs_le (c r K0 t : ℕ) : qs c r K0 t ≤ r := min_le_left _ _

lemma qs_even {c r K0 t : ℕ} (hr : Even r) : Even (qs c r K0 t) := by
  unfold qs
  rcases min_choice r (2 * ((r * t / c + (K0 + t) / 200) / 2 + 2)) with h | h <;> rw [h]
  · exact hr
  · exact even_two_mul _

lemma qs_pos {c r K0 t : ℕ} (hr : 1 ≤ r) : 1 ≤ qs c r K0 t :=
  le_min hr (by generalize (r * t / c + (K0 + t) / 200) / 2 = y; omega)

lemma qs_lower {c r K0 t : ℕ} (hc : 0 < c) (h : qs c r K0 t < r) :
    (r : ℝ) * t / c + ((K0 : ℝ) + t) / 200 ≤ qs c r K0 t := by
  have hq : qs c r K0 t = 2 * ((r * t / c + (K0 + t) / 200) / 2 + 2) := by
    unfold qs at h ⊢
    rcases min_lt_iff.mp h with h' | h'
    · omega
    · exact min_eq_right h'.le
  have h3 : r * t / c + (K0 + t) / 200 + 3 ≤ qs c r K0 t := by
    rw [hq]; generalize r * t / c + (K0 + t) / 200 = y; omega
  have h3' : (((r * t / c : ℕ) : ℝ) + (((K0 + t) / 200 : ℕ) : ℝ)) + 3 ≤ qs c r K0 t := by
    exact_mod_cast h3
  have h1 := nat_div_ge (r * t) c hc
  have h2 := nat_div_ge (K0 + t) 200 (by norm_num)
  push_cast at h1 h2
  linarith

lemma qs_upper (c r K0 t : ℕ) :
    (qs c r K0 t : ℝ) ≤ (r : ℝ) * t / c + ((K0 : ℝ) + t) / 200 + 4 := by
  have h3 : qs c r K0 t ≤ r * t / c + (K0 + t) / 200 + 4 := by
    unfold qs; refine (min_le_right _ _).trans ?_
    generalize r * t / c + (K0 + t) / 200 = y; omega
  have h3' : (qs c r K0 t : ℝ) ≤ (((r * t / c : ℕ) : ℝ) + (((K0 + t) / 200 : ℕ) : ℝ)) + 4 := by
    exact_mod_cast h3
  have h1 : (((r * t / c : ℕ) : ℝ)) ≤ ((r * t : ℕ) : ℝ) / (c : ℕ) := Nat.cast_div_le
  have h2 : ((((K0 + t) / 200 : ℕ) : ℝ)) ≤ ((K0 + t : ℕ) : ℝ) / ((200 : ℕ) : ℝ) := Nat.cast_div_le
  push_cast at h1 h2
  linarith

lemma pd_lower (K0 t : ℕ) : (t : ℝ) + ((K0 : ℝ) + t) / 200 ≤ pd K0 t := by
  have h2 := nat_div_ge (K0 + t) 200 (by norm_num)
  push_cast at h2
  unfold pd; push_cast; linarith

lemma pd_upper (K0 t : ℕ) : (pd K0 t : ℝ) ≤ t + ((K0 : ℝ) + t) / 200 + 1 := by
  have h2 : ((((K0 + t) / 200 : ℕ) : ℝ)) ≤ ((K0 + t : ℕ) : ℝ) / ((200 : ℕ) : ℝ) := Nat.cast_div_le
  push_cast at h2
  unfold pd; push_cast; linarith

/-- Brackets for the strip parameters `(a, b)`. -/
lemma ab_facts {a b : ℝ}
    (hab : (a = a0 ∧ b = b0) ∨ (a = astar ∧ b = bstar) ∨ (a = a0 ∧ b = 0.74)) :
    0.2763 < a ∧ a < 0.293 ∧ 0.707 < b ∧ b ≤ 0.74 ∧ b - a ≤ 1.62 * a := by
  have h1 := a0_bounds; have h2 := astar_bounds
  have h3 := b0_gt; have h4 := b0_lt; have h5 := bstar_gt; have h6 := bstar_lt
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- In the mixed cases the tested prefixes of the dense test lie inside the centers: the
leading coefficient `a - 1.005 (b - 0.46)` is at least `0.0112` (paper: `> 0.0114`). -/
lemma mixed_gap {a b : ℝ} (hab : (a = a0 ∧ b = b0) ∨ (a = astar ∧ b = bstar)) :
    b ≤ 0.7237 ∧ 0.0112 ≤ a - 1.005 * (b - 0.46) := by
  have h1 := a0_bounds; have h2 := astar_bounds
  have h3 := b0_gt; have h4 := b0_lt; have h5 := bstar_gt; have h6 := bstar_lt
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> constructor <;> linarith [h1.1, h2.1]

/-- The strip inequality of the sparse test: the right end of the strip of center `c - t`
exceeds `c + q_t` (paper: by `(1 + s + 0.005) K₀ + 0.003 t - s - 1.01 > 0`; here with the
slack `4` of our integer `q_t`). -/
lemma sparse_adj_real {a b s N c r t X K : ℝ} (hsa : s * a = b - a) (hs0 : 0 ≤ s)
    (hc : c ≤ a * N - K) (hr : r ≤ (s + 0.002) * c) (hc0 : 0 < c) (ht0 : 0 ≤ t)
    (hK : 1000 ≤ K) (hX : X ≤ c + r * t / c + (K + t) / 200 + 4) :
    X ≤ b * N - s * (c - t + 1) + 0.01 * (a * N - (c - t + 1)) := by
  have h1 : r * t / c ≤ (s + 0.002) * t := by
    rw [div_le_iff₀ hc0]; nlinarith [mul_le_mul_of_nonneg_right hr ht0]
  have h2 : s * c ≤ s * (a * N - K) := mul_le_mul_of_nonneg_left hc hs0
  have h3 : s * (a * N) = (b - a) * N := by rw [← mul_assoc, hsa]
  have h4 : 0 ≤ s * (K - 1) := mul_nonneg hs0 (by linarith)
  nlinarith

/-- The center clique of a sparse graph lies below the strip. -/
lemma sparse_clique_real {a b s N c i j K : ℝ} (hsa : s * a = b - a) (hs0 : 0 ≤ s)
    (hc : c ≤ a * N - K) (hK : 0 ≤ K) (hi : i ≤ c) (hj : j ≤ c) :
    j ≤ b * N - s * i + 0.01 * (a * N - i) := by
  have h2 : s * i ≤ s * (a * N) := mul_le_mul_of_nonneg_left (by linarith) hs0
  have h3 : s * (a * N) = (b - a) * N := by rw [← mul_assoc, hsa]
  nlinarith

/-- The strip inequality of the dense test: `b n - 0.99 p_t - 100 - (m - t + 1) > 0`. -/
lemma dense_adj_real {N b m t X K : ℝ} (hm : m + K ≤ b * N) (hK : 25000 ≤ K) (ht : 0 ≤ t)
    (hX : X ≤ t + (K + t) / 200 + 1) : m - t + 1 ≤ b * N - 0.99 * X - 100 := by
  nlinarith

end Params

/-! ### The three counting bounds -/

section Main

open Real

universe u

/-- `T` is recovered from its index `(C \ T, σ(T ∩ D))`. -/
lemma mixed_recover {n c r : ℕ} (hn : Even n) {T : Finset (Fin n)} (hT : T ⊆ ctr n (c + r)) :
    (ctr n c \ (ctr n c \ T)) ∪ ((T ∩ rim n c r).image mate).image mate = T := by
  rw [image_mate_image_mate hn, sdiff_sdiff_right_self]
  ext x
  simp only [mem_union, mem_inter, mem_rim, mem_ctr]
  constructor
  · rintro (⟨_, h⟩ | ⟨h, _⟩) <;> exact h
  · intro h
    have := mem_ctr.mp (hT h)
    by_cases hx : x.val < c
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨h, by omega, this⟩

/-- **Mixed pair** (sparse first, dense second): `R ≥ (3/4) binom(m, c)`, eq. (pfcount). -/
theorem mixedBound_holds : MixedBound.{u} := by
  refine ⟨10 ^ 9, 10 ^ 13, ?_⟩
  intro a b hab n hn0 hn K _ G₁ G₂ w hsh₁ hsh₂ hs₁ hd₂ hcard₁ hcard₂ hcut
  classical
  have hab3 : (a = a0 ∧ b = b0) ∨ (a = astar ∧ b = bstar) ∨ (a = a0 ∧ b = 0.74) := by
    rcases hab with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  obtain ⟨ha1, ha2, hb1, hb2, hba⟩ := ab_facts hab3
  obtain ⟨hb3, hgap⟩ := mixed_gap hab
  have hbb : b = 0.70 ∨ b = b0 ∨ b = bstar := by
    rcases hab with ⟨_, h⟩ | ⟨_, h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hN0 : (10 : ℝ) ^ 13 ≤ (n : ℝ) := by exact_mod_cast hn0
  have hNpos : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have haN : 0.2763 * (n : ℝ) ≤ a * n := mul_le_mul_of_nonneg_right ha1.le hNpos
  have hbN : b * (n : ℝ) ≤ 0.7237 * n := mul_le_mul_of_nonneg_right hb3 hNpos
  have hgN : 0.0112 * (n : ℝ) ≤ (a - 1.005 * (b - 0.46)) * n :=
    mul_le_mul_of_nonneg_right hgap hNpos
  have hcF : (cntC a (10 ^ 9) n : ℝ) ≤ a * n - 10 ^ 9 ∧
      a * n - 10 ^ 9 - 2 < (cntC a (10 ^ 9) n : ℝ) := by
    have h0 : 0 ≤ a * (n : ℝ) - ((10 ^ 9 : ℕ) : ℝ) := by push_cast; linarith
    have h1 := two_floor_le h0
    have h2 := two_floor_gt (a * (n : ℝ) - ((10 ^ 9 : ℕ) : ℝ))
    unfold cntC; push_cast at h1 h2 ⊢; constructor <;> linarith
  have hrF : (cntR a b n : ℝ) ≤ (b - a) * n ∧ (b - a) * n - 2 < (cntR a b n : ℝ) := by
    have h0 : 0 ≤ (b - a) * (n : ℝ) := mul_nonneg (by linarith) hNpos
    have h1 := two_floor_le h0
    have h2 := two_floor_gt ((b - a) * (n : ℝ))
    unfold cntR; push_cast at h1 h2 ⊢; constructor <;> linarith
  have hce : Even (cntC a (10 ^ 9) n) := even_two_mul _
  have hre : Even (cntR a b n) := even_two_mul _
  set c := cntC a (10 ^ 9) n with hcdef
  set r := cntR a b n with hrdef
  set L := pfL n with hL
  have haN2 : a * (n : ℝ) ≤ 0.293 * n := mul_le_mul_of_nonneg_right ha2.le hNpos
  have hbaN2 : 0.414 * (n : ℝ) ≤ (b - a) * n := mul_le_mul_of_nonneg_right (by linarith) hNpos
  have hc0 : 0 < c := by
    have : (0 : ℝ) < c := by linarith [hcF.2]
    exact_mod_cast this
  have hr1 : 1 ≤ r := by
    have : (1 : ℝ) ≤ r := by linarith [hrF.2]
    exact_mod_cast this
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc0
  have hmnR : (c : ℝ) + r ≤ b * n - 10 ^ 9 := by linarith [hcF.1, hrF.1]
  have hmn : c + r ≤ n := by
    have : (c : ℝ) + r ≤ n := by linarith
    exact_mod_cast this
  have htl : Even (n - (c + r)) := (Nat.even_sub hmn).mpr (iff_of_true hn (hce.add hre))
  have hLF := pfL_gt n
  have hcL : c ≤ L := by
    have : (c : ℝ) ≤ L := by linarith [hcF.1]
    exact_mod_cast this
  set s := (b - a) / a with hs
  have ha0 : 0 < a := by linarith
  have hsa : s * a = b - a := by rw [hs]; field_simp
  have hs0 : 0 ≤ s := div_nonneg (by linarith) ha0.le
  have hs1 : s ≤ 1.62 := by rw [hs, div_le_iff₀ ha0]; linarith
  have hrc : (r : ℝ) ≤ (s + 0.002) * c := by
    have h1 := mul_le_mul_of_nonneg_left hcF.2.le (show 0 ≤ s + 0.002 by linarith)
    have h3 : s * (a * n) = (b - a) * n := by rw [← mul_assoc, hsa]
    linarith [hrF.1]
  have hcm : 0.2 * ((c : ℝ) + r) ≤ c := by linarith [hcF.2]
  have hK9 : ((10 ^ 9 : ℕ) : ℝ) = 10 ^ 9 := by norm_num
  set q : ℕ → ℕ := fun t => qs c r (10 ^ 9) t with hq
  set p : ℕ → ℕ := fun t => pd (10 ^ 9) t with hp
  have hqup : ∀ t : ℕ, (q t : ℝ) ≤ r * t / c + ((10 : ℝ) ^ 9 + t) / 200 + 4 := fun t => by
    have := qs_upper c r (10 ^ 9) t; rw [hK9] at this; exact this
  have hqlo : ∀ t ∈ Icc 1 c, q t < r → (r : ℝ) * t / c + ((10 : ℝ) ^ 9 + t) / 200 ≤ q t := by
    intro t _ h; have := qs_lower hc0 h; rw [hK9] at this; exact this
  have hrt : ∀ t : ℕ, (r : ℝ) * t / c ≤ (s + 0.002) * t := fun t => by
    rw [div_le_iff₀ hcR]
    nlinarith [mul_le_mul_of_nonneg_right hrc (Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
  have hqhi : ∀ t ∈ Icc 1 c, q t < r → (q t : ℝ) ≤ 3 * ((10 : ℝ) ^ 9 + t) := by
    intro t _ _
    have h1 := hqup t; have h2 := hrt t
    have h3 := mul_le_mul_of_nonneg_right hs1 (Nat.cast_nonneg t : (0 : ℝ) ≤ t)
    linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
  have hpup : ∀ t : ℕ, (p t : ℝ) ≤ t + ((10 : ℝ) ^ 9 + t) / 200 + 1 := fun t => by
    have := pd_upper (10 ^ 9) t; rw [hK9] at this; exact this
  have hplo : ∀ t ∈ Icc 1 (c + r - L), (t : ℝ) + ((10 : ℝ) ^ 9 + t) / 200 ≤ p t := by
    intro t _; have := pd_lower (10 ^ 9) t; rw [hK9] at this; exact this
  have hphi : ∀ t ∈ Icc 1 (c + r - L), (p t : ℝ) ≤ 3 * ((10 : ℝ) ^ 9 + t) := by
    intro t _; have := hpup t; linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
  have hpc : ∀ t ∈ Icc 1 (c + r - L), p t ≤ c := by
    intro t ht
    have htc := mem_Icc.mp ht
    have htL : (t : ℝ) + L ≤ c + r := by exact_mod_cast (show t + L ≤ c + r by omega)
    have h1 := hpup t
    have : (p t : ℝ) ≤ c := by linarith [hcF.2]
    exact_mod_cast this
  -- adjacency in the sparse graph `G₁`
  have hcl₁ : ∀ x y : Fin n, x.val < c → y.val < c → x ≠ y → Adj G₁ x y := by
    have key : ∀ u v : Fin n, u < v → u.val < c → v.val < c → Adj G₁ u v := by
      intro u v huv hu hv
      have hu' : ((u : ℕ) : ℝ) + 1 ≤ c := by exact_mod_cast Nat.succ_le_of_lt hu
      have hv' : ((v : ℕ) : ℝ) + 1 ≤ c := by exact_mod_cast Nat.succ_le_of_lt hv
      refine adj_of_lt huv (strips_a hab3 hsh₁ hs₁ hcard₁ huv (by linarith [hcF.1]) ?_)
      exact sparse_clique_real hsa hs0 hcF.1 (by norm_num) hu' hv'
    intro x y hx hy hxy
    rcases lt_or_gt_of_ne hxy with h | h
    · exact key x y h hx hy
    · exact (key y x h hy hx).symm
  have hadj₁ : ∀ v x : Fin n, v.val < c → c ≤ x.val → x.val < c + q (c - v.val) →
      Adj G₁ v x := by
    intro v x hv hx hxq
    have hvx : v < x := by rw [Fin.lt_def]; omega
    have hv' : ((v : ℕ) : ℝ) + 1 ≤ c := by exact_mod_cast Nat.succ_le_of_lt hv
    refine adj_of_lt hvx (strips_a hab3 hsh₁ hs₁ hcard₁ hvx (by linarith [hcF.1]) ?_)
    have hvt : ((v : ℕ) : ℝ) = c - ((c - v.val : ℕ) : ℝ) := by
      rw [Nat.cast_sub hv.le]; ring
    have hX : ((x : ℕ) : ℝ) + 1 ≤ c + r * ((c - v.val : ℕ) : ℝ) / c +
        ((10 : ℝ) ^ 9 + ((c - v.val : ℕ) : ℝ)) / 200 + 4 := by
      have h1 : ((x : ℕ) : ℝ) + 1 ≤ c + (q (c - v.val) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hxq
      have h2 := hqup (c - v.val)
      linarith
    have := sparse_adj_real hsa hs0 hcF.1 hrc hcR (Nat.cast_nonneg _) (by norm_num) hX
    rw [hvt]; exact this
  -- adjacency in the dense graph `G₂`
  have hcl₂ : ∀ x y : Fin n, x.val < L → y.val < L → x ≠ y → Adj G₂ x y := by
    have key : ∀ u v : Fin n, u < v → v.val < L → Adj G₂ u v :=
      fun u v huv hv => adj_of_lt huv (hd₂ ⟨(u, v), huv⟩ hv)
    intro x y hx hy hxy
    rcases lt_or_gt_of_ne hxy with h | h
    · exact key x y h hy
    · exact (key y x h hx).symm
  have hadj₂ : ∀ v x : Fin n, L ≤ v.val → v.val < c + r → x.val < p (c + r - v.val) →
      Adj G₂ v x := by
    intro v x hv hvm hx
    have ht : c + r - v.val ∈ Icc 1 (c + r - L) := mem_Icc.mpr ⟨by omega, by omega⟩
    have hpt := hpc _ ht
    have hxv : x < v := by rw [Fin.lt_def]; omega
    refine (adj_of_lt hxv (strips_b hbb hsh₂ hd₂ hcard₂ hxv ?_)).symm
    have hvt : ((v : ℕ) : ℝ) = ((c + r : ℕ) : ℝ) - ((c + r - v.val : ℕ) : ℝ) := by
      rw [Nat.cast_sub hvm.le]; ring
    have hX : ((x : ℕ) : ℝ) + 1 ≤ ((c + r - v.val : ℕ) : ℝ) +
        ((10 : ℝ) ^ 9 + ((c + r - v.val : ℕ) : ℝ)) / 200 + 1 := by
      have h1 : ((x : ℕ) : ℝ) + 1 ≤ (p (c + r - v.val) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hx
      linarith [hpup (c + r - v.val)]
    have hm' : ((c + r : ℕ) : ℝ) + 10 ^ 9 ≤ b * n := by push_cast; linarith
    have := dense_adj_real hm' (by norm_num) (Nat.cast_nonneg _) hX
    rw [hvt]; exact this
  -- counting
  obtain ⟨F, hF, hFcard⟩ := mixed_count (n := n) (L := L) ((10 : ℝ) ^ 9) (by norm_num) q p hc0
    hmn hcm (fun t _ => qs_pos hr1) hqlo hqhi hpc hplo hphi tail_small
  set 𝒜 := F.image fun T => (ctr n c \ T, (T ∩ rim n c r).image mate) with h𝒜
  have hinj : Set.InjOn (fun T => (ctr n c \ T, (T ∩ rim n c r).image mate)) F := by
    intro T₁ h₁ T₂ h₂ heq
    simp only [Prod.mk.injEq] at heq
    rw [← mixed_recover hn (hF T₁ h₁).1, ← mixed_recover hn (hF T₂ h₂).1, heq.1, heq.2]
  have h𝒜card : 𝒜.card = F.card := card_image_of_injOn hinj
  have hadm : ∀ x ∈ 𝒜, Admissible G₁ G₂ c r x.1 x.2 := by
    intro x hx
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hx
    obtain ⟨hTM, hTc, hts, htd⟩ := hF T hT
    exact mixed_admissible hn hce hre hmn q p (fun t => qs_even hre) (fun t => qs_le _ _ _ _)
      hpc hcL hcl₁ hadj₁ hcl₂ hadj₂ hTM hTc hts htd
  have hw := card_le_of_admissible hce hre hmn htl 𝒜 hadm hcut
  have hw' : (F.card : ℝ) ≤ w := by rw [← h𝒜card]; exact_mod_cast hw
  have hB0 : (0 : ℝ) ≤ ((c + r).choose c : ℕ) := Nat.cast_nonneg _
  linarith

/-- **Two sparse graphs**: `R ≥ (3/4) binom(c, c/2) binom(r, c/2)`, eq. (pfcount). -/
theorem sparseBound_holds : SparseBound.{u} := by
  refine ⟨10 ^ 9, 10 ^ 13, ?_⟩
  intro n hn0 hn K _ G₁ G₂ w hsh₁ hsh₂ hs₁ hs₂ hcard₁ hcard₂ hcut
  classical
  have ha3 : 0.2928 < a0 := a0_bounds.1
  generalize ha : a0 = a at *
  generalize hb : (0.74 : ℝ) = b at *
  have hab3 : (a = a0 ∧ b = b0) ∨ (a = astar ∧ b = bstar) ∨ (a = a0 ∧ b = 0.74) :=
    Or.inr (Or.inr ⟨ha.symm, hb.symm⟩)
  obtain ⟨ha1, ha2, hb1, hb2, hba⟩ := ab_facts hab3
  have hb' : b = 0.74 := hb.symm
  have hN0 : (10 : ℝ) ^ 13 ≤ (n : ℝ) := by exact_mod_cast hn0
  have hNpos : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have haN : 0.2763 * (n : ℝ) ≤ a * n := mul_le_mul_of_nonneg_right ha1.le hNpos
  have haN2 : a * (n : ℝ) ≤ 0.293 * n := mul_le_mul_of_nonneg_right ha2.le hNpos
  have hbN : b * (n : ℝ) = 0.74 * n := by rw [hb']
  have hcF : (cntC a (10 ^ 9) n : ℝ) ≤ a * n - 10 ^ 9 ∧
      a * n - 10 ^ 9 - 2 < (cntC a (10 ^ 9) n : ℝ) := by
    have h0 : 0 ≤ a * (n : ℝ) - ((10 ^ 9 : ℕ) : ℝ) := by push_cast; linarith
    have h1 := two_floor_le h0
    have h2 := two_floor_gt (a * (n : ℝ) - ((10 ^ 9 : ℕ) : ℝ))
    unfold cntC; push_cast at h1 h2 ⊢; constructor <;> linarith
  have hrF : (cntR a b n : ℝ) ≤ (b - a) * n ∧ (b - a) * n - 2 < (cntR a b n : ℝ) := by
    have h0 : 0 ≤ (b - a) * (n : ℝ) := mul_nonneg (by linarith) hNpos
    have h1 := two_floor_le h0
    have h2 := two_floor_gt ((b - a) * (n : ℝ))
    unfold cntR; push_cast at h1 h2 ⊢; constructor <;> linarith
  have hce : Even (cntC a (10 ^ 9) n) := even_two_mul _
  have hre : Even (cntR a b n) := even_two_mul _
  set c := cntC a (10 ^ 9) n with hcdef
  set r := cntR a b n with hrdef
  have hbaN2 : 0.447 * (n : ℝ) ≤ (b - a) * n := mul_le_mul_of_nonneg_right (by linarith) hNpos
  have hc0 : 0 < c := by
    have : (0 : ℝ) < c := by linarith [hcF.2]
    exact_mod_cast this
  have hr1 : 1 ≤ r := by
    have : (1 : ℝ) ≤ r := by linarith [hrF.2]
    exact_mod_cast this
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc0
  have hmn : c + r ≤ n := by
    have : (c : ℝ) + r ≤ n := by linarith [hcF.1, hrF.1]
    exact_mod_cast this
  have htl : Even (n - (c + r)) := (Nat.even_sub hmn).mpr (iff_of_true hn (hce.add hre))
  have hcr : c / 2 ≤ r := by
    have : (c : ℝ) ≤ 2 * r := by linarith [hcF.1, hrF.2]
    have : c ≤ 2 * r := by exact_mod_cast this
    omega
  set s := (b - a) / a with hs
  have ha0 : 0 < a := by linarith
  have hsa : s * a = b - a := by rw [hs]; field_simp
  have hs0 : 0 ≤ s := div_nonneg (by linarith) ha0.le
  have hs1 : s ≤ 1.53 := by rw [hs, div_le_iff₀ ha0]; linarith
  have hrc : (r : ℝ) ≤ (s + 0.002) * c := by
    have h1 := mul_le_mul_of_nonneg_left hcF.2.le (show 0 ≤ s + 0.002 by linarith)
    have h3 : s * (a * n) = (b - a) * n := by rw [← mul_assoc, hsa]
    linarith [hrF.1]
  have hrc' : 0.4 * (r : ℝ) ≤ c := by
    have := mul_le_mul_of_nonneg_right hs1 hcR.le
    linarith
  have hK9 : ((10 ^ 9 : ℕ) : ℝ) = 10 ^ 9 := by norm_num
  set q : ℕ → ℕ := fun t => qs c r (10 ^ 9) t with hq
  have hqup : ∀ t : ℕ, (q t : ℝ) ≤ r * t / c + ((10 : ℝ) ^ 9 + t) / 200 + 4 := fun t => by
    have := qs_upper c r (10 ^ 9) t; rw [hK9] at this; exact this
  have hqlo : ∀ t ∈ Icc 1 c, q t < r → (r : ℝ) * t / c + ((10 : ℝ) ^ 9 + t) / 200 ≤ q t := by
    intro t _ h; have := qs_lower hc0 h; rw [hK9] at this; exact this
  have hrt : ∀ t : ℕ, (r : ℝ) * t / c ≤ (s + 0.002) * t := fun t => by
    rw [div_le_iff₀ hcR]
    nlinarith [mul_le_mul_of_nonneg_right hrc (Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
  have hqhi : ∀ t ∈ Icc 1 c, q t < r → (q t : ℝ) ≤ 3 * ((10 : ℝ) ^ 9 + t) := by
    intro t _ _
    have h1 := hqup t; have h2 := hrt t
    have h3 := mul_le_mul_of_nonneg_right hs1 (Nat.cast_nonneg t : (0 : ℝ) ≤ t)
    linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
  -- adjacency in a sparse graph
  have hsp : ∀ G : Finset (Edge n), IsShiftedE G → ¬ IsDenseE G →
      (2 * a - a ^ 2) * pfNr n - 1 ≤ G.card →
      (∀ x y : Fin n, x.val < c → y.val < c → x ≠ y → Adj G x y) ∧
      (∀ v x : Fin n, v.val < c → c ≤ x.val → x.val < c + q (c - v.val) → Adj G v x) := by
    intro G hshG hsG hcardG
    constructor
    · have key : ∀ u v : Fin n, u < v → u.val < c → v.val < c → Adj G u v := by
        intro u v huv hu hv
        have hu' : ((u : ℕ) : ℝ) + 1 ≤ c := by exact_mod_cast Nat.succ_le_of_lt hu
        have hv' : ((v : ℕ) : ℝ) + 1 ≤ c := by exact_mod_cast Nat.succ_le_of_lt hv
        refine adj_of_lt huv (strips_a hab3 hshG hsG hcardG huv (by linarith [hcF.1]) ?_)
        exact sparse_clique_real hsa hs0 hcF.1 (by norm_num) hu' hv'
      intro x y hx hy hxy
      rcases lt_or_gt_of_ne hxy with h | h
      · exact key x y h hx hy
      · exact (key y x h hy hx).symm
    · intro v x hv hx hxq
      have hvx : v < x := by rw [Fin.lt_def]; omega
      have hv' : ((v : ℕ) : ℝ) + 1 ≤ c := by exact_mod_cast Nat.succ_le_of_lt hv
      refine adj_of_lt hvx (strips_a hab3 hshG hsG hcardG hvx (by linarith [hcF.1]) ?_)
      have hvt : ((v : ℕ) : ℝ) = c - ((c - v.val : ℕ) : ℝ) := by
        rw [Nat.cast_sub hv.le]; ring
      have hX : ((x : ℕ) : ℝ) + 1 ≤ c + r * ((c - v.val : ℕ) : ℝ) / c +
          ((10 : ℝ) ^ 9 + ((c - v.val : ℕ) : ℝ)) / 200 + 4 := by
        have h1 : ((x : ℕ) : ℝ) + 1 ≤ c + (q (c - v.val) : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt hxq
        have h2 := hqup (c - v.val)
        linarith
      have := sparse_adj_real hsa hs0 hcF.1 hrc hcR (Nat.cast_nonneg _) (by norm_num) hX
      rw [hvt]; exact this
  obtain ⟨hcl₁, hadj₁⟩ := hsp G₁ hsh₁ hs₁ hcard₁
  obtain ⟨hcl₂, hadj₂⟩ := hsp G₂ hsh₂ hs₂ hcard₂
  obtain ⟨F, hF, hFcard⟩ := sparse_count (n := n) ((10 : ℝ) ^ 9) (by norm_num) q hce hc0 hmn hcr
    hrc' (fun t _ => qs_pos hr1) (fun t => qs_le _ _ _ _) hqlo hqhi tail_small
  have hadm : ∀ x ∈ F, Admissible G₁ G₂ c r x.1 x.2 := by
    intro x hx
    obtain ⟨⟨hA, hAc⟩, ⟨hS, hSc⟩, ht1, ht2⟩ := hF x hx
    exact sparse_admissible hn hce hre hmn q (fun t => qs_even hre) (fun t => qs_le _ _ _ _)
      hcl₁ hadj₁ hcl₂ hadj₂ hA hS hAc hSc ht1 ht2
  have hw := card_le_of_admissible hce hre hmn htl F hadm hcut
  have hw' : (F.card : ℝ) ≤ w := by exact_mod_cast hw
  have hB0 : (0 : ℝ) ≤ ((c.choose (c / 2) * r.choose (c / 2) : ℕ) : ℝ) := Nat.cast_nonneg _
  linarith

/-- `T ⊆ [0, cc + r)` is recovered from `(T ∩ C, T ∩ D)`. -/
lemma dense_recover {n cc r : ℕ} {T : Finset (Fin n)} (hT : T ⊆ ctr n (cc + r)) :
    (T ∩ ctr n cc) ∪ (T ∩ rim n cc r) = T := by
  rw [inter_rim_eq_sdiff hT, union_comm]; exact sdiff_union_inter T _

/-- **Two dense graphs**: `R ≥ 2^m / 4`, `m = 2 ⌊(0.70 n - K₀)/2⌋`.  Realized through the
paired-rim lemma with centers `[0, c_d)`, `c_d = 2 ⌊n/7⌋`, rim `[c_d, m)`. -/
theorem denseBound_holds : DenseBound.{u} := by
  refine ⟨10 ^ 9, 10 ^ 13, ?_⟩
  intro n hn0 hn K _ G₁ G₂ w hsh₁ hsh₂ hd₁ hd₂ hcard₁ hcard₂ hcut
  classical
  have hN0 : (10 : ℝ) ^ 13 ≤ (n : ℝ) := by exact_mod_cast hn0
  have hNpos : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hmF : (cntD (10 ^ 9) n : ℝ) ≤ 0.70 * n - 10 ^ 9 ∧
      0.70 * n - 10 ^ 9 - 2 < (cntD (10 ^ 9) n : ℝ) := by
    have h0 : 0 ≤ (0.70 : ℝ) * n - ((10 ^ 9 : ℕ) : ℝ) := by push_cast; linarith
    have h1 := two_floor_le h0
    have h2 := two_floor_gt ((0.70 : ℝ) * n - ((10 ^ 9 : ℕ) : ℝ))
    unfold cntD; push_cast at h1 h2 ⊢; constructor <;> linarith
  have hme : Even (cntD (10 ^ 9) n) := even_two_mul _
  set m := cntD (10 ^ 9) n with hmdef
  set cc := 2 * (n / 7) with hccdef
  have hccF : (cc : ℝ) ≤ 2 * (n / 7) ∧ 2 * ((n : ℝ) / 7 - 1) ≤ cc := by
    have h1 : (((n / 7 : ℕ)) : ℝ) ≤ (n : ℝ) / ((7 : ℕ) : ℝ) := Nat.cast_div_le
    have h2 := nat_div_ge n 7 (by norm_num)
    rw [hccdef]; push_cast at h1 h2 ⊢; constructor <;> linarith
  have hcce : Even cc := even_two_mul _
  set L := pfL n with hL
  have hLF := pfL_gt n
  have hccm : cc ≤ m := by
    have : (cc : ℝ) ≤ m := by linarith [hccF.1, hmF.2]
    exact_mod_cast this
  set r := m - cc with hrdef
  have hcr : cc + r = m := by omega
  have hre : Even r := (Nat.even_sub hccm).mpr (iff_of_true hme hcce)
  have hmn : cc + r ≤ n := by
    rw [hcr]
    have : (m : ℝ) ≤ n := by linarith [hmF.1]
    exact_mod_cast this
  have hm0 : 0 < cc + r := by
    rw [hcr]
    have : (0 : ℝ) < m := by linarith [hmF.2]
    exact_mod_cast this
  have htl : Even (n - (cc + r)) :=
    (Nat.even_sub hmn).mpr (iff_of_true hn (by rw [hcr]; exact hme))
  have hcL : cc ≤ L := by
    have : (cc : ℝ) ≤ L := by linarith [hccF.1]
    exact_mod_cast this
  have hK9 : ((10 ^ 9 : ℕ) : ℝ) = 10 ^ 9 := by norm_num
  set p : ℕ → ℕ := fun t => pd (10 ^ 9) t with hp
  have hpup : ∀ t : ℕ, (p t : ℝ) ≤ t + ((10 : ℝ) ^ 9 + t) / 200 + 1 := fun t => by
    have := pd_upper (10 ^ 9) t; rw [hK9] at this; exact this
  have hplo : ∀ t ∈ Icc 1 (cc + r - L), (t : ℝ) + ((10 : ℝ) ^ 9 + t) / 200 ≤ p t := by
    intro t _; have := pd_lower (10 ^ 9) t; rw [hK9] at this; exact this
  have hphi : ∀ t ∈ Icc 1 (cc + r - L), (p t : ℝ) ≤ 3 * ((10 : ℝ) ^ 9 + t) := by
    intro t _; have := hpup t; linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
  have hpc : ∀ t ∈ Icc 1 (cc + r - L), p t ≤ cc := by
    intro t ht
    have htc := mem_Icc.mp ht
    have htL : (t : ℝ) + L ≤ m := by exact_mod_cast (show t + L ≤ m by omega)
    have h1 := hpup t
    have : (p t : ℝ) ≤ cc := by linarith [hccF.2, hmF.1]
    exact_mod_cast this
  have hden : ∀ G : Finset (Edge n), IsShiftedE G → IsDenseE G →
      (0.70 : ℝ) ^ 2 * pfNr n - 1 ≤ G.card →
      (∀ x y : Fin n, x.val < L → y.val < L → x ≠ y → Adj G x y) ∧
      (∀ v x : Fin n, L ≤ v.val → v.val < cc + r → x.val < p (cc + r - v.val) → Adj G v x) := by
    intro G hshG hdG hcardG
    constructor
    · have key : ∀ u v : Fin n, u < v → v.val < L → Adj G u v :=
        fun u v huv hv => adj_of_lt huv (hdG ⟨(u, v), huv⟩ hv)
      intro x y hx hy hxy
      rcases lt_or_gt_of_ne hxy with h | h
      · exact key x y h hy
      · exact (key y x h hx).symm
    · intro v x hv hvm hx
      have ht : cc + r - v.val ∈ Icc 1 (cc + r - L) := mem_Icc.mpr ⟨by omega, by omega⟩
      have hpt := hpc _ ht
      have hxv : x < v := by rw [Fin.lt_def]; omega
      refine (adj_of_lt hxv (strips_b (Or.inl rfl) hshG hdG hcardG hxv ?_)).symm
      have hvt : ((v : ℕ) : ℝ) = ((cc + r : ℕ) : ℝ) - ((cc + r - v.val : ℕ) : ℝ) := by
        rw [Nat.cast_sub hvm.le]; ring
      have hX : ((x : ℕ) : ℝ) + 1 ≤ ((cc + r - v.val : ℕ) : ℝ) +
          ((10 : ℝ) ^ 9 + ((cc + r - v.val : ℕ) : ℝ)) / 200 + 1 := by
        have h1 : ((x : ℕ) : ℝ) + 1 ≤ (p (cc + r - v.val) : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt hx
        linarith [hpup (cc + r - v.val)]
      have hm' : ((cc + r : ℕ) : ℝ) + 10 ^ 9 ≤ 0.70 * n := by
        rw [hcr]; linarith [hmF.1]
      have := dense_adj_real hm' (by norm_num) (Nat.cast_nonneg _) hX
      rw [hvt]; exact this
  obtain ⟨hcl₁, hadj₁⟩ := hden G₁ hsh₁ hd₁ hcard₁
  obtain ⟨hcl₂, hadj₂⟩ := hden G₂ hsh₂ hd₂ hcard₂
  obtain ⟨F, hF, hFcard⟩ := dense_count (n := n) (L := L) hn ((10 : ℝ) ^ 9) (by norm_num) p hcce
    hre hmn hm0 (fun t ht => (hpc t ht).trans (Nat.le_add_right _ _)) hplo hphi tail_small
  set 𝒜 := F.image fun T => (T ∩ ctr n cc, T ∩ rim n cc r) with h𝒜
  have hinj : Set.InjOn (fun T => (T ∩ ctr n cc, T ∩ rim n cc r)) F := by
    intro T₁ h₁ T₂ h₂ heq
    simp only [Prod.mk.injEq] at heq
    rw [← dense_recover (hF T₁ h₁).1, ← dense_recover (hF T₂ h₂).1, heq.1, heq.2]
  have h𝒜card : 𝒜.card = F.card := card_image_of_injOn hinj
  have hadm : ∀ x ∈ 𝒜, Admissible G₁ G₂ cc r x.1 x.2 := by
    intro x hx
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hx
    obtain ⟨hTM, hTe, ht1, ht2⟩ := hF T hT
    exact dense_admissible hn hcce hre hmn p hpc hcL hcl₁ hadj₁ hcl₂ hadj₂ hTM hTe ht1 ht2
  have hw := card_le_of_admissible hcce hre hmn htl 𝒜 hadm hcut
  have hw' : (F.card : ℝ) ≤ w := by rw [← h𝒜card]; exact_mod_cast hw
  rw [hcr] at hFcard
  linarith

end Main

end DetOrbit
