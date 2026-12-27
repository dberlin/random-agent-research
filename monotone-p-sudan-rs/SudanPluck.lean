module
public import SudanCore
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Sudan

abbrev Signal (V : Type) := Finset V → ℝ

def limit (C : ℕ) (p ε : ℝ) (j : ℕ) : ℝ := (C * Real.log (j / ε) / p)^j

/-- Rao (2020), Bell–Chueluecha–Warnke (2021), Cavalar–Kumar–Rossman (2022),
robust sunflower theorem, in the uniform-layer form of Lemma 2.1.
Use the same universal integer constant for all universes and all biases. -/
def RobustSunflower (C : ℕ) : Prop := 1 < C ∧
  ∀ {V : Type} [Fintype V] [DecidableEq V] {Y : Law (Finset V)} {p ε : ℝ},
  ProductLaw p Y → 0 < p → p < 1 → 0 < ε → ε ≤ 1/2 →
  ∀ {j : ℕ}, 1 ≤ j → ∀ F : Finset (Finset V), (∀ A ∈ F, A.card = j) →
  limit C p ε j < F.card → ∃ (T : Finset (Finset V)) (K : Finset V),
    T ⊆ F ∧ 2 ≤ T.card ∧ K.card < j ∧ (∀ v, v ∈ K ↔ ∀ A ∈ T, v ∈ A) ∧
    Y.pr (fun y => ∀ A ∈ T, ¬ A \ K ⊆ y) ≤ ε

/-- In a real DNF we may normalize the weight of each support A to F(A):
this does not change the maximum at any input. The witness field certifies
attainment while monotonicity certifies the reverse inequality. -/
structure DNF (V : Type) where
  supp : Finset (Finset V)
  empty : ∅ ∈ supp
  val : Signal V
  mono : Monotone val
  witness : ∀ x, ∃ A ∈ supp, A ⊆ x ∧ val x = val A

variable {V : Type} [DecidableEq V]
namespace DNF

def layer (D : DNF V) (j : ℕ) := D.supp.filter (fun A => A.card = j)
def Width (D : DNF V) (k : ℕ) := ∀ A ∈ D.supp, A.card ≤ k
def Thin (D : DNF V) (L : ℕ → ℝ) := ∀ j, (D.layer j).card ≤ L j
def mass (D : DNF V) := ∑ A ∈ D.supp, A.card

omit [DecidableEq V] in
theorem Thin.card {D : DNF V} {k : ℕ} {L : ℕ → ℝ} (h : D.Thin L) (w : D.Width k) :
    (D.supp.card : ℝ) ≤ ∑ j ∈ range (k+1), L j := by
  have he : D.supp.card = ∑ j ∈ range (k+1), (D.layer j).card :=
    card_eq_sum_card_fiberwise (f := Finset.card) fun A ha => mem_range.mpr (Nat.lt_succ_of_le (w A ha))
  rw [he, Nat.cast_sum]
  exact sum_le_sum fun j _ => h j

/-- Lemma 4.1: take unions of terms, using the normalized weights. -/
def join (D E : DNF V) (φ : ℝ → ℝ → ℝ)
    (hφ : ∀ {a b c d}, a ≤ c → b ≤ d → φ a b ≤ φ c d) : DNF V where
  supp := (D.supp ×ˢ E.supp).image fun t => t.1 ∪ t.2
  empty := mem_image.mpr ⟨(∅,∅), mem_product.mpr ⟨D.empty,E.empty⟩, by simp⟩
  val x := φ (D.val x) (E.val x)
  mono _ _ h := hφ (D.mono h) (E.mono h)
  witness x := by
    obtain ⟨A, ha, hax, eq⟩ := D.witness x
    obtain ⟨B, hb, hbx, er⟩ := E.witness x
    have h := union_subset hax hbx
    refine ⟨A ∪ B, mem_image.mpr ⟨(A,B), mem_product.mpr ⟨ha,hb⟩, rfl⟩, h, ?_⟩
    exact le_antisymm (hφ (eq.le.trans (D.mono subset_union_left))
      (er.le.trans (E.mono subset_union_right))) (hφ (D.mono h) (E.mono h))

theorem join_width {D E : DNF V} {k : ℕ} (hd : D.Width k) (he : E.Width k) (φ hφ) :
    (D.join E φ hφ).Width (2*k) := by
  intro A ha
  obtain ⟨⟨a,b⟩,h,rfl⟩ := mem_image.mp ha
  obtain ⟨h₁,h₂⟩ := mem_product.mp h
  exact (card_union_le a b).trans ((Nat.add_le_add (hd _ h₁) (he _ h₂)).trans (two_mul k).ge)

theorem join_card (D E : DNF V) (φ hφ) :
    (D.join E φ hφ).supp.card ≤ D.supp.card * E.supp.card := by
  unfold join
  exact card_image_le.trans (card_product _ _).le

/-- One upward move. The new term carries the minimum petal weight, even
when the core was not previously a term. -/
def raise (D : DNF V) (K A x : Finset V) : ℝ :=
  if K ⊆ x then max (D.val x) (D.val A) else D.val x

lemma raise_ge (D : DNF V) (K A x) : D.val x ≤ D.raise K A x := by
  unfold raise; split
  · exact le_max_left _ _
  · exact le_rfl

lemma raise_mono (D : DNF V) (K A) : Monotone (D.raise K A) := by
  intro x y hxy
  unfold raise
  split
  next hx => rw [ite_eq_left (hx.trans hxy)]; exact max_le_max (D.mono hxy) le_rfl
  next => exact (D.mono hxy).trans (D.raise_ge K A y)

def move (D : DNF V) (K A : Finset V) (hk : K ⊆ A) (ha : 0 < A.card) : DNF V where
  supp := insert K (D.supp.erase A)
  empty := mem_insert_of_mem (mem_erase.mpr ⟨(nonempty_iff_ne_empty.mp (card_pos.mp ha)).symm,D.empty⟩)
  val := D.raise K A
  mono := D.raise_mono K A
  witness x := by
    obtain ⟨B, hb, sub, eq⟩ := D.witness x
    by_cases h : K ⊆ x ∧ D.val x ≤ D.val A
    · refine ⟨K, mem_insert_self _ _, h.1, le_antisymm ?_ (D.raise_mono K A h.1)⟩
      rw [raise, ite_eq_left h.1, max_eq_right h.2, raise, ite_eq_left (Subset.refl K)]
      exact le_max_right _ _
    · have hne : B ≠ A := by rintro rfl; exact h ⟨hk.trans sub, eq.le⟩
      refine ⟨B, mem_insert_of_mem (mem_erase.mpr ⟨hne,hb⟩),sub,
        le_antisymm ?_ (D.raise_mono K A sub)⟩
      refine le_trans ?_ (D.raise_ge K A B)
      rw [raise]
      split
      next ht => exact max_le eq.le ((not_le.mp (fun he => h ⟨ht,he⟩)).le.trans eq.le)
      next => exact eq.le

private theorem move_mass {D : DNF V} {K A : Finset V} (hk : K ⊆ A) (ha : A ∈ D.supp)
    (hlt : K.card < A.card) : (D.move K A hk (by omega)).mass < D.mass := by
  have e := add_sum_erase D.supp Finset.card ha
  change (∑ B ∈ insert K (D.supp.erase A), B.card) < ∑ B ∈ D.supp, B.card
  by_cases h : K ∈ D.supp.erase A
  · rw [insert_eq_of_mem h]; omega
  · rw [sum_insert h]; omega

private theorem move_error {Y : Law (Finset V)} {D : DNF V} {K A : Finset V}
    {T : Finset (Finset V)} {ε : ℝ} (hk : K ⊆ A) (ha : 0 < A.card)
    (hm : ∀ B ∈ T, D.val A ≤ D.val B)
    (hr : Y.pr (fun y => ∀ B ∈ T, ¬ B \ K ⊆ y) ≤ ε) :
    Y.pr (fun y => D.val y < (D.move K A hk ha).val y) ≤ ε := by
  refine le_trans (Y.pr_mono ?_) hr
  intro y hy B hb hby
  change D.val y < D.raise K A y at hy
  rw [raise] at hy
  split at hy
  next h =>
    have sub : B ⊆ y := by
      intro b hmem
      by_cases e : b ∈ K
      · exact h e
      · exact hby (mem_sdiff.mpr ⟨hmem,e⟩)
    exact hy.not_ge (max_le le_rfl ((hm B hb).trans (D.mono sub)))
  next => exact (lt_irrefl _) hy

/-- Lemma 4.2(1). Induct on total term length, not on the number of terms. -/
theorem pluck [Fintype V] {C : ℕ} (rob : RobustSunflower C) {Y : Law (Finset V)}
    {p ε : ℝ} (prod : ProductLaw p Y) (hp : 0 < p) (hp' : p < 1)
    (hε : 0 < ε) (hε' : ε ≤ 1/2) {k : ℕ} (D : DNF V) (wd : D.Width k) :
    ∃ E : DNF V, E.Width k ∧ E.Thin (limit C p ε) ∧ D.val ≤ E.val ∧
      Y.pr (fun y => D.val y < E.val y) ≤ D.mass * ε := by
  by_cases thin : D.Thin (limit C p ε)
  · exact ⟨D, wd, thin, le_rfl, by rw [Y.pr_none (fun _ => lt_irrefl _)]; positivity⟩
  unfold Thin at thin
  push Not at thin
  obtain ⟨j,hj⟩ := thin
  have hjp : 1 ≤ j := by
    by_contra! h
    have e : j = 0 := by omega
    have h0 : D.layer 0 = {∅} := by
      ext A; simp [layer]; rintro rfl; exact D.empty
    simp [e, h0, limit] at hj
  obtain ⟨T,K,hT,hc,hK,sub,hr⟩ := rob.2 prod hp hp' hε hε' hjp (D.layer j)
    (fun _ h => (mem_filter.mp h).2) hj
  obtain ⟨A,ha,hm⟩ := exists_min_image T D.val (card_pos.mp (by omega))
  have hk : K ⊆ A := fun v hv => (sub v).mp hv A ha
  obtain ⟨hA,eq⟩ := mem_filter.mp (hT ha)
  have ht : K.card < A.card := eq.symm ▸ hK
  let F := D.move K A hk (by omega)
  have small : F.mass < D.mass := move_mass hk hA ht
  have wf : F.Width k := by
    intro B hb
    rcases mem_insert.mp hb with rfl | h
    · exact ht.le.trans (wd A hA)
    · exact wd B (mem_of_mem_erase h)
  obtain ⟨E,we,te,he,err⟩ := pluck rob prod hp hp' hε hε' F wf
  have one : Y.pr (fun y => D.val y < F.val y) ≤ ε := move_error hk (by omega) hm hr
  refine ⟨E,we,te,fun x => (D.raise_ge K A x).trans (he x), ?_⟩
  refine (Y.pr_or (g := fun y => D.val y < F.val y) (h := fun y => F.val y < E.val y)
    (fun y h => or_iff_not_imp_left.mpr fun hn => lt_of_le_of_lt (not_lt.mp hn) h)).trans
      ((add_le_add one err).trans ?_)
  have h : (F.mass : ℝ) + 1 ≤ D.mass := by exact_mod_cast small
  nlinarith
termination_by D.mass

end DNF
end Sudan
