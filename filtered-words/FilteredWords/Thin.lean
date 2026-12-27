module

public import FilteredWords.ThinLayers
public import FilteredWords.ThinGroups

@[expose] public section

/-! # The rank sampler of note §2

`thinRank F vec κ n L ω`: sort `L` by decreasing mass, layer it greedily into linearly independent
layers (`FilteredWords.ThinLayers`), list the records in layer order, cut every band of layers
`b ≤ i < 2b` into consecutive groups of `a = max 1 (b / K)` records (`K = 2^κ`), select one slot
per group with the coin and output the selected record with mass multiplied by `a`
(`FilteredWords.ThinGroups`).

Main results:
* `thinRank_props`: `ThinProps F V W vec (2^κ) (thinRank F vec κ)` for every `W`;
* `thinRank_length_le`: output length `≤ (D K + 1)(1 + ⌊log₂ M⌋)`, `D = finrank F V`, `M = |L|`;
* `list_recurrence`: with `B = (8 P K)^4`, candidate lists have length `≤ P B²` and the output bound
  at that length is `≤ B`. -/

namespace FilteredWords

open Finset

section Annot

variable {α : Type*}

/-- Records annotated with their layer index (layers numbered from `i`). -/
def annot : List (List α) → ℕ → List (α × ℕ)
  | [], _ => []
  | l :: ls, i => l.map (fun p => (p, i)) ++ annot ls (i + 1)

lemma map_fst_annot (ls : List (List α)) (i : ℕ) : (annot ls i).map Prod.fst = ls.flatten := by
  induction ls generalizing i with
  | nil => simp [annot]
  | cons l ls ih => simp [annot, ih, Function.comp_def]

lemma mem_annot (ls : List (List α)) (i : ℕ) (x : α × ℕ) :
    x ∈ annot ls i ↔ i ≤ x.2 ∧ x.1 ∈ ls.getD (x.2 - i) [] := by
  induction ls generalizing i with
  | nil => simp [annot]
  | cons l ls ih =>
    simp only [annot, List.mem_append, List.mem_map, ih]
    constructor
    · rintro (⟨p, hp, rfl⟩ | ⟨h1, h2⟩)
      · simpa using hp
      · refine ⟨by omega, ?_⟩
        have : x.2 - i = (x.2 - (i + 1)) + 1 := by omega
        rw [this, List.getD_cons_succ]
        exact h2
    · rintro ⟨h1, h2⟩
      rcases Nat.eq_or_lt_of_le h1 with h | h
      · left
        refine ⟨x.1, ?_, ?_⟩
        · rw [← h, Nat.sub_self, List.getD_cons_zero] at h2; exact h2
        · rw [h]
      · right
        refine ⟨by omega, ?_⟩
        have : x.2 - i = (x.2 - (i + 1)) + 1 := by omega
        rw [this, List.getD_cons_succ] at h2
        exact h2

lemma pairwise_annot (ls : List (List α)) (i : ℕ) :
    (annot ls i).Pairwise (fun x y => x.2 ≤ y.2) := by
  induction ls generalizing i with
  | nil => simp [annot]
  | cons l ls ih =>
    simp only [annot]
    rw [List.pairwise_append]
    refine ⟨?_, ih (i + 1), ?_⟩
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (fun _ => le_refl i) (List.pairwise_of_forall (fun _ _ => trivial))
    · intro x hx y hy
      obtain ⟨p, _, rfl⟩ := List.mem_map.1 hx
      have := ((mem_annot ls (i + 1) y).1 hy).1
      simp only
      omega

lemma countP_annot (ls : List (List α)) (i m : ℕ) (hi : i ≤ m) :
    (annot ls i).countP (fun x => decide (x.2 = m)) = (ls.getD (m - i) []).length := by
  induction ls generalizing i with
  | nil => simp [annot]
  | cons l ls ih =>
    simp only [annot, List.countP_append, List.countP_map]
    rcases Nat.eq_or_lt_of_le hi with h | h
    · subst h
      have h0 : (annot ls (i + 1)).countP (fun x => decide (x.2 = i)) = 0 := by
        rw [List.countP_eq_zero]
        intro x hx
        have := ((mem_annot ls (i + 1) x).1 hx).1
        simp only [decide_eq_true_eq]
        omega
      rw [h0, Nat.sub_self, List.getD_cons_zero]
      simp [Function.comp_def, List.countP_true]
    · rw [ih (i + 1) (by omega)]
      have h1 : l.countP ((fun x : α × ℕ => decide (x.2 = m)) ∘ fun p => (p, i)) = 0 := by
        rw [List.countP_eq_zero]
        intro x _
        simp only [Function.comp_apply, decide_eq_true_eq]
        omega
      have : m - i = (m - (i + 1)) + 1 := by omega
      rw [h1, this, List.getD_cons_succ, zero_add]

end Annot

section Sums

variable {R : Type*} [DecidableEq R]

lemma meas_map {ι : Type*} (l : List ι) (f : ι → R × ℝ) (r : R) :
    meas (l.map f) r = (l.map (fun i => if (f i).1 = r then (f i).2 else 0)).sum := by
  induction l with
  | nil => simp [meas]
  | cons a l ih =>
    simp only [meas, List.map_cons, List.filter_cons, List.sum_cons] at ih ⊢
    by_cases h : (f a).1 = r <;> simp [h, ih]

lemma meas_perm {l l' : List (R × ℝ)} (h : l.Perm l') (r : R) : meas l r = meas l' r := by
  unfold meas
  exact ((h.filter _).map _).sum_eq

lemma sum_map_filter {ι : Type*} (l : List ι) (p : ι → Bool) (g : ι → ℝ) :
    ((l.filter p).map g).sum = (l.map (fun i => if p i then g i else 0)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : p a
    · simp [h, ih]
    · simp [h, ih]

lemma sum_map_ite_one {ι : Type*} (l : List ι) (p : ι → Bool) :
    (l.map (fun i => if p i then (1 : ℕ) else 0)).sum = l.countP p := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.countP_cons]
    by_cases h : p a <;> simp [h, add_comm]

lemma card_filter_getElem {β : Type*} (A : List β) (p : β → Bool) :
    (univ.filter (fun j : Fin A.length => p A[j.1])).card = A.countP p := by
  rw [card_filter]
  rw [Fin.sum_univ_fun_getElem A (fun x => if p x then 1 else 0), sum_map_ite_one]

end Sums

section Sampler

variable {R : Type*} [DecidableEq R] (F : Type*) {V : Type*} [Field F] [AddCommGroup V]
  [Module F V] (vec : R → V)

/-- All records in layer order, annotated with their layer index (from `0`). -/
noncomputable def annRec (L : List (R × ℝ)) : List ((R × ℝ) × ℕ) := annot (layers F vec L) 0

/-- Layer index of a position. -/
noncomputable def thinLay (L : List (R × ℝ)) : Fin (annRec F vec L).length → ℕ :=
  fun k => ((annRec F vec L)[k.1]).2

/-- **The rank sampler of note §2.** -/
noncomputable def thinRank (κ n : ℕ) (L : List (R × ℝ)) (ω : Coin n) : List (R × ℝ) :=
  ((List.finRange (annRec F vec L).length).filter
      (fun k => decide (thSel (thinLay F vec L) κ ω k))).map
    (fun k => (((annRec F vec L)[k.1]).1.1,
      (thSize (thinLay F vec L) κ k : ℝ) * ((annRec F vec L)[k.1]).1.2))

variable {F vec}

omit [DecidableEq R] in
lemma perm_annRec (L : List (R × ℝ)) (hL : GoodList (F := F) vec L) :
    ((annRec F vec L).map Prod.fst).Perm L := by
  rw [annRec, map_fst_annot]
  exact flatten_layers L hL

omit [DecidableEq R] in
lemma length_annRec (L : List (R × ℝ)) (hL : GoodList (F := F) vec L) :
    (annRec F vec L).length = L.length := by
  have := (perm_annRec L hL).length_eq
  simpa using this

omit [DecidableEq R] in
lemma mem_L_annRec (L : List (R × ℝ)) (hL : GoodList (F := F) vec L)
    (k : Fin (annRec F vec L).length) : ((annRec F vec L)[k.1]).1 ∈ L :=
  (perm_annRec L hL).subset (List.mem_map.2 ⟨_, List.getElem_mem _, rfl⟩)

omit [DecidableEq R] in
lemma mono_thinLay (L : List (R × ℝ)) : Monotone (thinLay F vec L) := by
  intro i j hij
  rcases Nat.eq_or_lt_of_le (Fin.le_def.1 hij) with h | h
  · have : i = j := Fin.ext h
    rw [this]
  · exact List.pairwise_iff_getElem.1 (pairwise_annot (layers F vec L) 0) i.1 j.1 i.2 j.2 h

omit [DecidableEq R] in
lemma mem_layer_annRec (L : List (R × ℝ)) (k : Fin (annRec F vec L).length) :
    ((annRec F vec L)[k.1]).1 ∈ (layers F vec L).getD (thinLay F vec L k) [] := by
  have := ((mem_annot (layers F vec L) 0 _).1 (List.getElem_mem (l := annRec F vec L) k.2)).2
  simpa [thinLay] using this

omit [DecidableEq R] in
lemma inj_annRec (L : List (R × ℝ)) (hL : GoodList (F := F) vec L) :
    Function.Injective (fun k : Fin (annRec F vec L).length => ((annRec F vec L)[k.1]).1.1) := by
  intro i j hij
  have hnd : ((annRec F vec L).map (fun x => x.1.1)).Nodup := by
    have := hL.nodup
    have hp := (perm_annRec L hL).map Prod.fst
    rw [List.map_map] at hp
    exact hp.nodup_iff.2 this
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnd (hi := by simp) (hj := by simp)).1 (by simpa using hij))

lemma meas_L_eq (L : List (R × ℝ)) (hL : GoodList (F := F) vec L) (r : R) :
    meas L r = ∑ k : Fin (annRec F vec L).length,
      if ((annRec F vec L)[k.1]).1.1 = r then ((annRec F vec L)[k.1]).1.2 else 0 := by
  rw [← meas_perm (perm_annRec L hL) r, meas_map,
    ← Fin.sum_univ_fun_getElem (annRec F vec L) (fun i => if i.1.1 = r then i.1.2 else 0)]

lemma meas_thinRank (κ n : ℕ) (L : List (R × ℝ)) (ω : Coin n) (r : R) :
    meas (thinRank F vec κ n L ω) r = ∑ k : Fin (annRec F vec L).length,
      if ((annRec F vec L)[k.1]).1.1 = r then
        (if thSel (thinLay F vec L) κ ω k then
          (thSize (thinLay F vec L) κ k : ℝ) * ((annRec F vec L)[k.1]).1.2 else 0) else 0 := by
  rw [thinRank, meas_map, sum_map_filter, Fin.sum_univ_def]
  congr 1
  refine List.map_congr_left (fun k _ => ?_)
  by_cases h1 : thSel (thinLay F vec L) κ ω k <;>
    by_cases h2 : ((annRec F vec L)[k.1]).1.1 = r <;> simp [h1, h2]

omit [DecidableEq R] in
lemma mem_thinRank {κ n : ℕ} {L : List (R × ℝ)} {ω : Coin n} {p : R × ℝ} :
    p ∈ thinRank F vec κ n L ω ↔ ∃ k, thSel (thinLay F vec L) κ ω k ∧
      (((annRec F vec L)[k.1]).1.1,
        (thSize (thinLay F vec L) κ k : ℝ) * ((annRec F vec L)[k.1]).1.2) = p := by
  simp [thinRank, List.mem_map, List.mem_filter]

lemma layer_length_le [FiniteDimensional F V] (L : List (R × ℝ)) (hL : GoodList (F := F) vec L)
    (m : ℕ) : ((layers F vec L).getD m []).length ≤ Module.finrank F V := by
  set l := (layers F vec L).getD m []
  have hnd : l.Nodup := (layers_inv L hL).nodup m
  have hind := (layers_inv L hL).indep m
  have hset : {q | q ∈ l} = ((l.toFinset : Finset (R × ℝ)) : Set (R × ℝ)) := by ext; simp
  rw [hset] at hind
  have := LinearIndependent.fintype_card_le_finrank hind
  simp only [Finset.coe_sort_coe, Fintype.card_coe, List.toFinset_card_of_nodup hnd] at this
  exact this

lemma card_lay_eq_le [FiniteDimensional F V] (L : List (R × ℝ)) (hL : GoodList (F := F) vec L)
    (m : ℕ) : (univ.filter (fun j => thinLay F vec L j = m)).card ≤ Module.finrank F V := by
  have := card_filter_getElem (annRec F vec L) (fun x => decide (x.2 = m))
  simp only [decide_eq_true_eq] at this
  rw [show (univ.filter (fun j => thinLay F vec L j = m)) =
    univ.filter (fun j : Fin (annRec F vec L).length => ((annRec F vec L)[j.1]).2 = m) from rfl,
    this, annRec, countP_annot _ 0 m (Nat.zero_le _), Nat.sub_zero]
  exact layer_length_le L hL m

lemma length_le_flatten {α : Type*} (ls : List (List α)) (h : ∀ m < ls.length, ls.getD m [] ≠ []) :
    ls.length ≤ ls.flatten.length := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    have h0 := h 0 (by simp)
    simp only [List.getD_cons_zero] at h0
    have := ih (fun m hm => by simpa using h (m + 1) (by simpa using hm))
    have hl : 1 ≤ l.length := List.length_pos_iff.2 h0
    simp only [List.length_cons, List.flatten_cons, List.length_append]
    omega

omit [DecidableEq R] in
lemma thinLay_lt (L : List (R × ℝ)) (hL : GoodList (F := F) vec L)
    (k : Fin (annRec F vec L).length) : thinLay F vec L k + 1 ≤ L.length := by
  have hmem := mem_layer_annRec L k
  have h1 : thinLay F vec L k < (layers F vec L).length := by
    by_contra hcon
    rw [List.getD_eq_default _ _ (by omega)] at hmem
    simp at hmem
  have h2 := length_le_flatten _ (layers_inv L hL).ne
  have h3 := (flatten_layers L hL).length_eq
  omega

omit [DecidableEq R] in
lemma thBand_le_log (L : List (R × ℝ)) (hL : GoodList (F := F) vec L)
    (k : Fin (annRec F vec L).length) : thBand (thinLay F vec L) k ≤ Nat.log 2 L.length :=
  Nat.log_mono_right (thinLay_lt L hL k)

omit [DecidableEq R] in
lemma thBand_lt_length (L : List (R × ℝ)) (hL : GoodList (F := F) vec L)
    (k : Fin (annRec F vec L).length) : thBand (thinLay F vec L) k < L.length := by
  have h := thinLay_lt L hL k
  have : thBand (thinLay F vec L) k < thinLay F vec L k + 1 :=
    Nat.log_lt_of_lt_pow (by omega) (Nat.lt_two_pow_self)
  omega

section Coin

variable {κ n : ℕ} {L : List (R × ℝ)}

/-- Output mass of position `k`. -/
noncomputable def outM (κ n : ℕ) (L : List (R × ℝ)) (ω : Coin n)
    (k : Fin (annRec F vec L).length) : ℝ :=
  if thSel (thinLay F vec L) κ ω k then
    (thSize (thinLay F vec L) κ k : ℝ) * ((annRec F vec L)[k.1]).1.2 else 0

variable (hL : GoodList (F := F) vec L) (hn : L.length ≤ n)
include hL hn

omit [DecidableEq R] in
lemma head_lt (k : Fin (annRec F vec L).length) : thHead (thinLay F vec L) κ k < n := by
  have h1 := thHead_le (κ := κ) (mono_thinLay L) k
  have h2 := k.2
  have h3 := length_annRec L hL
  omega

omit [DecidableEq R] in
lemma size_dvd (k : Fin (annRec F vec L).length) : thSize (thinLay F vec L) κ k ∣ 2 ^ n := by
  unfold thSize
  have := thBand_lt_length L hL k
  exact Nat.pow_dvd_pow 2 (by omega)

omit [DecidableEq R] in
lemma Ex_outM (k : Fin (annRec F vec L).length) :
    Ex (fun ω : Coin n => outM (F := F) (vec := vec) κ n L ω k) =
      ((annRec F vec L)[k.1]).1.2 := by
  have e := Ex_thSel (lay := thinLay F vec L) (κ := κ) k (head_lt hL hn k) (size_dvd hL hn k)
  have hg : (thSize (thinLay F vec L) κ k : ℝ) ≠ 0 := by exact_mod_cast (thSize_pos k).ne'
  calc Ex (fun ω : Coin n => outM (F := F) (vec := vec) κ n L ω k)
      = Ex (fun ω : Coin n => ((thSize (thinLay F vec L) κ k : ℝ) * ((annRec F vec L)[k.1]).1.2) *
          (if thSel (thinLay F vec L) κ ω k then (1 : ℝ) else 0)) :=
        Ex_congr (fun ω => by unfold outM; split_ifs <;> simp)
    _ = _ := by rw [Ex_const_mul, e]; field_simp

omit [DecidableEq R] in
lemma Ex_outM_sq (k : Fin (annRec F vec L).length) :
    Ex (fun ω : Coin n => outM (F := F) (vec := vec) κ n L ω k *
      outM (F := F) (vec := vec) κ n L ω k) =
      (thSize (thinLay F vec L) κ k : ℝ) * ((annRec F vec L)[k.1]).1.2 ^ 2 := by
  have e := Ex_thSel (lay := thinLay F vec L) (κ := κ) k (head_lt hL hn k) (size_dvd hL hn k)
  have hg : (thSize (thinLay F vec L) κ k : ℝ) ≠ 0 := by exact_mod_cast (thSize_pos k).ne'
  calc Ex (fun ω : Coin n => outM (F := F) (vec := vec) κ n L ω k *
        outM (F := F) (vec := vec) κ n L ω k)
      = Ex (fun ω : Coin n => ((thSize (thinLay F vec L) κ k : ℝ) ^ 2 *
          ((annRec F vec L)[k.1]).1.2 ^ 2) *
          (if thSel (thinLay F vec L) κ ω k then (1 : ℝ) else 0)) :=
        Ex_congr (fun ω => by unfold outM; split_ifs <;> ring)
    _ = _ := by rw [Ex_const_mul, e]; field_simp

omit [DecidableEq R] in
lemma Ex_outM_pair {k k' : Fin (annRec F vec L).length} (hne : k ≠ k') :
    Ex (fun ω : Coin n => outM (F := F) (vec := vec) κ n L ω k *
      outM (F := F) (vec := vec) κ n L ω k') ≤
      ((annRec F vec L)[k.1]).1.2 * ((annRec F vec L)[k'.1]).1.2 := by
  have e := Ex_thSel_pair (lay := thinLay F vec L) (κ := κ) (mono_thinLay L) hne
    (head_lt hL hn k) (head_lt hL hn k') (size_dvd hL hn k) (size_dvd hL hn k')
  have hg : (0 : ℝ) < thSize (thinLay F vec L) κ k := by exact_mod_cast thSize_pos k
  have hg' : (0 : ℝ) < thSize (thinLay F vec L) κ k' := by exact_mod_cast thSize_pos k'
  have hw := (hL.pos _ (mem_L_annRec L hL k)).le
  have hw' := (hL.pos _ (mem_L_annRec L hL k')).le
  set g := (thSize (thinLay F vec L) κ k : ℝ)
  set g' := (thSize (thinLay F vec L) κ k' : ℝ)
  set w := ((annRec F vec L)[k.1]).1.2
  set w' := ((annRec F vec L)[k'.1]).1.2
  calc Ex (fun ω : Coin n => outM (F := F) (vec := vec) κ n L ω k *
        outM (F := F) (vec := vec) κ n L ω k')
      = Ex (fun ω : Coin n => (g * w * (g' * w')) *
          ((if thSel (thinLay F vec L) κ ω k then (1 : ℝ) else 0) *
          (if thSel (thinLay F vec L) κ ω k' then (1 : ℝ) else 0))) :=
        Ex_congr (fun ω => by unfold outM; split_ifs <;> ring)
    _ = (g * w * (g' * w')) * Ex (fun ω : Coin n =>
          (if thSel (thinLay F vec L) κ ω k then (1 : ℝ) else 0) *
          (if thSel (thinLay F vec L) κ ω k' then (1 : ℝ) else 0)) := Ex_const_mul _ _
    _ ≤ (g * w * (g' * w')) * (1 / g * (1 / g')) :=
        mul_le_mul_of_nonneg_left e (by positivity)
    _ = w * w' := by field_simp

end Coin

variable (F vec)

/-- **The rank sampler satisfies all properties used in §§3–4.** -/
theorem thinRank_props (W : Type*) [AddCommGroup W] [Module F W] (κ : ℕ) :
    ThinProps F V W vec ((2 : ℝ) ^ κ) (thinRank F vec κ) where
  good := by
    intro n L hL hn ω
    refine ⟨?_, ?_, ?_⟩
    · rw [thinRank, List.map_map]
      exact ((List.nodup_finRange _).filter _).map (inj_annRec L hL)
    · intro p hp
      obtain ⟨k, _, rfl⟩ := mem_thinRank.1 hp
      have := hL.pos _ (mem_L_annRec L hL k)
      have hg : (0 : ℝ) < thSize (thinLay F vec L) κ k := by exact_mod_cast thSize_pos k
      exact mul_pos hg this
    · intro p hp
      obtain ⟨k, _, rfl⟩ := mem_thinRank.1 hp
      exact hL.ne ((annRec F vec L)[k.1]).1 (mem_L_annRec L hL k)
  sub := by
    intro n L hL hn ω p hp
    obtain ⟨k, _, rfl⟩ := mem_thinRank.1 hp
    exact List.mem_map.2 ⟨_, mem_L_annRec L hL k, rfl⟩
  mean := by
    intro n L hL hn r
    rw [meas_L_eq L hL r]
    calc Ex (fun ω => meas (thinRank F vec κ n L ω) r)
        = Ex (fun ω : Coin n => ∑ k : Fin (annRec F vec L).length,
            if ((annRec F vec L)[k.1]).1.1 = r then outM (F := F) (vec := vec) κ n L ω k
            else 0) := Ex_congr (fun ω => by rw [meas_thinRank]; rfl)
      _ = _ := by
        rw [Ex_sum]
        refine sum_congr rfl (fun k _ => ?_)
        by_cases h : ((annRec F vec L)[k.1]).1.1 = r
        · simp only [h, ite_true]
          exact Ex_outM hL hn k
        · simp only [h, ite_false]
          exact Ex_const 0
  mix := by
    intro n L hL hn e he
    have hmeasL := meas_L_eq L hL
    -- the unique position of `e`
    obtain ⟨k0, hk0⟩ : ∃ k0 : Fin (annRec F vec L).length, ((annRec F vec L)[k0.1]).1.1 = e := by
      by_contra hcon
      push Not at hcon
      rw [hmeasL e, sum_eq_zero (fun k _ => by simp [hcon k])] at he
      exact lt_irrefl _ he
    have huniq : ∀ k : Fin (annRec F vec L).length, ((annRec F vec L)[k.1]).1.1 = e → k = k0 :=
      fun k hk => inj_annRec L hL (hk.trans hk0.symm)
    set w0 := ((annRec F vec L)[k0.1]).1.2
    set g0 := thSize (thinLay F vec L) κ k0
    have hsingle : ∀ f : Fin (annRec F vec L).length → ℝ,
        (∑ k : Fin (annRec F vec L).length,
          if ((annRec F vec L)[k.1]).1.1 = e then f k else 0) = f k0 := by
      intro f
      rw [sum_eq_single k0 (fun k _ hk => by
        have : ((annRec F vec L)[k.1]).1.1 ≠ e := fun h => hk (huniq k h)
        simp [this]) (by simp)]
      simp [hk0]
    have hmeasE : meas L e = w0 := by rw [hmeasL e, hsingle]
    have houtE : ∀ ω, meas (thinRank F vec κ n L ω) e = outM (F := F) (vec := vec) κ n L ω k0 := by
      intro ω
      rw [meas_thinRank, hsingle]
      rfl
    have hw0 : 0 < w0 := hL.pos _ (mem_L_annRec L hL k0)
    have hg0 : (1 : ℝ) ≤ g0 := by exact_mod_cast thSize_pos k0
    refine ⟨((g0 : ℝ) - 1) * w0, mul_nonneg (by linarith) hw0.le, ?_, ?_⟩
    · -- the excess is at most `W / K`
      intro ℓ hℓ
      have hpos : ∀ q ∈ L, 0 ≤ q.2 := fun q hq => (hL.pos q hq).le
      rw [le_div_iff₀ (by positivity)]
      by_cases hb : thBand (thinLay F vec L) k0 ≤ κ
      · have : (g0 : ℝ) = 1 := by
          simp only [g0, thSize, Nat.sub_eq_zero_of_le hb, pow_zero, Nat.cast_one]
        rw [this, sub_self, zero_mul, zero_mul]
        exact liveMass_nonneg ℓ L hpos
      · have hdesc := descending_layer L hL ℓ (thinLay F vec L k0) _ (mem_layer_annRec L k0)
          (by rw [hk0]; exact hℓ)
        have hpow : (g0 : ℝ) * 2 ^ κ = 2 ^ thBand (thinLay F vec L) k0 := by
          simp only [g0, thSize, Nat.cast_pow, Nat.cast_ofNat]
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
        have hlog : (2 : ℝ) ^ thBand (thinLay F vec L) k0 ≤ (thinLay F vec L k0 : ℝ) + 1 := by
          have := Nat.pow_log_le_self 2 (x := thinLay F vec L k0 + 1) (by omega)
          exact_mod_cast this
        have h2 : (0 : ℝ) < 2 ^ κ := by positivity
        calc ((g0 : ℝ) - 1) * w0 * 2 ^ κ ≤ (g0 : ℝ) * 2 ^ κ * w0 := by nlinarith
          _ = 2 ^ thBand (thinLay F vec L) k0 * w0 := by rw [hpow]
          _ ≤ ((thinLay F vec L k0 : ℝ) + 1) * w0 := mul_le_mul_of_nonneg_right hlog hw0.le
          _ ≤ liveMass vec ℓ L := hdesc
    · intro q
      by_cases hq : q = e
      · subst hq
        simp only [ite_true, hmeasE]
        rw [Ex_congr (fun ω => by rw [houtE ω]), Ex_outM_sq hL hn k0]
        change (g0 : ℝ) * w0 ^ 2 ≤ w0 * (w0 + ((g0 : ℝ) - 1) * w0)
        exact le_of_eq (by ring)
      · simp only [hq, ite_false, add_zero, hmeasE]
        calc Ex (fun ω => meas (thinRank F vec κ n L ω) e * meas (thinRank F vec κ n L ω) q)
            = Ex (fun ω : Coin n => ∑ k : Fin (annRec F vec L).length,
                outM (F := F) (vec := vec) κ n L ω k0 *
                  (if ((annRec F vec L)[k.1]).1.1 = q then
                    outM (F := F) (vec := vec) κ n L ω k else 0)) := by
              refine Ex_congr (fun ω => ?_)
              rw [houtE ω, meas_thinRank, mul_sum]
              rfl
          _ = ∑ k : Fin (annRec F vec L).length, Ex (fun ω : Coin n =>
                outM (F := F) (vec := vec) κ n L ω k0 *
                  (if ((annRec F vec L)[k.1]).1.1 = q then
                    outM (F := F) (vec := vec) κ n L ω k else 0)) := Ex_sum _ _
          _ ≤ ∑ k : Fin (annRec F vec L).length,
                w0 * (if ((annRec F vec L)[k.1]).1.1 = q then
                  ((annRec F vec L)[k.1]).1.2 else 0) := by
              refine sum_le_sum (fun k _ => ?_)
              by_cases hk : ((annRec F vec L)[k.1]).1.1 = q
              · simp only [hk, ite_true]
                have hne : k0 ≠ k := by
                  rintro rfl
                  exact hq (hk.symm.trans hk0)
                exact Ex_outM_pair hL hn hne
              · simp only [hk, ite_false, mul_zero]
                exact le_of_eq (Ex_const 0)
          _ = w0 * meas L q := by rw [← mul_sum, hmeasL q]
  span := by
    intro n L hL hn ω p hp
    refine (Submodule.span_le.2 ?_) (mem_span_layer_zero L hL p hp)
    rintro _ ⟨q, hq, rfl⟩
    have hmem : (q, 0) ∈ annRec F vec L := (mem_annot _ 0 (q, 0)).2 ⟨le_rfl, by simpa using hq⟩
    obtain ⟨i, hi, hiq⟩ := List.getElem_of_mem hmem
    set k : Fin (annRec F vec L).length := ⟨i, hi⟩
    have hlay : thinLay F vec L k = 0 := by simp [thinLay, k, hiq]
    have hsize : thSize (thinLay F vec L) κ k = 1 := by
      simp [thSize, thBand, hlay]
    refine Submodule.subset_span ⟨(q.1, (thSize (thinLay F vec L) κ k : ℝ) * q.2), ?_, rfl⟩
    refine mem_thinRank.2 ⟨k, thSel_of_size_one ω hsize, ?_⟩
    simp [k, hiq]

/-- **Output size** (note §2): for a list of `M` records the rank sampler outputs at most
`(D K + 1)(1 + ⌊log₂ M⌋)` records, `D = finrank F V`, `K = 2^κ`. -/
theorem thinRank_length_le [FiniteDimensional F V] (κ n : ℕ) (L : List (R × ℝ))
    (hL : GoodList (F := F) vec L) (ω : Coin n) :
    (thinRank F vec κ n L ω).length ≤
      (Module.finrank F V * 2 ^ κ + 1) * (1 + Nat.log 2 L.length) := by
  have hlen : (thinRank F vec κ n L ω).length =
      (univ.filter (thSel (thinLay F vec L) κ ω)).card := by
    rw [thinRank, List.length_map, ← List.countP_eq_length_filter, card_filter,
      Fin.sum_univ_def]
    rw [← sum_map_ite_one]
    congr 1
    refine List.map_congr_left (fun k _ => ?_)
    by_cases h : thSel (thinLay F vec L) κ ω k <;> simp [h]
  rw [hlen]
  refine (card_thSel_le (mono_thinLay L) ω (Module.finrank F V) (Nat.log 2 L.length)
    (card_lay_eq_le L hL) (thBand_le_log L hL)).trans ?_
  nlinarith [Nat.zero_le (Module.finrank F V * 2 ^ κ), Nat.zero_le (Nat.log 2 L.length)]

end Sampler

/-- **List recurrence** (note §2, last paragraph). For `P ≥ 2` bounding `D` (and the numbers of
gates and pieces), `K ≥ 1` and `B = (8 P K)^4`: if a gate has at most `P` pieces and every piece
contributes at most `B * B` candidates (a fixed word: one; a child: at most `B`; a product of two
children: at most `B²`), the candidate list has length at most `P B²`; and for every input length
`M ≤ P B²` the displayed output bound `(D K + 1)(1 + ⌊log₂ M⌋)` is at most `B`. -/
theorem list_recurrence (P K D : ℕ) (hP : 2 ≤ P) (hK : 1 ≤ K) (hD : D ≤ P) :
    (∀ pieces : List ℕ, pieces.length ≤ P → (∀ c ∈ pieces, c ≤ (8 * P * K) ^ 4 * (8 * P * K) ^ 4) →
      pieces.sum ≤ P * ((8 * P * K) ^ 4) ^ 2) ∧
    (∀ M ≤ P * ((8 * P * K) ^ 4) ^ 2, (D * K + 1) * (1 + Nat.log 2 M) ≤ (8 * P * K) ^ 4) := by
  set x := 8 * P * K with hx
  have hx16 : 16 ≤ x := by
    have : 2 ≤ P * K := le_trans hP (Nat.le_mul_of_pos_right P hK)
    rw [hx, mul_assoc]; omega
  refine ⟨fun pieces hlen hc => ?_, fun M hM => ?_⟩
  · have h1 := List.sum_le_length_nsmul pieces _ hc
    rw [smul_eq_mul] at h1
    calc pieces.sum ≤ pieces.length * (x ^ 4 * x ^ 4) := h1
      _ ≤ P * (x ^ 4 * x ^ 4) := Nat.mul_le_mul_right _ hlen
      _ = P * (x ^ 4) ^ 2 := by ring
  · have hPx : P ≤ x := by rw [hx, mul_assoc]; nlinarith
    have hpos : P * (x ^ 4) ^ 2 ≠ 0 := by positivity
    have hlt : P * (x ^ 4) ^ 2 < 2 ^ (9 * x) := by
      calc P * (x ^ 4) ^ 2 ≤ x * x ^ 8 := by rw [← pow_mul]; exact Nat.mul_le_mul_right _ hPx
        _ = x ^ 9 := by ring
        _ < (2 ^ x) ^ 9 := Nat.pow_lt_pow_left Nat.lt_two_pow_self (by norm_num)
        _ = 2 ^ (9 * x) := by rw [← pow_mul, mul_comm]
    have hlog : Nat.log 2 M < 9 * x :=
      lt_of_le_of_lt (Nat.log_mono_right hM) (Nat.log_lt_of_lt_pow hpos hlt)
    have hDK : D * K + 1 ≤ 2 * (P * K) := by
      have : D * K ≤ P * K := Nat.mul_le_mul_right _ hD
      have : 1 ≤ P * K := le_trans (by norm_num) (le_trans hP (Nat.le_mul_of_pos_right P hK))
      omega
    have hxPK : x = 8 * (P * K) := by rw [hx, mul_assoc]
    calc (D * K + 1) * (1 + Nat.log 2 M) ≤ (2 * (P * K)) * (9 * x) :=
          Nat.mul_le_mul hDK (by omega)
      _ ≤ x ^ 4 := by
        rw [hxPK]
        have : 2 ≤ P * K := le_trans hP (Nat.le_mul_of_pos_right P hK)
        nlinarith [Nat.mul_le_mul this this, pow_le_pow_left₀ (Nat.zero_le 2) this 4]

end FilteredWords
