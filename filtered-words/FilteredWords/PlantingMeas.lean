module

public import FilteredWords.PlantingEst

@[expose] public section

set_option linter.unusedSectionVars false

/-! # Candidate measures and coin dependence (note §§2–3)

* `pl_meas_cand_ne` / `pl_meas_cand_zero`: the candidate measure of a parse `t` at `g` is
  `Gop wt (child measures) t` when `vec t ≠ 0` (at most one candidate record per parse, its mass
  the product of child masses, or the position weight, divided by the multiplicity), and `0` when
  `vec t = 0`;
* `pl_down g` (gates reachable from `g`) and `pl_sdown g` (strictly reachable): the list at `g`
  depends only on the coins of `pl_down g`, the candidate list only on those of `pl_sdown g`. -/

namespace FilteredWords

open Finset

section MeasProd

variable {R : Type*} [DecidableEq R]

lemma pl_meas_map_inj {S : Type*} (f : S → R) (hf : Function.Injective f) (L : List (S × ℝ))
    (a : S) [DecidableEq S] : meas (L.map (fun q => (f q.1, q.2))) (f a) = meas L a := by
  induction L with
  | nil => rfl
  | cons q L ih =>
    rw [List.map_cons, pl_meas_cons, pl_meas_cons, ih]
    congr 1
    by_cases h : q.1 = a
    · simp [h]
    · simp [h, hf.ne h]

lemma pl_meas_prod {S : Type*} [DecidableEq S] (h : S → S → R)
    (hh : ∀ x y a b, h x y = h a b ↔ x = a ∧ y = b) (L₁ L₂ : List (S × ℝ)) (a b : S) :
    meas (L₁.flatMap (fun q₁ => L₂.map (fun q₂ => (h q₁.1 q₂.1, q₁.2 * q₂.2)))) (h a b) =
      meas L₁ a * meas L₂ b := by
  have inner : ∀ q₁ : S × ℝ, meas (L₂.map (fun q₂ => (h q₁.1 q₂.1, q₁.2 * q₂.2))) (h a b) =
      if q₁.1 = a then q₁.2 * meas L₂ b else 0 := by
    intro q₁
    induction L₂ with
    | nil => simp [pl_meas_nil]
    | cons q₂ L₂ ih =>
      rw [List.map_cons, pl_meas_cons, ih, pl_meas_cons]
      by_cases h1 : q₁.1 = a
      · by_cases h2 : q₂.1 = b
        · simp [h1, h2]; ring
        · simp [hh, h1, h2]
      · simp [hh, h1]
  rw [pl_meas_flatMap]
  simp only [inner]
  induction L₁ with
  | nil => simp [pl_meas_nil]
  | cons q₁ L₁ ih =>
    rw [List.map_cons, List.sum_cons, ih, pl_meas_cons]
    by_cases h1 : q₁.1 = a
    · simp [h1]; ring
    · simp [h1]

end MeasProd

namespace Program

variable {F V Pos Sym G Pc : Type*} [Field F] [AddCommGroup V] [Module F V]
variable (P : Program F V Pos Sym G Pc)
variable [DecidableEq G] [Fintype Pos] [DecidableEq Pos] [Fintype Pc] [DecidableEq Pc]

lemma pl_Gop_leaf (wt : Pos → Sym → ℝ) (M : Tree Pc → ℝ) (π : Pc) :
    P.Gop wt M (.leaf π) =
      ((P.mult (P.owner π) (P.leafWord π) : ℕ) : ℝ)⁻¹ * wordWeight wt (P.leafWord π) := rfl
lemma pl_Gop_un (wt : Pos → Sym → ℝ) (M : Tree Pc → ℝ) (π : Pc) (t : Tree Pc) :
    P.Gop wt M (.un π t) = ((P.mult (P.owner π) (P.word t) : ℕ) : ℝ)⁻¹ * M t := rfl
lemma pl_Gop_bin (wt : Pos → Sym → ℝ) (M : Tree Pc → ℝ) (π : Pc) (t₁ t₂ : Tree Pc) :
    P.Gop wt M (.bin π t₁ t₂) =
      ((P.mult (P.owner π) (P.word (.bin π t₁ t₂)) : ℕ) : ℝ)⁻¹ * (M t₁ * M t₂) := rfl

lemma pl_Gop_nonneg {wt : Pos → Sym → ℝ} (hwt : ∀ i a, 0 ≤ wt i a) {M : Tree Pc → ℝ}
    (hM : ∀ t, 0 ≤ M t) (t : Tree Pc) : 0 ≤ P.Gop wt M t := by
  cases t with
  | leaf π => rw [pl_Gop_leaf]; exact mul_nonneg (by positivity) (pl_wordWeight_nonneg hwt _)
  | un π t => rw [pl_Gop_un]; exact mul_nonneg (by positivity) (hM t)
  | bin π t₁ t₂ => rw [pl_Gop_bin]; exact mul_nonneg (by positivity) (mul_nonneg (hM _) (hM _))

lemma pl_Gop_mono {wt : Pos → Sym → ℝ} {M M' : Tree Pc → ℝ}
    (hM : ∀ t, 0 ≤ M t) (h : ∀ t, M t ≤ M' t) (t : Tree Pc) : P.Gop wt M t ≤ P.Gop wt M' t := by
  cases t with
  | leaf π => exact le_rfl
  | un π t => rw [pl_Gop_un, pl_Gop_un]; exact mul_le_mul_of_nonneg_left (h t) (by positivity)
  | bin π t₁ t₂ =>
    rw [pl_Gop_bin, pl_Gop_bin]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (h _) (h _) (hM _) ((hM _).trans (h _)))
      (by positivity)

lemma pl_meas_pieceCands_other {wt : Pos → Sym → ℝ} {g : G} {Y : G → List (Tree Pc × ℝ)}
    {π : Pc} {t : Tree Pc} (h : t.top ≠ π) [DecidableEq (Tree Pc)] :
    meas (P.pieceCands wt g Y π) t = 0 :=
  pl_meas_eq_zero fun _ hp e => h (e ▸ P.pl_top_pieceCands hp)

/-- Candidate measure of a parse with nonzero state. -/
lemma pl_meas_cand_ne (hP : P.WF) {wt : Pos → Sym → ℝ} (hwt : ∀ i a, 0 ≤ wt i a) (g : G)
    (Y : G → List (Tree Pc × ℝ)) (hY : ∀ c, P.Edge g c → ∀ p ∈ Y c, 0 ≤ p.2)
    {t : Tree Pc} (ht : t ∈ P.parses hP g) (hvt : P.vec t ≠ 0) :
    meas (P.cand wt g Y) t = P.Gop wt (fun s => meas (Y (P.gate s)) s) t := by
  classical
  rw [mem_parses] at ht
  obtain ⟨hv, hg⟩ := ht
  unfold cand
  rw [pl_meas_flatMap, Finset.sum_map_toList]
  rw [Finset.sum_eq_single t.top]
  rotate_left
  · intro π _ hne
    exact P.pl_meas_pieceCands_other (Ne.symm hne)
  · intro hn
    exact (hn (Finset.mem_filter.2 ⟨mem_univ _, hg⟩)).elim
  have hd : ∀ r : Tree Pc × ℝ, decide (0 < r.2 ∧ P.vec r.1 ≠ 0) = true ↔ (0 < r.2 ∧ P.vec r.1 ≠ 0) :=
    fun r => decide_eq_true_iff
  cases t with
  | leaf π =>
    have h0 : P.arity π = 0 := hv
    have hg' : P.owner π = g := hg
    subst hg'
    unfold pieceCands
    rw [show (Tree.leaf π).top = π from rfl, ite_eq_left h0]
    rw [pl_meas_filter_ne P.vec _ hd _ ?_ hvt]
    · rw [pl_meas_map_div (c := fun x => ((P.mult (P.owner π) (P.word x) : ℕ) : ℝ))]
      rw [pl_meas_cons, pl_meas_nil, pl_Gop_leaf, ite_eq_left rfl, add_zero, div_eq_inv_mul,
        pl_word_leaf]
    · intro p hp
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hp
      subst hp
      exact div_nonneg (pl_wordWeight_nonneg hwt _) (Nat.cast_nonneg _)
  | un π t₁ =>
    obtain ⟨h1, h2, h3⟩ := P.pl_valid_un.1 hv
    have hne : P.arity π ≠ 0 := by omega
    have hg' : P.owner π = g := hg
    subst hg'
    have hpos : ∀ q ∈ Y (P.child1 π), 0 ≤ q.2 := fun q hq =>
      hY _ ⟨π, rfl, Or.inl ⟨by omega, rfl⟩⟩ q hq
    unfold pieceCands
    rw [show (Tree.un π t₁).top = π from rfl, ite_eq_right hne, ite_eq_left h1]
    rw [pl_meas_filter_ne P.vec _ hd _ ?_ hvt]
    · rw [pl_meas_map_div (c := fun x => ((P.mult (P.owner π) (P.word x) : ℕ) : ℝ))]
      rw [pl_meas_map_inj (Tree.un π) (fun a b h => (Tree.un.inj h).2), pl_Gop_un, h2,
        div_eq_inv_mul, pl_word_un]
    · intro p hp
      simp only [List.mem_map] at hp
      obtain ⟨r, ⟨q, hq, rfl⟩, rfl⟩ := hp
      exact div_nonneg (hpos q hq) (Nat.cast_nonneg _)
  | bin π t₁ t₂ =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := P.pl_valid_bin.1 hv
    have hne0 : P.arity π ≠ 0 := by omega
    have hne1 : P.arity π ≠ 1 := by omega
    have hg' : P.owner π = g := hg
    subst hg'
    have hpos : ∀ q ∈ Y (P.child1 π), 0 ≤ q.2 := fun q hq =>
      hY _ ⟨π, rfl, Or.inl ⟨by omega, rfl⟩⟩ q hq
    have hpos2 : ∀ q ∈ Y (P.child2 π), 0 ≤ q.2 := fun q hq =>
      hY _ ⟨π, rfl, Or.inr ⟨h1, rfl⟩⟩ q hq
    unfold pieceCands
    rw [show (Tree.bin π t₁ t₂).top = π from rfl, ite_eq_right hne0, ite_eq_right hne1]
    rw [pl_meas_filter_ne P.vec _ hd _ ?_ hvt]
    · rw [pl_meas_map_div (c := fun x => ((P.mult (P.owner π) (P.word x) : ℕ) : ℝ))]
      rw [pl_meas_prod (Tree.bin π) (fun x y a b => by simp), pl_Gop_bin, h2, h3,
        div_eq_inv_mul]
    · intro p hp
      simp only [List.mem_map, List.mem_flatMap] at hp
      obtain ⟨r, ⟨q₁, hq₁, hr⟩, rfl⟩ := hp
      obtain ⟨q₂, hq₂, rfl⟩ := hr
      exact div_nonneg (mul_nonneg (hpos q₁ hq₁) (hpos2 q₂ hq₂)) (Nat.cast_nonneg _)

/-- Candidate measure of a parse with zero state. -/
lemma pl_meas_cand_zero {wt : Pos → Sym → ℝ} (g : G) (Y : G → List (Tree Pc × ℝ))
    {t : Tree Pc} (hvt : P.vec t = 0) : meas (P.cand wt g Y) t = 0 :=
  pl_meas_eq_zero fun p hp e => by
    obtain ⟨π, _, hp⟩ := P.pl_mem_cand.1 hp
    exact (P.pl_mem_pieceCands hp).2.1 (e ▸ hvt)

/-! ## Reachable gates and coin dependence -/

variable [Fintype G]

open Classical in
/-- Gates reachable from `g` (including `g`). -/
noncomputable def pl_down (g : G) : Finset G := univ.filter (fun h => P.Reach g h)

/-- Gates strictly reachable from `g`. -/
noncomputable def pl_sdown (g : G) : Finset G := (P.pl_down g).erase g

lemma pl_mem_down {g h : G} : h ∈ P.pl_down g ↔ P.Reach g h := by
  unfold pl_down; simp

lemma pl_self_mem_down (g : G) : g ∈ P.pl_down g := (P.pl_mem_down).2 .refl

lemma pl_not_mem_sdown (g : G) : g ∉ P.pl_sdown g := by
  unfold pl_sdown; simp

lemma pl_sdown_sub (g : G) : P.pl_sdown g ⊆ P.pl_down g := erase_subset _ _

lemma pl_down_trans {g h : G} (hh : h ∈ P.pl_down g) : P.pl_down h ⊆ P.pl_down g := by
  intro x hx
  rw [pl_mem_down] at *
  exact hh.trans hx

lemma pl_down_sub_sdown (hP : P.WF) {g c : G} (hc : P.Edge g c) : P.pl_down c ⊆ P.pl_sdown g := by
  intro x hx
  rw [pl_mem_down] at hx
  unfold pl_sdown
  rw [mem_erase, pl_mem_down]
  refine ⟨fun e => ?_, Relation.ReflTransGen.head hc hx⟩
  subst e
  have := P.pl_reach_rank_le hP hx
  have := P.pl_edge_rank hP hc
  omega

lemma pl_sdown_trans (hP : P.WF) {g h : G} (hh : h ∈ P.pl_sdown g) :
    P.pl_down h ⊆ P.pl_sdown g := by
  intro x hx
  unfold pl_sdown at *
  rw [mem_erase] at *
  refine ⟨fun e => ?_, P.pl_down_trans hh.2 hx⟩
  subst e
  rw [pl_mem_down] at hx hh
  have := P.pl_reach_rank_le hP hx
  have := P.pl_reach_rank_lt hP hh.2 (Ne.symm hh.1)
  omega

lemma pl_gates_sub_down (hP : P.WF) {t : Tree Pc} (hv : P.Valid t) :
    P.gates t ⊆ P.pl_down (P.gate t) :=
  fun h hh => (P.pl_mem_down).2 (P.pl_gates_reach hP hv h hh)

lemma pl_procX_dep (hP : P.WF) (wt : Pos → Sym → ℝ)
    (thin : (n : ℕ) → List (Tree Pc × ℝ) → Coin n → List (Tree Pc × ℝ)) :
    ∀ (g : G) (ω ω' : P.Tape hP), (∀ h ∈ P.pl_down g, ω h = ω' h) →
      P.procX hP wt thin ω g = P.procX hP wt thin ω' g := by
  intro g
  induction hr : P.rank g using Nat.strong_induction_on generalizing g with
  | _ n ih =>
  intro ω ω' e
  rw [P.procX_eq hP wt thin ω g, P.procX_eq hP wt thin ω' g, e g (P.pl_self_mem_down g)]
  congr 1
  refine P.pl_cand_congr hP wt g fun c hc => ?_
  exact ih _ (hr ▸ P.pl_edge_rank hP hc) c rfl ω ω' fun h hh =>
    e h ((P.pl_sdown_sub g) (P.pl_down_sub_sdown hP hc hh))

lemma pl_cand_dep (hP : P.WF) (wt : Pos → Sym → ℝ)
    (thin : (n : ℕ) → List (Tree Pc × ℝ) → Coin n → List (Tree Pc × ℝ)) (g : G)
    (ω ω' : P.Tape hP) (e : ∀ h ∈ P.pl_sdown g, ω h = ω' h) :
    P.cand wt g (fun h => P.procX hP wt thin ω h) = P.cand wt g (fun h => P.procX hP wt thin ω' h) :=
  P.pl_cand_congr hP wt g fun c hc =>
    P.pl_procX_dep hP wt thin c ω ω' fun h hh => e h (P.pl_down_sub_sdown hP hc hh)

end Program

end FilteredWords
