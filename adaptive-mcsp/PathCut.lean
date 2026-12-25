module

public import SolverModels
public import SpliceBound
public import SplicePower
public import ChargedWitness
import Mathlib.Tactic.Linarith

@[expose] public section
namespace AdaptiveMCSP
open Finset Classical
noncomputable section

/-! ## Section 1: Path-Cutting Construction for Syntactic Read-Once NBPs -/

private theorem card_testedVars_append {X : Type} {ls₁ ls₂ : List (EdgeLabel X)}
    (hnd : NoDupVars (ls₁ ++ ls₂)) :
    (testedVars (ls₁ ++ ls₂)).card = (testedVars ls₁).card + (testedVars ls₂).card := by
  have hdisj := (noDupVars_append.mp hnd).2.2
  rw [testedVars_append, card_union_of_disjoint hdisj]

private theorem testedVars_cons_free {X : Type} (ls : List (EdgeLabel X)) :
    testedVars (EdgeLabel.free :: ls) = testedVars ls := by
  simp [testedVars, EdgeLabel.varSet]

private theorem card_testedVars_cons_lit {X : Type} {x : X} {b : Bool} {ls : List (EdgeLabel X)}
    (hnd : NoDupVars (EdgeLabel.lit x b :: ls)) :
    (testedVars (EdgeLabel.lit x b :: ls)).card = (testedVars ls).card + 1 := by
  have hnot : x ∉ testedVars ls := hnd.1
  simp only [testedVars, EdgeLabel.varSet, singleton_union]
  exact card_insert_of_notMem hnot

/-- Split a read-once path at an intermediate state so that the prefix tests
exactly `k` variables. -/
theorem NBPPath.split_testedVars {S X : Type} {edge : S → EdgeLabel X → S → Prop}
    {u v : S} {ls : List (EdgeLabel X)} (p : NBPPath edge u v ls)
    (hnd : NoDupVars ls) {k : ℕ} (hk : k ≤ (testedVars ls).card) :
    ∃ (w : S) (ls₁ ls₂ : List (EdgeLabel X)),
      NBPPath edge u w ls₁ ∧ NBPPath edge w v ls₂ ∧
      ls = ls₁ ++ ls₂ ∧ (testedVars ls₁).card = k := by
  induction p generalizing k with
  | nil u =>
    simp only [testedVars, card_empty, Nat.le_zero] at hk
    subst hk
    exact ⟨u, [], [], .nil u, .nil u, rfl, by simp [testedVars]⟩
  | @cons u v' w ℓ ls' he rest ih =>
    cases k with
    | zero =>
      exact ⟨u, [], ℓ :: ls', .nil u, .cons he rest, rfl, by simp [testedVars]⟩
    | succ k' =>
      cases ℓ with
      | free =>
        rw [testedVars_cons_free] at hk
        obtain ⟨mid, ls₁, ls₂, p₁, p₂, heq, hcard⟩ := ih hnd hk
        refine ⟨mid, .free :: ls₁, ls₂, .cons he p₁, p₂, by simp [heq], ?_⟩
        rwa [testedVars_cons_free]
      | lit x b =>
        rw [card_testedVars_cons_lit hnd] at hk
        have hk' : k' ≤ (testedVars ls').card := Nat.le_of_succ_le_succ hk
        obtain ⟨mid, ls₁, ls₂, p₁, p₂, heq, hcard⟩ := ih hnd.2 hk'
        have hnot : x ∉ testedVars ls₁ := by
          intro hx
          apply hnd.1
          rw [heq, testedVars_append]
          exact mem_union_left _ hx
        refine ⟨mid, .lit x b :: ls₁, ls₂, .cons he p₁, p₂, by simp [heq], ?_⟩
        simp only [testedVars, EdgeLabel.varSet, singleton_union]
        rw [card_insert_of_notMem hnot, hcard]

/-- Concatenation of `m + 1` path segments. -/
def concatSegs {X : Type} : {m : ℕ} → (Fin (m + 1) → List (EdgeLabel X)) → List (EdgeLabel X)
  | 0, segs => segs 0
  | _ + 1, segs => segs 0 ++ concatSegs (fun i => segs i.succ)

theorem testedVars_concatSegs {X : Type} :
    {m : ℕ} → (segs : Fin (m + 1) → List (EdgeLabel X)) →
    testedVars (concatSegs segs) = univ.biUnion (fun i => testedVars (segs i))
  | 0, segs => by
    ext x
    simp [concatSegs]
  | m + 1, segs => by
    simp only [concatSegs, testedVars_append, testedVars_concatSegs]
    ext x
    simp only [mem_union, mem_biUnion, mem_univ, true_and, Fin.exists_fin_succ]

theorem satisfiesPath_concatSegs {X : Type} {f : X → Bool} :
    {m : ℕ} → {segs : Fin (m + 1) → List (EdgeLabel X)} →
    (SatisfiesPath f (concatSegs segs) ↔ ∀ i, SatisfiesPath f (segs i))
  | 0, segs => by
    simp [concatSegs, Fin.forall_fin_one]
  | m + 1, segs => by
    simp only [concatSegs, satisfiesPath_append, satisfiesPath_concatSegs, Fin.forall_fin_succ]

/-- Cut a read-once path into `m + 1` contiguous segments when its tested-variable count
lies in `[(m + 1) * B, (m + 2) * B)`. Every segment tests between `B` and `2 * B - 1`
variables (and hence at most `3 * B`). -/
theorem NBPPath.cut_segments {S X : Type} {edge : S → EdgeLabel X → S → Prop}
    {B : ℕ} (hB : 0 < B) :
    ∀ (m : ℕ) {u v : S} {ls : List (EdgeLabel X)},
      NBPPath edge u v ls → NoDupVars ls →
      (m + 1) * B ≤ (testedVars ls).card →
      (testedVars ls).card < (m + 2) * B →
      ∃ (states : Fin (m + 2) → S) (segs : Fin (m + 1) → List (EdgeLabel X)),
        states 0 = u ∧
        states (Fin.last (m + 1)) = v ∧
        (∀ i, NBPPath edge (states i.castSucc) (states i.succ) (segs i)) ∧
        concatSegs segs = ls ∧
        (∀ i, B ≤ (testedVars (segs i)).card ∧ (testedVars (segs i)).card < 2 * B)
  | 0, u, v, ls, p, _, hlo, hhi => by
    refine ⟨Fin.cons u (fun _ => v), fun _ => ls, rfl, rfl, ?_, rfl, ?_⟩
    · intro i
      have hi : i = 0 := Fin.eq_zero i
      subst hi
      exact p
    · intro i
      exact ⟨by simpa using hlo, by simpa using hhi⟩
  | m + 1, u, v, ls, p, hnd, hlo, hhi => by
    have hBle : B ≤ (testedVars ls).card := by nlinarith
    obtain ⟨w, ls₁, ls₂, p₁, p₂, heq, hcard₁⟩ := p.split_testedVars hnd hBle
    have hnd_app : NoDupVars (ls₁ ++ ls₂) := heq ▸ hnd
    have hnd₂ : NoDupVars ls₂ := (noDupVars_append.mp hnd_app).2.1
    have hsum : (testedVars ls).card = B + (testedVars ls₂).card := by
      rw [heq, card_testedVars_append hnd_app, hcard₁]
    have hlo₂ : (m + 1) * B ≤ (testedVars ls₂).card := by nlinarith
    have hhi₂ : (testedVars ls₂).card < (m + 2) * B := by nlinarith
    obtain ⟨states', segs', hsrc', hsink', hseg', hcat', hbounds'⟩ :=
      NBPPath.cut_segments hB m p₂ hnd₂ hlo₂ hhi₂
    refine ⟨Fin.cons u states', Fin.cons ls₁ segs', rfl, ?_, ?_, ?_, ?_⟩
    · rw [← Fin.succ_last, Fin.cons_succ]
      exact hsink'
    · intro i
      refine Fin.cases ?_ ?_ i
      · simpa [hsrc'] using p₁
      · intro j
        simpa using hseg' j
    · simp only [concatSegs, Fin.cons_zero, Fin.cons_succ]
      rw [hcat', ← heq]
    · intro i
      refine Fin.cases ?_ ?_ i
      · simp only [Fin.cons_zero, hcard₁]
        exact ⟨le_rfl, by omega⟩
      · intro j
        simpa using hbounds' j

namespace ReadOnceNBP
variable {S X : Type} (P : ReadOnceNBP S X)

/-- A cut of a `src`-to-`sink` path of `P` into `m + 1` contiguous segments. -/
structure PathCut (m : ℕ) where
  states : Fin (m + 2) → S
  segs : Fin (m + 1) → List (EdgeLabel X)
  src_eq : states 0 = P.src
  sink_eq : states (Fin.last (m + 1)) = P.sink
  seg_path : ∀ i, P.Path (states i.castSucc) (states i.succ) (segs i)

/-- Every canonical fragment mask has size at most the segment's tested-variable count
plus the number of untested variables on the full path. -/
theorem card_pathFragMask_le [Fintype X] {m : ℕ} (cut : P.PathCut m) (i : Fin (m + 1)) :
    (P.pathFragMask cut.states i).card ≤
      (testedVars (cut.segs i)).card +
        (Fintype.card X - (testedVars (concatSegs cut.segs)).card) := by
  have hsub : ∀ j, testedVars (cut.segs j) ⊆ P.pathFragMask cut.states j :=
    P.testedVars_subset_pathFragMask cut.states cut.segs cut.src_eq cut.sink_eq cut.seg_path
  have hdisj_mask := P.pathFragMask_disjoint cut.states cut.segs cut.seg_path
  have hcover := P.pathFragMask_cover cut.states cut.src_eq
  have hsum_mask : ∑ j : Fin (m + 1), (P.pathFragMask cut.states j).card = Fintype.card X := by
    rw [← card_biUnion (fun a _ b _ hab => hdisj_mask hab), hcover, card_univ]
  have hdisj_seg : Pairwise (fun a b : Fin (m + 1) =>
      Disjoint (testedVars (cut.segs a)) (testedVars (cut.segs b))) :=
    fun a b hab => (hdisj_mask hab).mono (hsub a) (hsub b)
  have hsum_seg : ∑ j : Fin (m + 1), (testedVars (cut.segs j)).card =
      (testedVars (concatSegs cut.segs)).card := by
    rw [testedVars_concatSegs, card_biUnion (fun a _ b _ hab => hdisj_seg hab)]
  have hsplit : ∀ j : Fin (m + 1),
      (P.pathFragMask cut.states j).card =
        (testedVars (cut.segs j)).card +
          (P.pathFragMask cut.states j \ testedVars (cut.segs j)).card := by
    intro j
    rw [Nat.add_comm, card_sdiff_add_card_eq_card (hsub j)]
  have hsum_split :
      Fintype.card X =
        (testedVars (concatSegs cut.segs)).card +
          ∑ j : Fin (m + 1), (P.pathFragMask cut.states j \ testedVars (cut.segs j)).card := by
    rw [← hsum_mask, ← hsum_seg, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => hsplit j
  have hle_sum :
      (P.pathFragMask cut.states i \ testedVars (cut.segs i)).card ≤
        ∑ j : Fin (m + 1), (P.pathFragMask cut.states j \ testedVars (cut.segs j)).card :=
    single_le_sum (f := fun j => (P.pathFragMask cut.states j \ testedVars (cut.segs j)).card)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
  have hi := hsplit i
  omega

/-- Path-cutting theorem (Paper.typ Section 5, "Paths"):
an accepting path of a syntactic `ReadOnceNBP S X` testing at least `B` variables
cuts into `m + 1 = (testedVars ls).card / B` contiguous segments with `B`..`3B` tests
and canonical fragment masks of size between `B` and `3 * B + O` (in fact `≤ 2 * B + O`),
where `O = Fintype.card X - (testedVars ls).card`. -/
theorem cut_accepting_path [Fintype X] {B : ℕ} (hB : 0 < B)
    {f : X → Bool} {ls : List (EdgeLabel X)}
    (hpath : P.Path P.src P.sink ls) (hsat : SatisfiesPath f ls)
    (hL : B ≤ (testedVars ls).card) :
    let m := (testedVars ls).card / B - 1
    let O := Fintype.card X - (testedVars ls).card
    ∃ cut : P.PathCut m,
      concatSegs cut.segs = ls ∧
      (m + 1) * B ≤ (testedVars ls).card ∧
      (testedVars ls).card < (m + 2) * B ∧
      (∀ i, SatisfiesPath f (cut.segs i)) ∧
      (∀ i, B ≤ (testedVars (cut.segs i)).card ∧ (testedVars (cut.segs i)).card ≤ 3 * B) ∧
      (∀ i, B ≤ (P.pathFragMask cut.states i).card ∧
        (P.pathFragMask cut.states i).card ≤ 3 * B + O) := by
  intro m O
  have hpos : 1 ≤ (testedVars ls).card / B := Nat.div_pos hL hB
  have hm_succ : m + 1 = (testedVars ls).card / B := Nat.sub_add_cancel hpos
  have hlo : (m + 1) * B ≤ (testedVars ls).card := by
    rw [hm_succ, Nat.mul_comm]
    exact Nat.mul_div_le _ _
  have hhi : (testedVars ls).card < (m + 2) * B := by
    have : m + 2 = (testedVars ls).card / B + 1 := by omega
    rw [this, Nat.mul_comm]
    exact Nat.lt_mul_div_succ _ hB
  have hnd : NoDupVars ls := P.readOnce ls hpath
  obtain ⟨states, segs, hsrc, hsink, hseg, hcat, hbounds⟩ :=
    NBPPath.cut_segments hB m hpath hnd hlo hhi
  let cut : P.PathCut m := ⟨states, segs, hsrc, hsink, hseg⟩
  refine ⟨cut, hcat, hlo, hhi, ?_, ?_, ?_⟩
  · exact satisfiesPath_concatSegs.mp (hcat ▸ hsat)
  · intro i
    exact ⟨(hbounds i).1, by have := (hbounds i).2; dsimp [cut]; omega⟩
  · intro i
    have hsub := P.testedVars_subset_pathFragMask states segs hsrc hsink hseg i
    have hcard_lo : B ≤ (P.pathFragMask cut.states i).card :=
      (hbounds i).1.trans (card_le_card hsub)
    have hcard_hi : (P.pathFragMask cut.states i).card ≤ 3 * B + O := by
      have h1 := P.card_pathFragMask_le cut i
      rw [hcat] at h1
      have h2 := (hbounds i).2
      dsimp [cut] at h1 ⊢
      omega
    exact ⟨hcard_lo, hcard_hi⟩

/-- Subcube omission bound: an accepting path of `P` certifies a subcube of size
`2 ^ (Fintype.card X - (testedVars ls).card)` inside `allowed`. -/
theorem omitted_pow_le_card [Fintype X] {allowed : Finset (X → Bool)}
    (sound : ∀ g, P.Accepts g → g ∈ allowed)
    {f : X → Bool} {ls : List (EdgeLabel X)}
    (hpath : P.Path P.src P.sink ls) (hsat : SatisfiesPath f ls) :
    2 ^ (Fintype.card X - (testedVars ls).card) ≤ allowed.card := by
  let U : Finset X := (testedVars ls)ᶜ
  let fill : (↥U → Bool) → (X → Bool) := fun φ x =>
    if hx : x ∈ U then φ ⟨x, hx⟩ else f x
  have hinj : Function.Injective fill := by
    intro φ ψ hEq
    funext ⟨x, hx⟩
    have := congrFun hEq x
    simpa [fill, hx] using this
  have hmem : ∀ φ, fill φ ∈ allowed := by
    intro φ
    apply sound
    refine ⟨ls, hpath, ?_⟩
    exact (satisfiesPath_congr fun x hx => by
      have hnot : x ∉ U := by simp [U, hx]
      simp [fill, hnot]).mpr hsat
  have hsub : univ.image fill ⊆ allowed := by
    intro g hg
    obtain ⟨φ, _, rfl⟩ := mem_image.mp hg
    exact hmem φ
  have hcard : (univ.image fill).card ≤ allowed.card := card_le_card hsub
  rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_coe, card_compl] at hcard
  exact hcard

/-- If `allowed.card < 2 ^ (O + 1)`, every accepting path omits at most `O` variables. -/
theorem omitted_le_of_card_lt [Fintype X] {allowed : Finset (X → Bool)} {O : ℕ}
    (sound : ∀ g, P.Accepts g → g ∈ allowed)
    (hallow : allowed.card < 2 ^ (O + 1))
    {f : X → Bool} {ls : List (EdgeLabel X)}
    (hpath : P.Path P.src P.sink ls) (hsat : SatisfiesPath f ls) :
    Fintype.card X - (testedVars ls).card ≤ O := by
  have hpow := (P.omitted_pow_le_card sound hpath hsat).trans_lt hallow
  exact Nat.lt_succ_iff.mp ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow)

end ReadOnceNBP

/-! ## Section 2: Path Splicing and End-to-End `ReadOnceNBP` Lower Bound -/

/-- The linear path tree on `m + 1` vertices: edge `e` connects `e.castSucc` to `e.succ`. -/
def pathTree (m : ℕ) : Tree m where
  parent e := e.castSucc
  earlier _ := Fin.castSucc_lt_succ

/-- Assemble the sequence of `m + 2` cut states from a compatible tuple `w` of donors. -/
private def splicedStates {S X A : Type} {m : ℕ} (P : ReadOnceNBP S X)
    (cut : A → P.PathCut m) (w : Fin (m + 1) → A) : Fin (m + 2) → S :=
  fun k =>
    if hk : k.val < m + 1 then
      (cut (w ⟨k.val, hk⟩)).states k
    else
      P.sink

private theorem splicedStates_zero {S X A : Type} {m : ℕ} (P : ReadOnceNBP S X)
    (cut : A → P.PathCut m) (w : Fin (m + 1) → A) :
    splicedStates P cut w 0 = P.src := by
  simp [splicedStates, (cut (w 0)).src_eq]

private theorem splicedStates_last {S X A : Type} {m : ℕ} (P : ReadOnceNBP S X)
    (cut : A → P.PathCut m) (w : Fin (m + 1) → A) :
    splicedStates P cut w (Fin.last (m + 1)) = P.sink := by
  simp [splicedStates]

private theorem splicedStates_castSucc {S X A : Type} {m : ℕ} (P : ReadOnceNBP S X)
    (cut : A → P.PathCut m) (w : Fin (m + 1) → A) (i : Fin (m + 1)) :
    splicedStates P cut w i.castSucc = (cut (w i)).states i.castSucc := by
  simp [splicedStates, i.isLt]

private theorem splicedStates_succ {S X A : Type} {m : ℕ} (P : ReadOnceNBP S X)
    (cut : A → P.PathCut m) (w : Fin (m + 1) → A)
    (hcompat : Compatible (pathTree m) (fun e a => (cut a).states e.castSucc.succ) w)
    (i : Fin (m + 1)) :
    splicedStates P cut w i.succ = (cut (w i)).states i.succ := by
  unfold splicedStates
  split_ifs with hlt
  · have hi : i.val < m := by simp at hlt; omega
    let e : Fin m := ⟨i.val, hi⟩
    have he_cast : e.castSucc = i := by ext; rfl
    have he_succ : (⟨i.succ.val, hlt⟩ : Fin (m + 1)) = e.succ := by ext; simp [e]
    have hidx : i.succ = e.castSucc.succ := by rw [he_cast]
    rw [he_succ, hidx]
    have hc := hcompat e
    simp only [pathTree] at hc
    rw [hc, he_cast]
  · have hi_last : i.succ = Fin.last (m + 1) := by
      ext
      simp only [Fin.val_succ, Fin.val_last] at hlt ⊢
      have := i.isLt
      omega
    rw [hi_last, (cut (w i)).sink_eq]

private theorem pathFragMask_splicedStates {S X A : Type} [Fintype X] {m : ℕ}
    (P : ReadOnceNBP S X) (cut : A → P.PathCut m) (w : Fin (m + 1) → A)
    (hcompat : Compatible (pathTree m) (fun e a => (cut a).states e.castSucc.succ) w)
    (i : Fin (m + 1)) :
    P.pathFragMask (splicedStates P cut w) i = P.pathFragMask (cut (w i)).states i := by
  unfold ReadOnceNBP.pathFragMask ReadOnceNBP.cutVars
  rw [splicedStates_castSucc P cut w i, splicedStates_succ P cut w hcompat i]

/-- Splice bound for a fixed fragment count `m` on a syntactic `ReadOnceNBP S X`. -/
theorem nbp_splice_bound_fixed_m {S X A : Type} [Fintype X] [Fintype S] [Nonempty X]
    {m q U : ℕ} (P : ReadOnceNBP S X)
    (f : A → X → Bool) (cut : A → P.PathCut m)
    (s : Finset A) (allowed : Finset (X → Bool)) (l : ℕ)
    (hq : 1 ≤ q) (hU : 1 ≤ U)
    (hsat : ∀ a ∈ s, ∀ i, SatisfiesPath (f a) ((cut a).segs i))
    (coh : ∀ a ∈ s, ∀ b ∈ s, a ≠ b →
      (2 : ℤ) * (U : ℤ) ^ 2 * |dot univ (f a) (f b)| ≤ Fintype.card X)
    (small : ∀ a ∈ s, ∀ i, q ^ 2 * (P.pathFragMask (cut a).states i).card ≤
      U ^ 2 * Fintype.card X)
    (large : ∀ a ∈ s, ∀ i, (2 * (m + 1) + 2) * Fintype.card X <
      q * (P.pathFragMask (cut a).states i).card)
    (sound : ∀ g, P.Accepts g → g ∈ allowed) :
    s.card * l ^ m ≤ (2 * ((m + 1) * (2 * U ^ 2)) + 1) *
      (allowed.card * (m + 1) ^ (m + 1) + m * Fintype.card S * l * l ^ m) := by
  let lab : Fin m → A → S := fun e a => (cut a).states e.castSucc.succ
  let mask : Fin (m + 1) → A → Finset X := fun i a => P.pathFragMask (cut a).states i
  refine tree_splice_bound (pathTree m) lab f mask s allowed l hq hU coh small ?_
  intro w hw hcompat
  let ws := splicedStates P cut w
  let wsegs : Fin (m + 1) → List (EdgeLabel X) := fun i => (cut (w i)).segs i
  have hsrc : ws 0 = P.src := splicedStates_zero P cut w
  have hsink : ws (Fin.last (m + 1)) = P.sink := splicedStates_last P cut w
  have hseg : ∀ i, P.Path (ws i.castSucc) (ws i.succ) (wsegs i) := fun i => by
    change P.Path (splicedStates P cut w i.castSucc) (splicedStates P cut w i.succ) _
    rw [splicedStates_castSucc P cut w i, splicedStates_succ P cut w hcompat i]
    exact (cut (w i)).seg_path i
  have hmask_eq : ∀ i, mask i (w i) = P.pathFragMask ws i := fun i =>
    (pathFragMask_splicedStates P cut w hcompat i).symm
  have hdisj := P.pathFragMask_disjoint ws wsegs hseg
  have hcover := P.pathFragMask_cover ws hsrc
  let partOf : X → Fin (m + 1) := fun x =>
    (mem_biUnion.mp (hcover ▸ mem_univ x)).choose
  have hmem_partOf : ∀ x, x ∈ P.pathFragMask ws (partOf x) := fun x =>
    (mem_biUnion.mp (hcover ▸ mem_univ x)).choose_spec.2
  have hpartOf_eq : ∀ i x, x ∈ P.pathFragMask ws i → partOf x = i := by
    intro i x hx
    by_contra hne
    exact disjoint_left.mp (hdisj hne) (hmem_partOf x) hx
  let h : X → Bool := fun x => f (w (partOf x)) x
  have hagrees : ∀ i, ∀ x ∈ P.pathFragMask ws i, h x = f (w i) x := by
    intro i x hx
    simp only [h, hpartOf_eq i x hx]
  have hacc : P.Accepts h :=
    P.path_splice_accepts ws wsegs hsrc hsink hseg (fun i => f (w i))
      (fun i => hsat (w i) (hw i) i) h hagrees
  refine ⟨h, sound h hacc, hw, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    rw [hmask_eq i, hmask_eq j]
    exact hdisj hij
  · intro i x hx
    rw [hmask_eq i] at hx
    exact hagrees i x hx
  · have hcov' : (univ.biUnion fun i => mask i (w i)) = univ := by
      simp_rw [hmask_eq]
      exact hcover
    simp [hcov']
  · intro i
    simpa only [Fintype.card_fin] using large (w i) (hw i) i

/-- General finite lower bound for any syntactic `ReadOnceNBP S X` accepting a
coherent family `Z` inside `allowed`. -/
theorem nbp_lower_bound {S X : Type} [Fintype X] [Fintype S] [Nonempty X]
    {U B O q : ℕ} (P : ReadOnceNBP S X)
    (Z allowed : Finset (X → Bool))
    (hZ : Z.Nonempty)
    (hU : 1 ≤ U) (hB : 0 < B) (hq : 1 ≤ q)
    (hBO : 2 * B + O ≤ Fintype.card X)
    (hsmall : q ^ 2 * (3 * B + O) ≤ U ^ 2 * Fintype.card X)
    (hlarge : (2 * (Fintype.card X / B) + 2) * Fintype.card X < q * B)
    (hallow : allowed.card < 2 ^ (O + 1))
    (coh : ∀ f ∈ Z, ∀ g ∈ Z, f ≠ g →
      (2 : ℤ) * (U : ℤ) ^ 2 * |dot univ f g| ≤ Fintype.card X)
    (sound : ∀ f, P.Accepts f → f ∈ allowed)
    (accepts : ∀ f ∈ Z, P.Accepts f) :
    ∃ m : ℕ, (Fintype.card X - O) / B ≤ m + 1 ∧
      m + 1 ≤ Fintype.card X / B ∧
      1 ≤ m ∧
      Z.card ^ (m + 1) ≤
        (Fintype.card X / B) ^ (m + 1) *
        (4 * (2 * ((m + 1) * (2 * U ^ 2)) + 1) * (m + 1) * Fintype.card S) ^ m *
        (2 * (2 * ((m + 1) * (2 * U ^ 2)) + 1) * (allowed.card * (m + 1) ^ (m + 1))) := by
  let lsOf : (X → Bool) → List (EdgeLabel X) := fun f =>
    if hf : P.Accepts f then hf.choose else []
  have hlsOf : ∀ f ∈ Z, P.Path P.src P.sink (lsOf f) ∧ SatisfiesPath f (lsOf f) := by
    intro f hf
    have hacc := accepts f hf
    simpa only [lsOf, dite_eq_left hacc] using hacc.choose_spec
  let mOf : (X → Bool) → ℕ := fun f => (testedVars (lsOf f)).card / B - 1
  let M : Finset ℕ := Icc ((Fintype.card X - O) / B - 1) (Fintype.card X / B - 1)
  have hmOf_mem : ∀ f ∈ Z, mOf f ∈ M := by
    intro f hf
    obtain ⟨hpath, hsat⟩ := hlsOf f hf
    have homit := P.omitted_le_of_card_lt sound hallow hpath hsat
    have hlo : Fintype.card X - O ≤ (testedVars (lsOf f)).card := by omega
    have hhi : (testedVars (lsOf f)).card ≤ Fintype.card X := card_le_univ _
    exact mem_Icc.mpr ⟨Nat.sub_le_sub_right (Nat.div_le_div_right hlo) 1,
      Nat.sub_le_sub_right (Nat.div_le_div_right hhi) 1⟩
  have hM_nonempty : M.Nonempty := by
    obtain ⟨f₀, hf₀⟩ := hZ
    exact ⟨mOf f₀, hmOf_mem f₀ hf₀⟩
  obtain ⟨m, hmM, hmax⟩ := exists_max_image M (fun k => (Z.filter (fun f => mOf f = k)).card)
    hM_nonempty
  let Z' := Z.filter (fun f => mOf f = m)
  have hZ_le : Z.card ≤ M.card * Z'.card := by
    calc
      Z.card = ∑ k ∈ M, (Z.filter (fun f => mOf f = k)).card :=
        card_eq_sum_card_fiberwise hmOf_mem
      _ ≤ ∑ _k ∈ M, Z'.card := sum_le_sum fun k hk => hmax k hk
      _ = M.card * Z'.card := by simp
  have hlo_div : 2 ≤ (Fintype.card X - O) / B := by
    have : 2 * B ≤ Fintype.card X - O := by omega
    exact (Nat.le_div_iff_mul_le hB).mpr this
  have hM_card : M.card ≤ Fintype.card X / B := by
    simp only [M, Nat.card_Icc]
    have h1 : (Fintype.card X - O) / B ≤ Fintype.card X / B :=
      Nat.div_le_div_right (Nat.sub_le _ _)
    omega
  have hm_lo : (Fintype.card X - O) / B ≤ m + 1 := by
    have := (mem_Icc.mp hmM).1
    omega
  have hm_hi : m + 1 ≤ Fintype.card X / B := by
    have := (mem_Icc.mp hmM).2
    have h1 : (Fintype.card X - O) / B ≤ Fintype.card X / B :=
      Nat.div_le_div_right (Nat.sub_le _ _)
    omega
  have hm_pos : 1 ≤ m := by omega
  have hZ'_le : Z.card ≤ (Fintype.card X / B) * Z'.card :=
    hZ_le.trans (Nat.mul_le_mul_right _ hM_card)
  -- Extract a `PathCut m` for each witness in `Z'`
  have hcut_ex : ∀ f ∈ Z', ∃ cut : P.PathCut m,
      (∀ i, SatisfiesPath f (cut.segs i)) ∧
      (∀ i, B ≤ (P.pathFragMask cut.states i).card ∧
        (P.pathFragMask cut.states i).card ≤ 3 * B + O) := by
    intro f hf
    have hfZ : f ∈ Z := (mem_filter.mp hf).1
    have hmf : mOf f = m := (mem_filter.mp hf).2
    obtain ⟨hpath, hsat⟩ := hlsOf f hfZ
    have homit := P.omitted_le_of_card_lt sound hallow hpath hsat
    have hL : B ≤ (testedVars (lsOf f)).card := by omega
    obtain ⟨cut, _, _, _, hsat', _, hmask⟩ := P.cut_accepting_path hB hpath hsat hL
    have hmeq : (testedVars (lsOf f)).card / B - 1 = m := hmf
    refine ⟨hmeq ▸ cut, ?_, ?_⟩
    · subst hmeq; exact hsat'
    · subst hmeq
      intro i
      exact ⟨(hmask i).1, (hmask i).2.trans (Nat.add_le_add_left homit _)⟩
  -- Pick a dummy `PathCut m` for elements outside `Z'`
  have hZ'_pos : 0 < Z'.card := by
    by_contra h0
    have hz : Z'.card = 0 := Nat.eq_zero_of_not_pos h0
    rw [hz, mul_zero] at hZ'_le
    exact absurd hZ'_le (not_le_of_gt hZ.card_pos)
  obtain ⟨f₀, hf₀⟩ := card_pos.mp hZ'_pos
  obtain ⟨cut₀, _, _⟩ := hcut_ex f₀ hf₀
  let cut : (X → Bool) → P.PathCut m := fun f =>
    if hf : f ∈ Z' then (hcut_ex f hf).choose else cut₀
  have hcut_spec : ∀ f ∈ Z',
      (∀ i, SatisfiesPath f ((cut f).segs i)) ∧
      (∀ i, B ≤ (P.pathFragMask (cut f).states i).card ∧
        (P.pathFragMask (cut f).states i).card ≤ 3 * B + O) := by
    intro f hf
    simpa only [cut, dite_eq_left hf] using (hcut_ex f hf).choose_spec
  have hsplice : ∀ l : ℕ, 1 ≤ l →
      Z'.card * l ^ m ≤ (2 * ((m + 1) * (2 * U ^ 2)) + 1) *
        (allowed.card * (m + 1) ^ (m + 1) + m * Fintype.card S * l * l ^ m) := by
    intro l _
    refine nbp_splice_bound_fixed_m P id cut Z' allowed l hq hU
      (fun f hf => (hcut_spec f hf).1)
      (fun a ha b hb hne => coh a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne)
      (fun f hf i =>
        (Nat.mul_le_mul_left _ ((hcut_spec f hf).2 i).2).trans hsmall)
      (fun f hf i => ?_)
      sound
    calc
      (2 * (m + 1) + 2) * Fintype.card X
        ≤ (2 * (Fintype.card X / B) + 2) * Fintype.card X :=
          Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hm_hi) 2)
      _ < q * B := hlarge
      _ ≤ q * (P.pathFragMask (cut f).states i).card :=
          Nat.mul_le_mul_left q ((hcut_spec f hf).2 i).1
  have hS_pos : 1 ≤ Fintype.card S := Fintype.card_pos_iff.mpr ⟨P.src⟩
  have hZ'_sub : Z'.card ≤ allowed.card := by
    apply card_le_card
    intro f hf
    exact sound f (accepts f (mem_filter.mp hf).1)
  have hpow := splice_power_bound (by omega : 1 ≤ 2 * ((m + 1) * (2 * U ^ 2)) + 1)
    hm_pos hS_pos hZ'_sub hsplice
  refine ⟨m, hm_lo, hm_hi, hm_pos, ?_⟩
  calc
    Z.card ^ (m + 1)
      ≤ ((Fintype.card X / B) * Z'.card) ^ (m + 1) := Nat.pow_le_pow_left hZ'_le _
    _ = (Fintype.card X / B) ^ (m + 1) * Z'.card ^ (m + 1) := mul_pow _ _ _
    _ ≤ _ := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ hpow

private theorem address_nonempty {g L r h X Y d Q : ℕ}
    (P_pad : Type) [Nonempty P_pad] (H : Budget g L r h X Y d Q) :
    Nonempty (Address X Y P_pad) := by
  have hQ : 0 < Q := H.positive
  have hh : 0 < h := Nat.pos_of_ne_zero fun e => by simpa [e] using H.marks
  have hl : 0 < L := H.columns
  have hx : 0 < X := lt_of_lt_of_le (by positivity) H.windows
  have hy : 0 < Y := lt_of_lt_of_le (by positivity) H.seeds
  exact ⟨((⟨0, hx⟩, ⟨0, hy⟩), Classical.arbitrary P_pad)⟩

/-- End-to-end finite syntactic `ReadOnceNBP` size lower bound: any syntactic
read-once NBP accepting all `witnessCost`-computable functions from
`addressBank X Y w u P_pad` while staying inside `allowed` satisfies the explicit
lower bound on `Fintype.card S`. No unproved coherence or omission hypothesis remains. -/
theorem nbp_lower_charged {g L r h X Y d Q w u t : ℕ}
    (P_pad S : Type) [Fintype P_pad] [Nonempty P_pad] [Fintype S]
    (H : Budget g L r h X Y d Q)
    (hx : X ≤ 2 ^ w) (hy : Y ≤ 2 ^ u) (hl : L ≤ 2 ^ t)
    (B O q : ℕ)
    (hB : 0 < B) (hq : 1 ≤ q)
    (hBO : 2 * B + O ≤ Fintype.card (Address X Y P_pad))
    (hsmall : q ^ 2 * (3 * B + O) ≤ Q ^ 2 * Fintype.card (Address X Y P_pad))
    (hlarge : (2 * (Fintype.card (Address X Y P_pad) / B) + 2) *
      Fintype.card (Address X Y P_pad) < q * B)
    (allowed : Finset (Address X Y P_pad → Bool))
    (hallow : allowed.card < 2 ^ (O + 1))
    (P : ReadOnceNBP S (Address X Y P_pad))
    (sound : ∀ f, P.Accepts f → f ∈ allowed)
    (covers : ∀ f, Cost (addressBank X Y w u P_pad) (witnessCost g L r h X Y w u t) {f} →
      P.Accepts f) :
    ∃ m : ℕ, (Fintype.card (Address X Y P_pad) - O) / B ≤ m + 1 ∧
      m + 1 ≤ Fintype.card (Address X Y P_pad) / B ∧
      1 ≤ m ∧
      2 ^ (h * r * (g * L) * (m + 1)) ≤
        (Fintype.card (Address X Y P_pad) / B) ^ (m + 1) *
        (4 * (2 * ((m + 1) * (2 * Q ^ 2)) + 1) * (m + 1) * Fintype.card S) ^ m *
        (2 * (2 * ((m + 1) * (2 * Q ^ 2)) + 1) * (allowed.card * (m + 1) ^ (m + 1))) *
        2 ^ ((g * L + h * r * d) * (m + 1)) := by
  let _ : Nonempty (Address X Y P_pad) := address_nonempty P_pad H
  obtain ⟨Z, zcard, zcost, zcoh⟩ := charged_witness P_pad H hx hy hl
  have hZpos : 0 < Z.card := by
    by_contra hz
    have h0 : Z.card = 0 := Nat.eq_zero_of_not_pos hz
    rw [h0, zero_mul] at zcard
    exact absurd zcard (not_le_of_gt (Nat.two_pow_pos _))
  obtain ⟨m, hm_lo, hm_hi, hm_pos, hbound⟩ :=
    nbp_lower_bound P Z allowed (card_pos.mp hZpos) H.positive hB hq
      hBO hsmall hlarge hallow zcoh sound (fun f hf => covers f (zcost f hf))
  refine ⟨m, hm_lo, hm_hi, hm_pos, ?_⟩
  calc
    2 ^ (h * r * (g * L) * (m + 1))
      = (2 ^ (h * r * (g * L))) ^ (m + 1) := by rw [pow_mul]
    _ ≤ (Z.card * 2 ^ (g * L + h * r * d)) ^ (m + 1) := Nat.pow_le_pow_left zcard _
    _ = Z.card ^ (m + 1) * 2 ^ ((g * L + h * r * d) * (m + 1)) := by rw [mul_pow, pow_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ hbound

#check ReadOnceNBP.cut_accepting_path
#check ReadOnceNBP.omitted_pow_le_card
#check nbp_splice_bound_fixed_m
#check nbp_lower_bound
#check nbp_lower_charged
#print axioms ReadOnceNBP.cut_accepting_path
#print axioms ReadOnceNBP.omitted_pow_le_card
#print axioms nbp_splice_bound_fixed_m
#print axioms nbp_lower_bound
#print axioms nbp_lower_charged
end
end AdaptiveMCSP
