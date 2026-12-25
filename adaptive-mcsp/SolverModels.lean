module

public import SpliceTree
public import Mathlib.Data.Finset.Max

@[expose] public section
namespace AdaptiveMCSP
open Finset Classical
noncomputable section

/-! ## Syntactic Read-Once Nondeterministic Branching Programs -/

/-- An edge label in a branching program is either a free (ε) transition
or a literal test on a variable. -/
inductive EdgeLabel (X : Type) where
  | free
  | lit (var : X) (val : Bool)
  deriving DecidableEq

namespace EdgeLabel
variable {X : Type}

def varSet : EdgeLabel X → Finset X
  | .free => ∅
  | .lit x _ => {x}

def eval (f : X → Bool) : EdgeLabel X → Prop
  | .free => True
  | .lit x b => f x = b

end EdgeLabel

/-- Variables syntactically tested along a sequence of edge labels. -/
def testedVars {X : Type} : List (EdgeLabel X) → Finset X
  | [] => ∅
  | ℓ :: ls => ℓ.varSet ∪ testedVars ls

/-- Every variable is tested at most once along the label list, irrespective of consistency. -/
def NoDupVars {X : Type} : List (EdgeLabel X) → Prop
  | [] => True
  | .free :: ls => NoDupVars ls
  | .lit x _ :: ls => x ∉ testedVars ls ∧ NoDupVars ls

/-- An assignment satisfies every literal test along a sequence of edge labels. -/
def SatisfiesPath {X : Type} (f : X → Bool) (ls : List (EdgeLabel X)) : Prop :=
  ∀ ℓ ∈ ls, ℓ.eval f

theorem testedVars_append {X : Type} (ls₁ ls₂ : List (EdgeLabel X)) :
    testedVars (ls₁ ++ ls₂) = testedVars ls₁ ∪ testedVars ls₂ := by
  induction ls₁ with
  | nil => simp [testedVars]
  | cons ℓ ls₁ ih => simp [testedVars, ih, union_assoc]

theorem noDupVars_append {X : Type} {ls₁ ls₂ : List (EdgeLabel X)} :
    NoDupVars (ls₁ ++ ls₂) ↔
      NoDupVars ls₁ ∧ NoDupVars ls₂ ∧ Disjoint (testedVars ls₁) (testedVars ls₂) := by
  induction ls₁ with
  | nil => simp [NoDupVars, testedVars]
  | cons ℓ ls₁ ih =>
    cases ℓ with
    | free =>
      simp only [List.cons_append, NoDupVars, testedVars, EdgeLabel.varSet, empty_union, ih]
    | lit x b =>
      simp only [List.cons_append, NoDupVars, testedVars, EdgeLabel.varSet, ih,
        testedVars_append, mem_union, not_or, disjoint_union_left, disjoint_singleton_left]
      tauto

theorem satisfiesPath_append {X : Type} {f : X → Bool} {ls₁ ls₂ : List (EdgeLabel X)} :
    SatisfiesPath f (ls₁ ++ ls₂) ↔ SatisfiesPath f ls₁ ∧ SatisfiesPath f ls₂ := by
  simp only [SatisfiesPath, List.mem_append, or_imp, forall_and]

theorem satisfiesPath_congr {X : Type} {f g : X → Bool} {ls : List (EdgeLabel X)}
    (h : ∀ x ∈ testedVars ls, f x = g x) : SatisfiesPath f ls ↔ SatisfiesPath g ls := by
  induction ls with
  | nil => simp [SatisfiesPath]
  | cons ℓ ls ih =>
    have hrest : ∀ x ∈ testedVars ls, f x = g x :=
      fun x hx => h x (mem_union_right _ hx)
    have hℓ : ℓ.eval f ↔ ℓ.eval g := by
      cases ℓ with
      | free => rfl
      | lit x b =>
        have hx : x ∈ testedVars (EdgeLabel.lit x b :: ls) :=
          mem_union_left _ (mem_singleton_self x)
        simp [EdgeLabel.eval, h x hx]
    simp only [SatisfiesPath, List.mem_cons, forall_eq_or_imp]
    exact and_congr hℓ (ih hrest)

/-- A directed path in a branching program with edge relation `edge`. -/
inductive NBPPath {S X : Type} (edge : S → EdgeLabel X → S → Prop) :
    S → S → List (EdgeLabel X) → Prop where
  | nil (u : S) : NBPPath edge u u []
  | cons {u v w : S} {ℓ : EdgeLabel X} {ls : List (EdgeLabel X)} :
      edge u ℓ v → NBPPath edge v w ls → NBPPath edge u w (ℓ :: ls)

theorem NBPPath.append {S X : Type} {edge : S → EdgeLabel X → S → Prop}
    {u v w : S} {ls₁ ls₂ : List (EdgeLabel X)}
    (p₁ : NBPPath edge u v ls₁) (p₂ : NBPPath edge v w ls₂) :
    NBPPath edge u w (ls₁ ++ ls₂) := by
  induction p₁ with
  | nil => exact p₂
  | cons he _ ih => exact .cons he (ih p₂)

/-- A syntactic read-once nondeterministic branching program DAG on state set `S`
and variable set `X` (Paper.typ Section 1). Paths from `src` to `sink` test each
variable at most once, irrespective of consistency. -/
structure ReadOnceNBP (S X : Type) where
  src : S
  sink : S
  edge : S → EdgeLabel X → S → Prop
  rank : S → ℕ
  acyclic : ∀ u ℓ v, edge u ℓ v → rank u < rank v
  readOnce : ∀ ls, NBPPath edge src sink ls → NoDupVars ls

namespace ReadOnceNBP
variable {S X : Type} (P : ReadOnceNBP S X)

abbrev Path := NBPPath P.edge

/-- A truth table `f` is accepted if some `src`-to-`sink` path is satisfied by `f`. -/
def Accepts (f : X → Bool) : Prop :=
  ∃ ls, P.Path P.src P.sink ls ∧ SatisfiesPath f ls

theorem path_rank_le {u v : S} {ls : List (EdgeLabel X)} (p : P.Path u v ls) :
    P.rank u ≤ P.rank v := by
  induction p with
  | nil => exact le_rfl
  | cons he _ ih => exact (P.acyclic _ _ _ he).le.trans ih

theorem path_self_nil {u : S} {ls : List (EdgeLabel X)} (p : P.Path u u ls) : ls = [] := by
  cases p with
  | nil => rfl
  | cons he rest =>
    have h1 := P.acyclic _ _ _ he
    have h2 := P.path_rank_le rest
    omega

/-- The union of variables tested on any prefix path from `src` to `u`. -/
def prefixVars [Fintype X] (u : S) : Finset X :=
  univ.filter fun x => ∃ ls, P.Path P.src u ls ∧ x ∈ testedVars ls

theorem mem_prefixVars [Fintype X] {u : S} {x : X} :
    x ∈ P.prefixVars u ↔ ∃ ls, P.Path P.src u ls ∧ x ∈ testedVars ls := by
  simp [prefixVars]

theorem prefixVars_src [Fintype X] : P.prefixVars P.src = ∅ := by
  ext x
  simp only [mem_prefixVars, notMem_empty, iff_false, not_exists, not_and]
  intro ls hpath
  rw [P.path_self_nil hpath]
  simp [testedVars]

theorem prefixVars_mono [Fintype X] {u v : S} {ls : List (EdgeLabel X)}
    (hseg : P.Path u v ls) : P.prefixVars u ⊆ P.prefixVars v := by
  intro x hx
  obtain ⟨p, hp, hxp⟩ := P.mem_prefixVars.mp hx
  refine P.mem_prefixVars.mpr ⟨p ++ ls, hp.append hseg, ?_⟩
  rw [testedVars_append]
  exact mem_union_left _ hxp

theorem testedVars_subset_prefixVars [Fintype X] {u v : S} {ls : List (EdgeLabel X)}
    (hreach : ∃ p, P.Path P.src u p) (hseg : P.Path u v ls) :
    testedVars ls ⊆ P.prefixVars v := by
  obtain ⟨p, hp⟩ := hreach
  intro x hx
  refine P.mem_prefixVars.mpr ⟨p ++ ls, hp.append hseg, ?_⟩
  rw [testedVars_append]
  exact mem_union_right _ hx

/-- Syntactic read-once ensures no variable tested on a prefix reaching `u` can be
tested again on a segment leaving `u` that can reach `sink`. -/
theorem disjoint_prefixVars_testedVars [Fintype X] {u v : S} {ls : List (EdgeLabel X)}
    (hseg : P.Path u v ls) (hsink : ∃ rs, P.Path v P.sink rs) :
    Disjoint (P.prefixVars u) (testedVars ls) := by
  obtain ⟨rs, hrs⟩ := hsink
  refine disjoint_left.mpr fun x hxu hxls => ?_
  obtain ⟨p, hp, hxp⟩ := P.mem_prefixVars.mp hxu
  have hfull : P.Path P.src P.sink ((p ++ ls) ++ rs) := (hp.append hseg).append hrs
  have hnd := (noDupVars_append.mp (P.readOnce _ hfull)).1
  exact disjoint_left.mp (noDupVars_append.mp hnd).2.2 hxp hxls

/-- Canonical cut-state variable set for a path cut into `m + 1` fragments:
`∅` at the source, `prefixVars` at interior cut states, and `univ` at the sink. -/
def cutVars [Fintype X] {m : ℕ} (states : Fin (m + 2) → S) (i : Fin (m + 2)) : Finset X :=
  if i = Fin.last (m + 1) then univ else P.prefixVars (states i)

/-- Canonical full-support mask of fragment `i` on a path cut into `m + 1` fragments. -/
def pathFragMask [Fintype X] {m : ℕ} (states : Fin (m + 2) → S) (i : Fin (m + 1)) : Finset X :=
  P.cutVars states i.succ \ P.cutVars states i.castSucc

theorem cutVars_zero [Fintype X] {m : ℕ} (states : Fin (m + 2) → S) (hsrc : states 0 = P.src) :
    P.cutVars states 0 = ∅ := by
  have hne : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := by
    intro h
    have := congrArg Fin.val h
    simp at this
  simp [cutVars, hne, hsrc, P.prefixVars_src]

theorem cutVars_last [Fintype X] {m : ℕ} (states : Fin (m + 2) → S) :
    P.cutVars states (Fin.last (m + 1)) = univ := by
  simp [cutVars]

theorem cutVars_step_subset [Fintype X] {m : ℕ} (states : Fin (m + 2) → S)
    (segs : Fin (m + 1) → List (EdgeLabel X))
    (hseg : ∀ i, P.Path (states i.castSucc) (states i.succ) (segs i))
    (i : Fin (m + 1)) :
    P.cutVars states i.castSucc ⊆ P.cutVars states i.succ := by
  unfold cutVars
  have hne : i.castSucc ≠ Fin.last (m + 1) := Fin.castSucc_ne_last i
  rw [ite_eq_right hne]
  split_ifs
  · exact subset_univ _
  · exact P.prefixVars_mono (hseg i)

theorem cutVars_mono [Fintype X] {m : ℕ} (states : Fin (m + 2) → S)
    (segs : Fin (m + 1) → List (EdgeLabel X))
    (hseg : ∀ i, P.Path (states i.castSucc) (states i.succ) (segs i)) :
    Monotone (P.cutVars states) := by
  intro a b hab
  have hstep : ∀ k (hk : a.val + k ≤ m + 1),
      P.cutVars states a ⊆ P.cutVars states ⟨a.val + k, Nat.lt_succ_of_le hk⟩ := by
    intro k
    induction k with
    | zero => intro _; exact Subset.rfl
    | succ k ih =>
      intro hk
      have hk' : a.val + k ≤ m + 1 := Nat.le_of_succ_le hk
      let j : Fin (m + 1) := ⟨a.val + k, hk⟩
      have h1 : (⟨a.val + k, Nat.lt_succ_of_le hk'⟩ : Fin (m + 2)) = j.castSucc := rfl
      have h2 : (⟨a.val + (k + 1), Nat.lt_succ_of_le hk⟩ : Fin (m + 2)) = j.succ := rfl
      exact (ih hk').trans (by rw [h1, h2]; exact P.cutVars_step_subset states segs hseg j)
  have hle : a.val ≤ b.val := hab
  have hk : a.val + (b.val - a.val) ≤ m + 1 := by omega
  have heq : (⟨a.val + (b.val - a.val), Nat.lt_succ_of_le hk⟩ : Fin (m + 2)) = b := by
    ext; simp; omega
  simpa [heq] using hstep (b.val - a.val) hk

/-- Canonical path fragment masks are pairwise disjoint across fragments. -/
theorem pathFragMask_disjoint [Fintype X] {m : ℕ} (states : Fin (m + 2) → S)
    (segs : Fin (m + 1) → List (EdgeLabel X))
    (hseg : ∀ i, P.Path (states i.castSucc) (states i.succ) (segs i)) :
    Pairwise (fun i j : Fin (m + 1) =>
      Disjoint (P.pathFragMask states i) (P.pathFragMask states j)) := by
  have hmono := P.cutVars_mono states segs hseg
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · refine disjoint_left.mpr fun x hi hj => ?_
    have hle : i.succ ≤ j.castSucc := hlt
    exact (mem_sdiff.mp hj).2 (hmono hle (mem_sdiff.mp hi).1)
  · refine disjoint_left.mpr fun x hi hj => ?_
    have hle : j.succ ≤ i.castSucc := hgt
    exact (mem_sdiff.mp hi).2 (hmono hle (mem_sdiff.mp hj).1)

/-- Canonical path fragment masks cover the entire variable universe. -/
theorem pathFragMask_cover [Fintype X] {m : ℕ} (states : Fin (m + 2) → S)
    (hsrc : states 0 = P.src) :
    univ.biUnion (P.pathFragMask states) = univ := by
  ext x
  simp only [mem_biUnion, mem_univ, true_and, iff_true]
  let A : Finset (Fin (m + 2)) := univ.filter fun k => x ∈ P.cutVars states k
  have hA : A.Nonempty := ⟨Fin.last (m + 1), mem_filter.mpr ⟨mem_univ _, by simp [P.cutVars_last]⟩⟩
  let k := A.min' hA
  have hk_mem : x ∈ P.cutVars states k := (mem_filter.mp (min'_mem A hA)).2
  have hk_ne : k ≠ 0 := by
    intro h0
    rw [h0, P.cutVars_zero states hsrc] at hk_mem
    exact notMem_empty x hk_mem
  let i : Fin (m + 1) := k.pred hk_ne
  have hi_succ : i.succ = k := Fin.succ_pred k hk_ne
  refine ⟨i, mem_sdiff.mpr ⟨by rwa [hi_succ], ?_⟩⟩
  intro hprev
  have hmem : i.castSucc ∈ A := mem_filter.mpr ⟨mem_univ _, hprev⟩
  have hle : k ≤ i.castSucc := min'_le A i.castSucc hmem
  have hlt : i.castSucc < k := by rw [← hi_succ]; exact Fin.castSucc_lt_succ
  exact not_lt_of_ge hle hlt

private theorem path_prefix_of_segs {m : ℕ} (states : Fin (m + 2) → S)
    (segs : Fin (m + 1) → List (EdgeLabel X))
    (hseg : ∀ i, P.Path (states i.castSucc) (states i.succ) (segs i)) :
    ∀ k : Fin (m + 2), ∃ p, P.Path (states 0) (states k) p := by
  intro ⟨k, hk⟩
  induction k with
  | zero => exact ⟨[], .nil _⟩
  | succ k ih =>
    obtain ⟨p, hp⟩ := ih (Nat.lt_of_succ_lt hk)
    let j : Fin (m + 1) := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    exact ⟨p ++ segs j, hp.append (hseg j)⟩

private theorem path_suffix_of_segs {m : ℕ} (states : Fin (m + 2) → S)
    (segs : Fin (m + 1) → List (EdgeLabel X))
    (hseg : ∀ i, P.Path (states i.castSucc) (states i.succ) (segs i)) :
    ∀ k : Fin (m + 2), ∃ rs, P.Path (states k) (states (Fin.last (m + 1))) rs := by
  intro k
  suffices h : ∀ d : ℕ, ∀ k : Fin (m + 2), (m + 1) - k.val = d →
      ∃ rs, P.Path (states k) (states (Fin.last (m + 1))) rs from h _ k rfl
  intro d
  induction d with
  | zero =>
    intro k hd
    have hk : k = Fin.last (m + 1) := by ext; simp; omega
    subst hk
    exact ⟨[], .nil _⟩
  | succ d ih =>
    intro k hd
    have hk_lt : k.val < m + 1 := by omega
    let j : Fin (m + 1) := ⟨k.val, hk_lt⟩
    have hj_cast : j.castSucc = k := by ext; rfl
    obtain ⟨rs, hrs⟩ := ih j.succ (by simp [j]; omega)
    exact ⟨segs j ++ rs, (hj_cast ▸ hseg j).append hrs⟩

/-- Every variable tested on fragment `i` lies inside its canonical mask. -/
theorem testedVars_subset_pathFragMask [Fintype X] {m : ℕ} (states : Fin (m + 2) → S)
    (segs : Fin (m + 1) → List (EdgeLabel X))
    (hsrc : states 0 = P.src) (hsink : states (Fin.last (m + 1)) = P.sink)
    (hseg : ∀ i, P.Path (states i.castSucc) (states i.succ) (segs i))
    (i : Fin (m + 1)) :
    testedVars (segs i) ⊆ P.pathFragMask states i := by
  have hreach : ∃ p, P.Path P.src (states i.castSucc) p := by
    rw [← hsrc]; exact P.path_prefix_of_segs states segs hseg i.castSucc
  have htoSink : ∃ rs, P.Path (states i.succ) P.sink rs := by
    rw [← hsink]; exact P.path_suffix_of_segs states segs hseg i.succ
  have hdisj := P.disjoint_prefixVars_testedVars (hseg i) htoSink
  have hne : i.castSucc ≠ Fin.last (m + 1) := Fin.castSucc_ne_last i
  intro x hx
  refine mem_sdiff.mpr ⟨?_, ?_⟩
  · unfold cutVars
    split_ifs
    · exact mem_univ x
    · exact P.testedVars_subset_prefixVars hreach (hseg i) hx
  · simp only [cutVars, ite_eq_right hne]
    exact disjoint_right.mp hdisj hx

/-- Splicing soundness for read-once NBPs: any truth table agreeing with the donors
on the canonical path fragment masks is accepted by `P`. -/
theorem path_splice_accepts [Fintype X] {m : ℕ} (states : Fin (m + 2) → S)
    (segs : Fin (m + 1) → List (EdgeLabel X))
    (hsrc : states 0 = P.src) (hsink : states (Fin.last (m + 1)) = P.sink)
    (hseg : ∀ i, P.Path (states i.castSucc) (states i.succ) (segs i))
    (donors : Fin (m + 1) → X → Bool)
    (hsat : ∀ i, SatisfiesPath (donors i) (segs i))
    (h : X → Bool)
    (hagrees : ∀ i, ∀ x ∈ P.pathFragMask states i, h x = donors i x) :
    P.Accepts h := by
  have hsat_h : ∀ i, SatisfiesPath h (segs i) := fun i =>
    (satisfiesPath_congr fun x hx =>
      hagrees i x (P.testedVars_subset_pathFragMask states segs hsrc hsink hseg i hx)).mpr (hsat i)
  suffices aux : ∀ k : ℕ, (hk : k ≤ m + 1) →
      ∃ ls, P.Path (states 0) (states ⟨k, Nat.lt_succ_of_le hk⟩) ls ∧ SatisfiesPath h ls by
    obtain ⟨ls, hpath, hls⟩ := aux (m + 1) le_rfl
    rw [hsrc] at hpath
    have hlast : (⟨m + 1, Nat.lt_succ_self (m + 1)⟩ : Fin (m + 2)) = Fin.last (m + 1) := rfl
    rw [hlast, hsink] at hpath
    exact ⟨ls, hpath, hls⟩
  intro k
  induction k with
  | zero => intro _; exact ⟨[], .nil _, by simp [SatisfiesPath]⟩
  | succ k ih =>
    intro hk
    obtain ⟨ls, hpath, hls⟩ := ih (Nat.le_of_succ_le hk)
    let j : Fin (m + 1) := ⟨k, hk⟩
    exact ⟨ls ++ segs j, hpath.append (hseg j), satisfiesPath_append.mpr ⟨hls, hsat_h j⟩⟩

end ReadOnceNBP

/-! ## Decomposable Negation Normal Forms (DNNF) -/

/-- Gate kinds in a negation normal form circuit with unrestricted fan-in. -/
inductive GateKind (Gate X : Type) where
  | const (b : Bool)
  | lit (var : X) (val : Bool)
  | andGate (children : List Gate)
  | orGate (children : List Gate)

def GateKind.children {Gate X : Type} : GateKind Gate X → List Gate
  | .const _ => []
  | .lit _ _ => []
  | .andGate cs => cs
  | .orGate cs => cs

/-- A negation normal form (NNF) DAG on gate set `Gate` and variable set `X`. -/
structure NNF (Gate X : Type) where
  root : Gate
  kind : Gate → GateKind Gate X
  rank : Gate → ℕ
  acyclic : ∀ g c, c ∈ (kind g).children → rank c < rank g

namespace NNF
variable {Gate X : Type}

private theorem mem_foldr_union {α : Type} {x : α} (ls : List (Finset α)) :
    x ∈ ls.foldr (· ∪ ·) ∅ ↔ ∃ s ∈ ls, x ∈ s := by
  induction ls with
  | nil => simp
  | cons s ls ih => simp [ih]

/-- The syntactic variable support of a gate: all variables occurring below `g`. -/
def support (C : NNF Gate X) (g : Gate) : Finset X :=
  match h : C.kind g with
  | .const _ => ∅
  | .lit x _ => {x}
  | .andGate cs =>
    (cs.attach.map fun ⟨c, hc⟩ =>
      have : C.rank c < C.rank g := C.acyclic g c (by simp [h, GateKind.children, hc])
      support C c).foldr (· ∪ ·) ∅
  | .orGate cs =>
    (cs.attach.map fun ⟨c, hc⟩ =>
      have : C.rank c < C.rank g := C.acyclic g c (by simp [h, GateKind.children, hc])
      support C c).foldr (· ∪ ·) ∅
termination_by C.rank g

theorem support_const (C : NNF Gate X) {g : Gate} {b : Bool} (h : C.kind g = .const b) :
    C.support g = ∅ := by
  rw [support]; split <;> simp_all

theorem support_lit (C : NNF Gate X) {g : Gate} {x : X} {b : Bool} (h : C.kind g = .lit x b) :
    C.support g = {x} := by
  rw [support]; split <;> simp_all

theorem mem_support_and (C : NNF Gate X) {g : Gate} {cs : List Gate} {x : X}
    (h : C.kind g = .andGate cs) :
    x ∈ C.support g ↔ ∃ c ∈ cs, x ∈ C.support c := by
  rw [support]; split <;> simp_all [mem_foldr_union]

theorem mem_support_or (C : NNF Gate X) {g : Gate} {cs : List Gate} {x : X}
    (h : C.kind g = .orGate cs) :
    x ∈ C.support g ↔ ∃ c ∈ cs, x ∈ C.support c := by
  rw [support]; split <;> simp_all [mem_foldr_union]

theorem support_child_subset (C : NNF Gate X) {g c : Gate} (hc : c ∈ (C.kind g).children) :
    C.support c ⊆ C.support g := by
  cases h : C.kind g with
  | const _ => simp [h, GateKind.children] at hc
  | lit _ _ => simp [h, GateKind.children] at hc
  | andGate cs =>
    simp [h, GateKind.children] at hc
    intro x hx
    exact (C.mem_support_and h).mpr ⟨c, hc, hx⟩
  | orGate cs =>
    simp [h, GateKind.children] at hc
    intro x hx
    exact (C.mem_support_or h).mpr ⟨c, hc, hx⟩

/-- Boolean evaluation of an NNF gate on an assignment `f`. -/
def eval (C : NNF Gate X) (f : X → Bool) (g : Gate) : Bool :=
  match h : C.kind g with
  | .const b => b
  | .lit x b => decide (f x = b)
  | .andGate cs =>
    (cs.attach.map fun ⟨c, hc⟩ =>
      have : C.rank c < C.rank g := C.acyclic g c (by simp [h, GateKind.children, hc])
      eval C f c).all id
  | .orGate cs =>
    (cs.attach.map fun ⟨c, hc⟩ =>
      have : C.rank c < C.rank g := C.acyclic g c (by simp [h, GateKind.children, hc])
      eval C f c).any id
termination_by C.rank g

def Accepts (C : NNF Gate X) (f : X → Bool) : Prop :=
  C.eval f C.root = true

theorem eval_const (C : NNF Gate X) {f : X → Bool} {g : Gate} {b : Bool}
    (h : C.kind g = .const b) : C.eval f g = b := by
  rw [eval]; split <;> simp_all

theorem eval_lit (C : NNF Gate X) {f : X → Bool} {g : Gate} {x : X} {b : Bool}
    (h : C.kind g = .lit x b) : C.eval f g = decide (f x = b) := by
  rw [eval]; split <;> simp_all

theorem eval_and_eq_true (C : NNF Gate X) {f : X → Bool} {g : Gate} {cs : List Gate}
    (h : C.kind g = .andGate cs) :
    C.eval f g = true ↔ ∀ c ∈ cs, C.eval f c = true := by
  rw [eval]; split <;> simp_all

theorem eval_or_eq_true (C : NNF Gate X) {f : X → Bool} {g : Gate} {cs : List Gate}
    (h : C.kind g = .orGate cs) :
    C.eval f g = true ↔ ∃ c ∈ cs, C.eval f c = true := by
  rw [eval]; split <;> simp_all

end NNF

/-- A decomposable negation normal form (DNNF) circuit (Paper.typ Section 1):
the children of every AND gate have pairwise disjoint syntactic variable supports.
No common tree, determinism, or fan-in bound is required. -/
structure DNNF (Gate X : Type) extends NNF Gate X where
  decomp : ∀ g cs, kind g = .andGate cs →
    cs.Pairwise (fun c₁ c₂ => Disjoint (toNNF.support c₁) (toNNF.support c₂))

namespace DNNF
variable {Gate X : Type}

/-- Union of the syntactic supports of a list of hole gates. -/
def holeSupport (C : DNNF Gate X) : List Gate → Finset X
  | [] => ∅
  | h :: hs => C.support h ∪ C.holeSupport hs

theorem mem_holeSupport (C : DNNF Gate X) {hs : List Gate} {x : X} :
    x ∈ C.holeSupport hs ↔ ∃ h ∈ hs, x ∈ C.support h := by
  induction hs with
  | nil => simp [holeSupport]
  | cons h hs ih => simp [holeSupport, ih]

theorem holeSupport_append (C : DNNF Gate X) (hs₁ hs₂ : List Gate) :
    C.holeSupport (hs₁ ++ hs₂) = C.holeSupport hs₁ ∪ C.holeSupport hs₂ := by
  induction hs₁ with
  | nil => simp [holeSupport]
  | cons h hs₁ ih => simp [holeSupport, ih, union_assoc]

mutual
/-- A proof fragment of a DNNF rooted at gate `g` with an ordered list of open hole gates.
A complete proof tree has `holes = []`. -/
inductive ProofFrag (C : DNNF Gate X) : Gate → List Gate → Type where
  | hole (g : Gate) : ProofFrag C g [g]
  | constTrue (g : Gate) : C.kind g = .const true → ProofFrag C g []
  | lit (g : Gate) (x : X) (b : Bool) : C.kind g = .lit x b → ProofFrag C g []
  | orStep {g c : Gate} {hs : List Gate} (cs : List Gate) :
      C.kind g = .orGate cs → c ∈ cs → ProofFrag C c hs → ProofFrag C g hs
  | andStep {g : Gate} {cs : List Gate} {hss : List (List Gate)} :
      C.kind g = .andGate cs → ProofFragList C cs hss → ProofFrag C g hss.flatten

/-- A list of proof fragments matching the children of an AND gate. -/
inductive ProofFragList (C : DNNF Gate X) : List Gate → List (List Gate) → Type where
  | nil : ProofFragList C [] []
  | cons {c : Gate} {cs : List Gate} {hs : List Gate} {hss : List (List Gate)} :
      ProofFrag C c hs → ProofFragList C cs hss → ProofFragList C (c :: cs) (hs :: hss)
end

mutual
/-- The set of literal leaves `(x, b)` occurring in a proof fragment. -/
def ProofFrag.lits {C : DNNF Gate X} {g : Gate} {hs : List Gate} :
    ProofFrag C g hs → Finset (X × Bool)
  | .hole _ => ∅
  | .constTrue _ _ => ∅
  | .lit _ x b _ => {(x, b)}
  | .orStep _ _ _ sub => sub.lits
  | .andStep _ subs => subs.lits

def ProofFragList.lits {C : DNNF Gate X} {cs : List Gate} {hss : List (List Gate)} :
    ProofFragList C cs hss → Finset (X × Bool)
  | .nil => ∅
  | .cons f fs => f.lits ∪ fs.lits
end

/-- The variables tested at literal leaves of a proof fragment. -/
def ProofFrag.litVars {C : DNNF Gate X} {g : Gate} {hs : List Gate}
    (F : ProofFrag C g hs) : Finset X :=
  F.lits.image Prod.fst

/-- An assignment satisfies a proof fragment if it agrees with all its literal leaves. -/
def ProofFrag.Satisfies {C : DNNF Gate X} {g : Gate} {hs : List Gate}
    (F : ProofFrag C g hs) (f : X → Bool) : Prop :=
  ∀ p ∈ F.lits, f p.1 = p.2

theorem ProofFrag.satisfies_congr {C : DNNF Gate X} {g : Gate} {hs : List Gate}
    (F : ProofFrag C g hs) {f₁ f₂ : X → Bool}
    (h : ∀ x ∈ F.litVars, f₁ x = f₂ x) : F.Satisfies f₁ ↔ F.Satisfies f₂ := by
  constructor <;> intro hsat p hp
  · have hx : p.1 ∈ F.litVars := mem_image.mpr ⟨p, hp, rfl⟩
    rw [← h p.1 hx]; exact hsat p hp
  · have hx : p.1 ∈ F.litVars := mem_image.mpr ⟨p, hp, rfl⟩
    rw [h p.1 hx]; exact hsat p hp

mutual
/-- Every hole of a proof fragment has support contained in the root gate's support. -/
theorem ProofFrag.hole_support_subset {C : DNNF Gate X} {g : Gate} {hs : List Gate} :
    (F : ProofFrag C g hs) → ∀ h ∈ hs, C.support h ⊆ C.support g
  | .hole _, _, hh => by
    simp only [List.mem_singleton] at hh
    subst hh; exact Subset.rfl
  | .constTrue _ _, _, hh => by cases hh
  | .lit _ _ _ _, _, hh => by cases hh
  | .orStep _ hk hmem sub, h, hh =>
    (sub.hole_support_subset h hh).trans
      (C.support_child_subset (by simp [hk, GateKind.children, hmem]))
  | .andStep hk subs, h, hh => by
    obtain ⟨hs', hhs', hh'⟩ := List.mem_flatten.mp hh
    exact subs.hole_support_subset hs' hhs' h hh'
      (fun c hc => C.support_child_subset (by simp [hk, GateKind.children, hc]))
termination_by F => sizeOf F

theorem ProofFragList.hole_support_subset {C : DNNF Gate X} {cs : List Gate}
    {hss : List (List Gate)} :
    (F : ProofFragList C cs hss) → ∀ hs' ∈ hss, ∀ h ∈ hs',
      ∀ {g : Gate}, (∀ c ∈ cs, C.support c ⊆ C.support g) → C.support h ⊆ C.support g
  | .nil, _, hhs', _, _, _, _ => by cases hhs'
  | .cons f fs, hs', hhs', h, hh', _, hsub => by
    have ih₁ := f.hole_support_subset
    have ih₂ := fs.hole_support_subset
    rcases List.mem_cons.mp hhs' with rfl | htail
    · exact (ih₁ h hh').trans (hsub _ (List.mem_cons_self ..))
    · exact ih₂ hs' htail h hh'
        (fun c hc => hsub c (List.mem_cons_of_mem _ hc))
termination_by F => sizeOf F
end

mutual
private theorem ProofFrag.lits_subset_support {C : DNNF Gate X} {g : Gate} {hs : List Gate} :
    (F : ProofFrag C g hs) → ∀ p ∈ F.lits, p.1 ∈ C.support g
  | .hole _, _, hp => by simp [ProofFrag.lits] at hp
  | .constTrue _ _, _, hp => by simp [ProofFrag.lits] at hp
  | .lit _ x _ hk, p, hp => by
    simp only [ProofFrag.lits, mem_singleton] at hp
    subst hp
    rw [C.support_lit hk]
    exact mem_singleton_self x
  | .orStep _ hk hmem sub, p, hp =>
    C.support_child_subset (by simp [hk, GateKind.children, hmem]) (sub.lits_subset_support p hp)
  | .andStep hk subs, p, hp =>
    subs.lits_subset_support p hp
      (fun c hc => C.support_child_subset (by simp [hk, GateKind.children, hc]))

private theorem ProofFragList.lits_subset_support {C : DNNF Gate X} {cs : List Gate}
    {hss : List (List Gate)} :
    (F : ProofFragList C cs hss) → ∀ p ∈ F.lits,
      ∀ {g : Gate}, (∀ c ∈ cs, C.support c ⊆ C.support g) → p.1 ∈ C.support g
  | .nil, _, hp, _, _ => by simp [ProofFragList.lits] at hp
  | .cons f fs, p, hp, _, hsub => by
    rcases mem_union.mp hp with h1 | h2
    · exact hsub _ (List.mem_cons_self ..) (f.lits_subset_support p h1)
    · exact fs.lits_subset_support p h2 (fun c hc => hsub c (List.mem_cons_of_mem _ hc))
end

/-- Every literal leaf variable of a proof fragment lies in the root gate's support. -/
theorem ProofFrag.litVars_subset_support {C : DNNF Gate X} {g : Gate} {hs : List Gate}
    (F : ProofFrag C g hs) : F.litVars ⊆ C.support g := by
  intro x hx
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
  exact F.lits_subset_support p hp

private theorem ProofFragList.exists_child_hole_support {C : DNNF Gate X} :
    ∀ {cs : List Gate} {hss : List (List Gate)},
      ProofFragList C cs hss → ∀ {hs' : List Gate}, hs' ∈ hss → ∀ {h : Gate}, h ∈ hs' →
        ∃ c ∈ cs, C.support h ⊆ C.support c
  | _, _, .nil, _, hhs', _, _ => by cases hhs'
  | _, _, .cons f fs, hs', hhs', h, hh' => by
    rcases List.mem_cons.mp hhs' with rfl | htail
    · exact ⟨_, List.mem_cons_self .., f.hole_support_subset h hh'⟩
    · obtain ⟨c, hc, hsub⟩ := fs.exists_child_hole_support htail hh'
      exact ⟨c, List.mem_cons_of_mem _ hc, hsub⟩

private theorem ProofFragList.exists_child_lits_support {C : DNNF Gate X} :
    ∀ {cs : List Gate} {hss : List (List Gate)} (F : ProofFragList C cs hss),
      ∀ {p : X × Bool}, p ∈ F.lits → ∃ c ∈ cs, p.1 ∈ C.support c
  | _, _, .nil, _, hp => by simp [ProofFragList.lits] at hp
  | _, _, .cons f fs, p, hp => by
    rcases mem_union.mp hp with h1 | h2
    · exact ⟨_, List.mem_cons_self .., f.lits_subset_support p h1⟩
    · obtain ⟨c, hc, hsub⟩ := fs.exists_child_lits_support h2
      exact ⟨c, List.mem_cons_of_mem _ hc, hsub⟩

private theorem list_pairwise_flatten {α : Type} {R : α → α → Prop} :
    ∀ {lss : List (List α)},
      (∀ ls ∈ lss, ls.Pairwise R) →
      lss.Pairwise (fun ls₁ ls₂ => ∀ a ∈ ls₁, ∀ b ∈ ls₂, R a b) →
      lss.flatten.Pairwise R
  | [], _, _ => .nil
  | ls :: lss, hinner, houter => by
    rw [List.flatten_cons, List.pairwise_append]
    refine ⟨hinner ls (List.mem_cons_self ..), ?_, ?_⟩
    · exact list_pairwise_flatten
        (fun l hl => hinner l (List.mem_cons_of_mem _ hl))
        (List.pairwise_cons.mp houter).2
    · intro a ha b hb
      obtain ⟨ls₂, hls₂, hb₂⟩ := List.mem_flatten.mp hb
      exact (List.pairwise_cons.mp houter).1 ls₂ hls₂ a ha b hb₂

mutual
/-- By decomposability, the holes of any DNNF proof fragment have pairwise disjoint
syntactic variable supports. -/
theorem ProofFrag.holes_pairwise_disjoint {C : DNNF Gate X} {g : Gate} {hs : List Gate} :
    (F : ProofFrag C g hs) → hs.Pairwise (fun h₁ h₂ => Disjoint (C.support h₁) (C.support h₂))
  | .hole _ => List.pairwise_singleton _ _
  | .constTrue _ _ => .nil
  | .lit _ _ _ _ => .nil
  | .orStep _ _ _ sub => sub.holes_pairwise_disjoint
  | .andStep hk subs => by
    obtain ⟨hinner, houter⟩ := subs.holes_pairwise_disjoint (C.decomp _ _ hk)
    exact list_pairwise_flatten hinner houter
termination_by F => sizeOf F

private theorem ProofFragList.holes_pairwise_disjoint {C : DNNF Gate X} {cs : List Gate}
    {hss : List (List Gate)} :
    (F : ProofFragList C cs hss) →
    cs.Pairwise (fun c₁ c₂ => Disjoint (C.support c₁) (C.support c₂)) →
    (∀ ls ∈ hss, ls.Pairwise (fun h₁ h₂ => Disjoint (C.support h₁) (C.support h₂))) ∧
    hss.Pairwise (fun ls₁ ls₂ => ∀ h₁ ∈ ls₁, ∀ h₂ ∈ ls₂, Disjoint (C.support h₁) (C.support h₂))
  | .nil, _ => ⟨(fun _ h => by cases h), .nil⟩
  | .cons f fs, hpw => by
    have ih₁ := f.holes_pairwise_disjoint
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hpw
    obtain ⟨hinner, houter⟩ := fs.holes_pairwise_disjoint htail
    refine ⟨?_, List.pairwise_cons.mpr ⟨?_, houter⟩⟩
    · intro l hl
      rcases List.mem_cons.mp hl with rfl | hl'
      · exact ih₁
      · exact hinner l hl'
    · intro l hl h₁ hh₁ h₂ hh₂
      obtain ⟨c', hc', hsub2⟩ := fs.exists_child_hole_support hl hh₂
      exact (hhead c' hc').mono (f.hole_support_subset h₁ hh₁) hsub2
termination_by F => sizeOf F
end

mutual
private theorem ProofFrag.lits_not_mem_holeSupport {C : DNNF Gate X} {g : Gate} {hs : List Gate} :
    (F : ProofFrag C g hs) → ∀ p ∈ F.lits, p.1 ∉ C.holeSupport hs
  | .hole _, _, hp => by simp [ProofFrag.lits] at hp
  | .constTrue _ _, _, hp => by simp [ProofFrag.lits] at hp
  | .lit _ _ _ _, _, _ => by simp [holeSupport]
  | .orStep _ _ _ sub, p, hp => sub.lits_not_mem_holeSupport p hp
  | .andStep hk subs, p, hp => subs.lits_not_mem_holeSupport (C.decomp _ _ hk) p hp

private theorem ProofFragList.lits_not_mem_holeSupport {C : DNNF Gate X} {cs : List Gate}
    {hss : List (List Gate)} :
    (F : ProofFragList C cs hss) →
      cs.Pairwise (fun c₁ c₂ => Disjoint (C.support c₁) (C.support c₂)) →
      ∀ p ∈ F.lits, p.1 ∉ C.holeSupport hss.flatten
  | .nil, _, _, hp => by simp [ProofFragList.lits] at hp
  | .cons f fs, hpw, p, hp => by
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hpw
    rw [List.flatten_cons, C.holeSupport_append, mem_union, not_or]
    rcases mem_union.mp hp with hp₁ | hp₂
    · refine ⟨f.lits_not_mem_holeSupport p hp₁, ?_⟩
      intro hmem
      obtain ⟨h, hh, hxh⟩ := C.mem_holeSupport.mp hmem
      obtain ⟨hs', hhs', hh'⟩ := List.mem_flatten.mp hh
      obtain ⟨c', hc', hsub2⟩ := fs.exists_child_hole_support hhs' hh'
      exact disjoint_left.mp (hhead c' hc') (f.lits_subset_support p hp₁) (hsub2 hxh)
    · refine ⟨?_, fs.lits_not_mem_holeSupport htail p hp₂⟩
      intro hmem
      obtain ⟨h, hh, hxh⟩ := C.mem_holeSupport.mp hmem
      obtain ⟨c', hc', hsub2⟩ := fs.exists_child_lits_support hp₂
      exact disjoint_left.mp (hhead c' hc') (f.hole_support_subset h hh hxh) hsub2
end

/-- The literal leaf variables of a proof fragment are disjoint from all its hole supports. -/
theorem ProofFrag.disjoint_litVars_holeSupport {C : DNNF Gate X} {g : Gate} {hs : List Gate}
    (F : ProofFrag C g hs) : Disjoint F.litVars (C.holeSupport hs) := by
  refine disjoint_left.mpr fun x hx hxh => ?_
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
  exact F.lits_not_mem_holeSupport p hp hxh

/-- Every literal variable of a proof fragment lies in its root gate support minus its hole supports. -/
theorem ProofFrag.litVars_subset_fragMask {C : DNNF Gate X} {g : Gate} {hs : List Gate}
    (F : ProofFrag C g hs) : F.litVars ⊆ C.support g \ C.holeSupport hs := by
  intro x hx
  exact mem_sdiff.mpr ⟨F.litVars_subset_support hx,
    disjoint_left.mp F.disjoint_litVars_holeSupport hx⟩

mutual
/-- Semantic soundness of a proof fragment: if `f` satisfies all literal leaves and
all open holes evaluate to `true`, then the root gate evaluates to `true`. -/
theorem ProofFrag.eval_of_satisfies {C : DNNF Gate X} {g : Gate} {hs : List Gate} :
    (F : ProofFrag C g hs) → {f : X → Bool} →
      F.Satisfies f → (∀ h ∈ hs, C.eval f h = true) → C.eval f g = true
  | .hole g, _, _, hhole => hhole g (List.mem_singleton_self g)
  | .constTrue _ hk, _, _, _ => C.eval_const hk
  | .lit _ x b hk, _, hlit, _ => by
    rw [C.eval_lit hk, decide_eq_true_iff]
    exact hlit (x, b) (by simp [ProofFrag.lits])
  | .orStep _ hk hmem sub, _, hlit, hhole =>
    (C.eval_or_eq_true hk).mpr ⟨_, hmem, sub.eval_of_satisfies hlit hhole⟩
  | .andStep hk subs, _, hlit, hhole =>
    (C.eval_and_eq_true hk).mpr (subs.eval_of_satisfies hlit hhole)
termination_by F => sizeOf F

private theorem ProofFragList.eval_of_satisfies {C : DNNF Gate X} {cs : List Gate}
    {hss : List (List Gate)} :
    (F : ProofFragList C cs hss) → {f : X → Bool} →
      (∀ p ∈ F.lits, f p.1 = p.2) → (∀ h ∈ hss.flatten, C.eval f h = true) →
      ∀ c ∈ cs, C.eval f c = true
  | .nil, _, _, _, _, hc => by cases hc
  | .cons frag frags, _, hlit, hhole, c, hc => by
    have hlit₁ : frag.Satisfies _ := fun p hp => hlit p (mem_union_left _ hp)
    have hlit₂ : ∀ p ∈ frags.lits, _ := fun p hp => hlit p (mem_union_right _ hp)
    have hhole₁ : ∀ h ∈ _, C.eval _ h = true := fun h hh =>
      hhole h (List.mem_flatten.mpr ⟨_, List.mem_cons_self .., hh⟩)
    have hhole₂ : ∀ h ∈ _, C.eval _ h = true := fun h hh => by
      obtain ⟨hs', hhs', hh'⟩ := List.mem_flatten.mp hh
      exact hhole h (List.mem_flatten.mpr ⟨hs', List.mem_cons_of_mem _ hhs', hh'⟩)
    have ih₁ := frag.eval_of_satisfies hlit₁ hhole₁
    have ih₂ := frags.eval_of_satisfies hlit₂ hhole₂
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact ih₁
    · exact ih₂ c hc'
termination_by F => sizeOf F
end

/-! ### Canonical Full-Support Mask Partition on `Tree m`-Assembled DNNF Proof Trees -/

/-- Canonical syntactic support of vertex `v` in a `Tree m`-assembled DNNF proof:
`univ` at the overall root `0`, and `C.support (gate v)` at every non-root vertex. -/
def treeSupport [Fintype X] (C : DNNF Gate X) {m : ℕ}
    (gate : Fin (m + 1) → Gate) (v : Fin (m + 1)) : Finset X :=
  if v = 0 then univ else C.support (gate v)

/-- Canonical full-support mask of fragment `v` in a `Tree m`-assembled DNNF proof:
the vertex's support minus the union of the supports of its child holes. -/
def treeFragMask [Fintype X] (C : DNNF Gate X) {m : ℕ}
    (T : Tree m) (gate : Fin (m + 1) → Gate) (v : Fin (m + 1)) : Finset X :=
  C.treeSupport gate v \
    (univ.filter fun e : Fin m => T.parent e = v).biUnion fun e => C.support (gate e.succ)

/-- The ordered list of child edges of vertex `v` in `T`. -/
def childEdges {m : ℕ} (T : Tree m) (v : Fin (m + 1)) : List (Fin m) :=
  (List.finRange m).filter fun e => decide (T.parent e = v)

theorem mem_childEdges {m : ℕ} (T : Tree m) {v : Fin (m + 1)} {e : Fin m} :
    e ∈ childEdges T v ↔ T.parent e = v := by
  simp [childEdges]

theorem childEdges_nodup {m : ℕ} (T : Tree m) (v : Fin (m + 1)) :
    (childEdges T v).Nodup :=
  (List.nodup_finRange m).filter _

/-- Canonical DNNF fragment masks always cover the entire variable universe. -/
theorem treeFragMask_cover [Fintype X] (C : DNNF Gate X) {m : ℕ}
    (T : Tree m) (gate : Fin (m + 1) → Gate) :
    univ.biUnion (C.treeFragMask T gate) = univ := by
  ext x
  simp only [mem_biUnion, mem_univ, true_and, iff_true]
  let A : Finset (Fin (m + 1)) := univ.filter fun v => x ∈ C.treeSupport gate v
  have hA : A.Nonempty := ⟨0, mem_filter.mpr ⟨mem_univ _, by simp [treeSupport]⟩⟩
  let v := A.max' hA
  have hv_mem : x ∈ C.treeSupport gate v := (mem_filter.mp (max'_mem A hA)).2
  refine ⟨v, mem_sdiff.mpr ⟨hv_mem, ?_⟩⟩
  intro hchild
  obtain ⟨e, he, hxe⟩ := mem_biUnion.mp hchild
  have hpe : T.parent e = v := (mem_filter.mp he).2
  have hsucc_mem : e.succ ∈ A := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    simp only [treeSupport, ite_eq_right (Fin.succ_ne_zero e)]
    exact hxe
  have hle : e.succ ≤ v := le_max' A e.succ hsucc_mem
  have hlt : v < e.succ := hpe ▸ T.earlier e
  exact not_lt_of_ge hle hlt

private theorem tree_support_ancestor [Fintype X] (C : DNNF Gate X) {m : ℕ}
    (T : Tree m) (gate : Fin (m + 1) → Gate)
    (hsub : ∀ e : Fin m, C.support (gate e.succ) ⊆ C.treeSupport gate (T.parent e))
    (hdisj : ∀ e₁ e₂ : Fin m, e₁ ≠ e₂ → T.parent e₁ = T.parent e₂ →
      Disjoint (C.support (gate e₁.succ)) (C.support (gate e₂.succ)))
    {x : X} :
    ∀ v u : Fin (m + 1), u < v → x ∈ C.treeSupport gate u → x ∈ C.treeSupport gate v →
      ∃ e : Fin m, T.parent e = u ∧ x ∈ C.support (gate e.succ) ∧ e.succ ≤ v := by
  intro v
  suffices aux : ∀ k : ℕ, ∀ v : Fin (m + 1), v.val = k →
      ∀ u : Fin (m + 1), u < v → x ∈ C.treeSupport gate u → x ∈ C.treeSupport gate v →
        ∃ e : Fin m, T.parent e = u ∧ x ∈ C.support (gate e.succ) ∧ e.succ ≤ v from
    aux v.val v rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro v hv u huv hxu hxv
    have hv_ne : v ≠ 0 := by
      intro h0
      subst h0
      exact Fin.not_lt_zero u huv
    let e : Fin m := v.pred hv_ne
    have he_succ : e.succ = v := Fin.succ_pred v hv_ne
    have hxe : x ∈ C.support (gate e.succ) := by
      rw [he_succ]
      simpa [treeSupport, hv_ne] using hxv
    let p := T.parent e
    have hp_lt : p < v := he_succ ▸ T.earlier e
    have hxp : x ∈ C.treeSupport gate p := hsub e hxe
    rcases lt_trichotomy p u with hpu | rfl | hup
    · have hu_lt : u.val < k := hv ▸ huv
      obtain ⟨e', hpe', hxe', he'u⟩ := ih u.val hu_lt u rfl p hpu hxp hxu
      have hee : e' = e := by
        by_contra hne
        exact disjoint_left.mp (hdisj e' e hne hpe') hxe' hxe
      subst hee
      rw [he_succ] at he'u
      exact absurd huv (not_lt_of_ge he'u)
    · exact ⟨e, rfl, hxe, le_of_eq he_succ⟩
    · have hp_lt_k : p.val < k := hv ▸ hp_lt
      obtain ⟨e', hpe', hxe', he'p⟩ := ih p.val hp_lt_k p rfl u hup hxu hxp
      exact ⟨e', hpe', hxe', he'p.trans hp_lt.le⟩

/-- Canonical DNNF fragment masks are pairwise disjoint across fragments. -/
theorem treeFragMask_disjoint [Fintype X] (C : DNNF Gate X) {m : ℕ}
    (T : Tree m) (gate : Fin (m + 1) → Gate)
    (hsub : ∀ e : Fin m, C.support (gate e.succ) ⊆ C.treeSupport gate (T.parent e))
    (hdisj : ∀ e₁ e₂ : Fin m, e₁ ≠ e₂ → T.parent e₁ = T.parent e₂ →
      Disjoint (C.support (gate e₁.succ)) (C.support (gate e₂.succ))) :
    Pairwise (fun u v : Fin (m + 1) =>
      Disjoint (C.treeFragMask T gate u) (C.treeFragMask T gate v)) := by
  intro u v huv
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · refine disjoint_left.mpr fun x hxu hxv => ?_
    obtain ⟨e, hpe, hxe, _⟩ :=
      C.tree_support_ancestor T gate hsub hdisj v u hlt
        (mem_sdiff.mp hxu).1 (mem_sdiff.mp hxv).1
    exact (mem_sdiff.mp hxu).2 (mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, hpe⟩, hxe⟩)
  · refine disjoint_left.mpr fun x hxu hxv => ?_
    obtain ⟨e, hpe, hxe, _⟩ :=
      C.tree_support_ancestor T gate hsub hdisj u v hgt
        (mem_sdiff.mp hxv).1 (mem_sdiff.mp hxu).1
    exact (mem_sdiff.mp hxv).2 (mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, hpe⟩, hxe⟩)

private theorem list_pairwise_symm_mem {α : Type} {R : α → α → Prop}
    (hsym : ∀ a b, R a b → R b a) :
    ∀ {l : List α}, l.Pairwise R → ∀ {a b : α}, a ∈ l → b ∈ l → a ≠ b → R a b
  | [], _, _, _, ha, _, _ => by cases ha
  | _ :: _, .cons hhead htail, _, _, ha, hb, hne => by
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact absurd rfl hne
    · exact hhead _ hb'
    · exact hsym _ _ (hhead _ ha')
    · exact list_pairwise_symm_mem hsym htail ha' hb' hne

/-- A `Tree m` decorated with matching DNNF proof fragments at every vertex automatically
satisfies the support inclusion, child disjointness, literal containment, mask partition,
and splicing acceptance properties. -/
theorem treeFragMask_of_frags [Fintype X] (C : DNNF Gate X) {m : ℕ}
    (T : Tree m) (gate : Fin (m + 1) → Gate)
    (frags : ∀ v : Fin (m + 1),
      ProofFrag C (gate v) ((childEdges T v).map fun e => gate e.succ)) :
    Pairwise (fun u v : Fin (m + 1) =>
      Disjoint (C.treeFragMask T gate u) (C.treeFragMask T gate v)) ∧
    univ.biUnion (C.treeFragMask T gate) = univ ∧
    ∀ v, (frags v).litVars ⊆ C.treeFragMask T gate v := by
  have hsub : ∀ e : Fin m, C.support (gate e.succ) ⊆ C.treeSupport gate (T.parent e) := by
    intro e
    unfold treeSupport
    split_ifs
    · exact subset_univ _
    · exact (frags (T.parent e)).hole_support_subset (gate e.succ)
        (List.mem_map.mpr ⟨e, (mem_childEdges T).mpr rfl, rfl⟩)
  have hdisj : ∀ e₁ e₂ : Fin m, e₁ ≠ e₂ → T.parent e₁ = T.parent e₂ →
      Disjoint (C.support (gate e₁.succ)) (C.support (gate e₂.succ)) := by
    intro e₁ e₂ hne hpe
    have hpw := (frags (T.parent e₁)).holes_pairwise_disjoint
    rw [List.pairwise_map] at hpw
    have h1 : e₁ ∈ childEdges T (T.parent e₁) := (mem_childEdges T).mpr rfl
    have h2 : e₂ ∈ childEdges T (T.parent e₁) := (mem_childEdges T).mpr hpe.symm
    exact list_pairwise_symm_mem (fun _ _ hd => hd.symm) hpw h1 h2 hne
  refine ⟨C.treeFragMask_disjoint T gate hsub hdisj, C.treeFragMask_cover T gate, ?_⟩
  intro v x hx
  have hfrag := (frags v).litVars_subset_fragMask hx
  refine mem_sdiff.mpr ⟨?_, ?_⟩
  · unfold treeSupport
    split_ifs
    · exact mem_univ x
    · exact (mem_sdiff.mp hfrag).1
  · intro hmem
    obtain ⟨e, he, hxe⟩ := mem_biUnion.mp hmem
    have hpe : T.parent e = v := (mem_filter.mp he).2
    have hhole : x ∈ C.holeSupport ((childEdges T v).map fun e => gate e.succ) :=
      C.mem_holeSupport.mpr ⟨gate e.succ,
        List.mem_map.mpr ⟨e, (mem_childEdges T).mpr hpe, rfl⟩, hxe⟩
    exact (mem_sdiff.mp hfrag).2 hhole

/-- Splicing soundness for `Tree m`-assembled DNNF proof trees: if `h` agrees with
donor `d v` on the canonical mask `treeFragMask T gate v` and `d v` satisfies fragment `v`
for every vertex `v`, then `C.Accepts h`. -/
theorem treeFragMask_accepts [Fintype X] (C : DNNF Gate X) {m : ℕ}
    (T : Tree m) (gate : Fin (m + 1) → Gate) (hroot : gate 0 = C.root)
    (frags : ∀ v : Fin (m + 1),
      ProofFrag C (gate v) ((childEdges T v).map fun e => gate e.succ))
    (donors : Fin (m + 1) → X → Bool)
    (hsat : ∀ v, (frags v).Satisfies (donors v))
    (h : X → Bool)
    (hagrees : ∀ v, ∀ x ∈ C.treeFragMask T gate v, h x = donors v x) :
    C.Accepts h := by
  have hlit_sub := (C.treeFragMask_of_frags T gate frags).2.2
  have heval : ∀ d : ℕ, ∀ v : Fin (m + 1), m - v.val = d → C.eval h (gate v) = true := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro v hv
      have hsat_v : (frags v).Satisfies h :=
        ((frags v).satisfies_congr fun x hx => hagrees v x (hlit_sub v hx)).mpr (hsat v)
      refine (frags v).eval_of_satisfies hsat_v ?_
      intro g' hg'
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hg'
      have hpe : T.parent e = v := (mem_childEdges T).mp he
      have hlt : v < e.succ := hpe ▸ T.earlier e
      have hd : m - e.succ.val < d := by
        have hv_le : v.val < e.succ.val := hlt
        have he_le : e.succ.val ≤ m := Nat.le_of_lt_succ e.succ.isLt
        omega
      exact ih (m - e.succ.val) hd e.succ rfl
  unfold NNF.Accepts
  rw [← hroot]
  exact heval (m - 0) 0 rfl

end DNNF

#check ReadOnceNBP.pathFragMask_disjoint
#check ReadOnceNBP.pathFragMask_cover
#check ReadOnceNBP.testedVars_subset_pathFragMask
#check ReadOnceNBP.path_splice_accepts
#check DNNF.treeFragMask_disjoint
#check DNNF.treeFragMask_cover
#check DNNF.treeFragMask_of_frags
#check DNNF.treeFragMask_accepts
#print axioms ReadOnceNBP.pathFragMask_disjoint
#print axioms ReadOnceNBP.pathFragMask_cover
#print axioms ReadOnceNBP.path_splice_accepts
#print axioms DNNF.treeFragMask_disjoint
#print axioms DNNF.treeFragMask_cover
#print axioms DNNF.treeFragMask_of_frags
#print axioms DNNF.treeFragMask_accepts
end
end AdaptiveMCSP
