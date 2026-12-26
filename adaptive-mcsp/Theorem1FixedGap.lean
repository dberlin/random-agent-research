module

public import BoxAsymptotic
public import PathCut
public import DNNFBound

@[expose] public section
namespace AdaptiveMCSP
open Finset Classical Filter
noncomputable section

/-!
# Asymptotic Theorem 1 for Fixed Gap `λ ≥ 1`: Syntactic Read-Once NBPs and DNNFs

This file proves Theorem 1 of `Paper.typ` for every fixed gap `lam ≥ 1` in the regime
`s n ≥ n` and `s n * log₂(s n) = o(2^n)`, end-to-end for both models:
1. `theorem1_nbp_fixed_gap_lower`: `(1 - ε) * s n * log₂(s n) ≤ log₂ |S|` for every
   syntactic `ReadOnceNBP S (Fin (2^n))` separating `A_{s n}` from `A_{⌊lam * s n⌋}`.
2. `theorem1_dnnf_fixed_gap_lower`: `(1 - ε) * s n * log₂(s n) ≤ log₂ |Gate|` for every
   arbitrary-fan-in `DNNF Gate (Fin (2^n))` separating `A_{s n}` from `A_{⌊lam * s n⌋}`.
3. Matching upper bounds `theorem1_nbp_upper` and `theorem1_dnnf_upper` giving
   `log₂ |S| ≤ (1 + ε) * s n * log₂(s n)` and `log₂ |Gate| ≤ (1 + ε) * s n * log₂(s n)`
   for exact acceptors of `A_{s n}`.
-/

/-! ## Section 1: Equivalence Transport for `ReadOnceNBP` and `DNNF`, and `DNNF.trim` -/

/-- Map an edge label along a bijection `e : D₁ ≃ D₂`. -/
def mapEdgeLabel {D₁ D₂ : Type} (e : D₁ ≃ D₂) : EdgeLabel D₁ → EdgeLabel D₂
  | .free => .free
  | .lit x b => .lit (e x) b

private theorem testedVars_mapEdgeLabel {D₁ D₂ : Type} (e : D₁ ≃ D₂)
    (ls : List (EdgeLabel D₁)) :
    testedVars (ls.map (mapEdgeLabel e)) = (testedVars ls).map e.toEmbedding := by
  induction ls with
  | nil => simp [testedVars]
  | cons ℓ ls ih =>
    cases ℓ with
    | free => simp [mapEdgeLabel, testedVars, EdgeLabel.varSet, ih]
    | lit x b =>
      simp [mapEdgeLabel, testedVars, EdgeLabel.varSet, ih]

theorem noDupVars_of_mapEdgeLabel {D₁ D₂ : Type} (e : D₁ ≃ D₂)
    {ls : List (EdgeLabel D₁)} (h : NoDupVars (ls.map (mapEdgeLabel e))) : NoDupVars ls := by
  induction ls with
  | nil => trivial
  | cons ℓ ls ih =>
    cases ℓ with
    | free => exact ih h
    | lit x b =>
      simp only [List.map_cons, mapEdgeLabel, NoDupVars, testedVars_mapEdgeLabel,
        Finset.mem_map, Equiv.toEmbedding_apply, not_exists, not_and] at h
      refine ⟨fun hx => h.1 x hx rfl, ih h.2⟩

private theorem satisfiesPath_mapEdgeLabel {D₁ D₂ : Type} (e : D₁ ≃ D₂)
    (f : D₁ → Bool) (ls : List (EdgeLabel D₁)) :
    SatisfiesPath (pullWire e.symm f) (ls.map (mapEdgeLabel e)) ↔ SatisfiesPath f ls := by
  constructor
  · intro h ℓ hℓ
    have h1 := h (mapEdgeLabel e ℓ) (List.mem_map_of_mem hℓ)
    cases ℓ with
    | free => trivial
    | lit x b => simpa [mapEdgeLabel, EdgeLabel.eval, pullWire] using h1
  · intro h ℓ' hℓ'
    obtain ⟨ℓ, hℓ, rfl⟩ := List.mem_map.mp hℓ'
    have h1 := h ℓ hℓ
    cases ℓ with
    | free => trivial
    | lit x b => simpa [mapEdgeLabel, EdgeLabel.eval, pullWire] using h1

theorem nbpPath_map_forward {S D₁ D₂ : Type} (e : D₁ ≃ D₂)
    {edge : S → EdgeLabel D₂ → S → Prop} {u v : S} {ls : List (EdgeLabel D₁)}
    (p : NBPPath (fun a ℓ b => edge a (mapEdgeLabel e ℓ) b) u v ls) :
    NBPPath edge u v (ls.map (mapEdgeLabel e)) := by
  induction p with
  | nil u => exact .nil u
  | cons he _ ih => exact .cons he ih

private theorem nbpPath_map_backward {S D₁ D₂ : Type} (e : D₁ ≃ D₂)
    {edge : S → EdgeLabel D₂ → S → Prop} {u v : S} {ls : List (EdgeLabel D₂)}
    (p : NBPPath edge u v ls) :
    NBPPath (fun a ℓ b => edge a (mapEdgeLabel e ℓ) b) u v (ls.map (mapEdgeLabel e.symm)) := by
  induction p with
  | nil u => exact .nil u
  | @cons a b c ℓ ls' he _ ih =>
    refine .cons ?_ ih
    cases ℓ with
    | free => exact he
    | lit x val => simpa [mapEdgeLabel] using he

/-- Pull back a syntactic `ReadOnceNBP S D₂` along a bijection `e : D₁ ≃ D₂`. -/
def pullNBP {S D₁ D₂ : Type} (e : D₁ ≃ D₂) (P : ReadOnceNBP S D₂) : ReadOnceNBP S D₁ where
  src := P.src
  sink := P.sink
  edge u ℓ v := P.edge u (mapEdgeLabel e ℓ) v
  rank := P.rank
  acyclic u ℓ v h := P.acyclic u (mapEdgeLabel e ℓ) v h
  readOnce _ hpath := noDupVars_of_mapEdgeLabel e (P.readOnce _ (nbpPath_map_forward e hpath))

theorem pullNBP_accepts_iff {S D₁ D₂ : Type} (e : D₁ ≃ D₂) (P : ReadOnceNBP S D₂)
    (f : D₁ → Bool) :
    (pullNBP e P).Accepts f ↔ P.Accepts (pullWire e.symm f) := by
  constructor
  · rintro ⟨ls, hpath, hsat⟩
    exact ⟨ls.map (mapEdgeLabel e), nbpPath_map_forward e hpath,
      (satisfiesPath_mapEdgeLabel e f ls).mpr hsat⟩
  · rintro ⟨ls, hpath, hsat⟩
    refine ⟨ls.map (mapEdgeLabel e.symm), nbpPath_map_backward e hpath, ?_⟩
    rw [← satisfiesPath_mapEdgeLabel e f]
    have hmap : (ls.map (mapEdgeLabel e.symm)).map (mapEdgeLabel e) = ls := by
      rw [List.map_map]
      refine List.map_id'' (fun ℓ => ?_) ls
      cases ℓ with
      | free => rfl
      | lit x b => simp [mapEdgeLabel]
    rwa [hmap]

/-- Pull back a `GateKind Gate D₂` along `e : D₁ ≃ D₂`. -/
def pullGateKind {Gate D₁ D₂ : Type} (e : D₁ ≃ D₂) : GateKind Gate D₂ → GateKind Gate D₁
  | .const b => .const b
  | .lit x b => .lit (e.symm x) b
  | .andGate cs => .andGate cs
  | .orGate cs => .orGate cs

private theorem pullGateKind_children {Gate D₁ D₂ : Type} (e : D₁ ≃ D₂)
    (k : GateKind Gate D₂) : (pullGateKind e k).children = k.children := by
  cases k <;> rfl

/-- Pull back an `NNF Gate D₂` along a bijection `e : D₁ ≃ D₂`. -/
def pullNNF {Gate D₁ D₂ : Type} (e : D₁ ≃ D₂) (C : NNF Gate D₂) : NNF Gate D₁ where
  root := C.root
  kind g := pullGateKind e (C.kind g)
  rank := C.rank
  acyclic g c hc := C.acyclic g c (by simpa [pullGateKind_children] using hc)

private theorem pullNNF_support {Gate D₁ D₂ : Type} (e : D₁ ≃ D₂) (C : NNF Gate D₂) (g : Gate) :
    (pullNNF e C).support g = (C.support g).map e.symm.toEmbedding := by
  suffices aux : ∀ k : ℕ, ∀ g : Gate, C.rank g = k →
      (pullNNF e C).support g = (C.support g).map e.symm.toEmbedding from
    aux (C.rank g) g rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro g hrank
    cases hk : C.kind g with
    | const b =>
      have hk' : (pullNNF e C).kind g = .const b := by simp [pullNNF, hk, pullGateKind]
      rw [(pullNNF e C).support_const hk', C.support_const hk]
      simp
    | lit x b =>
      have hk' : (pullNNF e C).kind g = .lit (e.symm x) b := by simp [pullNNF, hk, pullGateKind]
      rw [(pullNNF e C).support_lit hk', C.support_lit hk]
      simp
    | andGate cs =>
      have hk' : (pullNNF e C).kind g = .andGate cs := by simp [pullNNF, hk, pullGateKind]
      ext x
      rw [(pullNNF e C).mem_support_and hk', Finset.mem_map]
      constructor
      · rintro ⟨c, hc, hxc⟩
        have hlt : C.rank c < k := hrank ▸ C.acyclic g c (by simp [hk, GateKind.children, hc])
        rw [ih _ hlt c rfl, Finset.mem_map] at hxc
        obtain ⟨y, hy, rfl⟩ := hxc
        exact ⟨y, (C.mem_support_and hk).mpr ⟨c, hc, hy⟩, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨c, hc, hyc⟩ := (C.mem_support_and hk).mp hy
        have hlt : C.rank c < k := hrank ▸ C.acyclic g c (by simp [hk, GateKind.children, hc])
        refine ⟨c, hc, ?_⟩
        rw [ih _ hlt c rfl, Finset.mem_map]
        exact ⟨y, hyc, rfl⟩
    | orGate cs =>
      have hk' : (pullNNF e C).kind g = .orGate cs := by simp [pullNNF, hk, pullGateKind]
      ext x
      rw [(pullNNF e C).mem_support_or hk', Finset.mem_map]
      constructor
      · rintro ⟨c, hc, hxc⟩
        have hlt : C.rank c < k := hrank ▸ C.acyclic g c (by simp [hk, GateKind.children, hc])
        rw [ih _ hlt c rfl, Finset.mem_map] at hxc
        obtain ⟨y, hy, rfl⟩ := hxc
        exact ⟨y, (C.mem_support_or hk).mpr ⟨c, hc, hy⟩, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨c, hc, hyc⟩ := (C.mem_support_or hk).mp hy
        have hlt : C.rank c < k := hrank ▸ C.acyclic g c (by simp [hk, GateKind.children, hc])
        refine ⟨c, hc, ?_⟩
        rw [ih _ hlt c rfl, Finset.mem_map]
        exact ⟨y, hyc, rfl⟩

private theorem pullNNF_eval {Gate D₁ D₂ : Type} (e : D₁ ≃ D₂) (C : NNF Gate D₂)
    (f : D₁ → Bool) (g : Gate) :
    (pullNNF e C).eval f g = C.eval (pullWire e.symm f) g := by
  suffices aux : ∀ k : ℕ, ∀ g : Gate, C.rank g = k →
      (pullNNF e C).eval f g = C.eval (pullWire e.symm f) g from
    aux (C.rank g) g rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro g hrank
    cases hk : C.kind g with
    | const b =>
      have hk' : (pullNNF e C).kind g = .const b := by simp [pullNNF, hk, pullGateKind]
      rw [(pullNNF e C).eval_const hk', C.eval_const hk]
    | lit x b =>
      have hk' : (pullNNF e C).kind g = .lit (e.symm x) b := by simp [pullNNF, hk, pullGateKind]
      rw [(pullNNF e C).eval_lit hk', C.eval_lit hk]
      rfl
    | andGate cs =>
      have hk' : (pullNNF e C).kind g = .andGate cs := by simp [pullNNF, hk, pullGateKind]
      apply Bool.eq_iff_iff.mpr
      rw [(pullNNF e C).eval_and_eq_true hk', C.eval_and_eq_true hk]
      refine forall₂_congr fun c hc => ?_
      have hlt : C.rank c < k := hrank ▸ C.acyclic g c (by simp [hk, GateKind.children, hc])
      rw [ih _ hlt c rfl]
    | orGate cs =>
      have hk' : (pullNNF e C).kind g = .orGate cs := by simp [pullNNF, hk, pullGateKind]
      apply Bool.eq_iff_iff.mpr
      rw [(pullNNF e C).eval_or_eq_true hk', C.eval_or_eq_true hk]
      refine exists_congr fun c => and_congr_right fun hc => ?_
      have hlt : C.rank c < k := hrank ▸ C.acyclic g c (by simp [hk, GateKind.children, hc])
      rw [ih _ hlt c rfl]

/-- Pull back a `DNNF Gate D₂` along a bijection `e : D₁ ≃ D₂`. -/
def pullDNNF {Gate D₁ D₂ : Type} (e : D₁ ≃ D₂) (C : DNNF Gate D₂) : DNNF Gate D₁ where
  toNNF := pullNNF e C.toNNF
  decomp g cs hk := by
    have hk' : C.kind g = .andGate cs := by
      cases hcg : C.kind g <;> simp [pullNNF, pullGateKind, hcg] at hk
      subst hk; rfl
    refine (C.decomp g cs hk').imp fun {c₁ c₂} hdisj => ?_
    rw [pullNNF_support, pullNNF_support]
    exact (Finset.disjoint_map e.symm.toEmbedding).mpr hdisj

theorem pullDNNF_accepts_iff {Gate D₁ D₂ : Type} (e : D₁ ≃ D₂) (C : DNNF Gate D₂)
    (f : D₁ → Bool) :
    (pullDNNF e C).Accepts f ↔ C.Accepts (pullWire e.symm f) := by
  unfold NNF.Accepts
  change (pullNNF e C.toNNF).eval f C.root = true ↔ C.eval (pullWire e.symm f) C.root = true
  rw [pullNNF_eval]

/-! ### Trimming Empty-Support AND Children in Arbitrary-Fan-In `DNNF` -/

namespace DNNF
variable {Gate X : Type}

private theorem eval_eq_of_support_empty (C : NNF Gate X) (g : Gate)
    (hsupp : C.support g = ∅) (f₁ f₂ : X → Bool) :
    C.eval f₁ g = C.eval f₂ g := by
  suffices aux : ∀ k : ℕ, ∀ g : Gate, C.rank g = k → C.support g = ∅ →
      C.eval f₁ g = C.eval f₂ g from
    aux (C.rank g) g rfl hsupp
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro g hrank hsupp
    cases hk : C.kind g with
    | const b => rw [C.eval_const hk, C.eval_const hk]
    | lit x b =>
      rw [C.support_lit hk] at hsupp
      exact absurd hsupp (Finset.singleton_ne_empty x)
    | andGate cs =>
      apply Bool.eq_iff_iff.mpr
      rw [C.eval_and_eq_true hk, C.eval_and_eq_true hk]
      refine forall₂_congr fun c hc => ?_
      have hlt : C.rank c < k := hrank ▸ C.acyclic g c (by simp [hk, GateKind.children, hc])
      have hcs : C.support c = ∅ :=
        Finset.subset_empty.mp ((C.support_child_subset (by simp [hk, GateKind.children, hc])).trans
          hsupp.subset)
      rw [ih _ hlt c rfl hcs]
    | orGate cs =>
      apply Bool.eq_iff_iff.mpr
      rw [C.eval_or_eq_true hk, C.eval_or_eq_true hk]
      refine exists_congr fun c => and_congr_right fun hc => ?_
      have hlt : C.rank c < k := hrank ▸ C.acyclic g c (by simp [hk, GateKind.children, hc])
      have hcs : C.support c = ∅ :=
        Finset.subset_empty.mp ((C.support_child_subset (by simp [hk, GateKind.children, hc])).trans
          hsupp.subset)
      rw [ih _ hlt c rfl hcs]

/-- Gate kind obtained by removing empty-support children from AND gates (or replacing an
AND gate with `.const false` if any empty-support child evaluates to `false`). -/
def trimKind (C : DNNF Gate X) (g : Gate) : GateKind Gate X :=
  match C.kind g with
  | .const b => .const b
  | .lit x b => .lit x b
  | .orGate cs => .orGate cs
  | .andGate cs =>
    if ∃ c ∈ cs, C.support c = ∅ ∧ C.eval (fun _ => false) c = false then
      .const false
    else
      .andGate (cs.filter fun c => decide (C.support c).Nonempty)

/-- Underlying NNF of `DNNF.trim`. -/
def trimNNF (C : DNNF Gate X) : NNF Gate X where
  root := C.root
  kind := trimKind C
  rank := C.rank
  acyclic g c hc := by
    apply C.acyclic g c
    unfold trimKind at hc
    cases hk : C.kind g with
    | const _ => simp [hk, GateKind.children] at hc
    | lit _ _ => simp [hk, GateKind.children] at hc
    | orGate cs => simpa [hk, GateKind.children] using hc
    | andGate cs =>
      simp only [hk] at hc
      split_ifs at hc with hfalse
      · simp [GateKind.children] at hc
      · simp only [GateKind.children, List.mem_filter, decide_eq_true_eq] at hc
        simp [GateKind.children, hc.1]

private theorem trimNNF_support_subset (C : DNNF Gate X) (g : Gate) :
    (trimNNF C).support g ⊆ C.support g := by
  suffices aux : ∀ k : ℕ, ∀ g : Gate, C.rank g = k →
      (trimNNF C).support g ⊆ C.support g from
    aux (C.rank g) g rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro g hrank
    cases hk : C.kind g with
    | const b =>
      have hk' : (trimNNF C).kind g = .const b := by simp [trimNNF, trimKind, hk]
      rw [(trimNNF C).support_const hk', C.support_const hk]
    | lit x b =>
      have hk' : (trimNNF C).kind g = .lit x b := by simp [trimNNF, trimKind, hk]
      rw [(trimNNF C).support_lit hk', C.support_lit hk]
    | orGate cs =>
      have hk' : (trimNNF C).kind g = .orGate cs := by simp [trimNNF, trimKind, hk]
      intro x hx
      obtain ⟨c, hc, hxc⟩ := ((trimNNF C).mem_support_or hk').mp hx
      have hlt : C.rank c < k := hrank ▸ C.acyclic g c (by simp [hk, GateKind.children, hc])
      exact (C.mem_support_or hk).mpr ⟨c, hc, ih _ hlt c rfl hxc⟩
    | andGate cs =>
      by_cases hfalse : ∃ c ∈ cs, C.support c = ∅ ∧ C.eval (fun _ => false) c = false
      · have hk' : (trimNNF C).kind g = .const false := by
          simp [trimNNF, trimKind, hk, hfalse]
        rw [(trimNNF C).support_const hk']
        exact empty_subset _
      · have hk' : (trimNNF C).kind g = .andGate (cs.filter fun c => decide (C.support c).Nonempty) := by
          simp [trimNNF, trimKind, hk, hfalse]
        intro x hx
        obtain ⟨c, hc, hxc⟩ := ((trimNNF C).mem_support_and hk').mp hx
        have hc' : c ∈ cs := (List.mem_filter.mp hc).1
        have hlt : C.rank c < k := hrank ▸ C.acyclic g c (by simp [hk, GateKind.children, hc'])
        exact (C.mem_support_and hk).mpr ⟨c, hc', ih _ hlt c rfl hxc⟩

/-- Trim all empty-support AND children from an arbitrary-fan-in `DNNF`, preserving
semantics, gate set, and decomposability, while bounding every AND-gate fan-in by `|X|`. -/
def trim (C : DNNF Gate X) : DNNF Gate X where
  toNNF := trimNNF C
  decomp g cs' hk' := by
    change trimKind C g = .andGate cs' at hk'
    unfold trimKind at hk'
    cases hk : C.kind g with
    | const _ => simp [hk] at hk'
    | lit _ _ => simp [hk] at hk'
    | orGate _ => simp [hk] at hk'
    | andGate cs =>
      by_cases hfalse : ∃ c ∈ cs, C.support c = ∅ ∧ C.eval (fun _ => false) c = false
      · simp [hk, hfalse] at hk'
      · simp only [hk, hfalse, ↓reduceIte, GateKind.andGate.injEq] at hk'
        subst hk'
        refine ((C.decomp g cs hk).filter _).imp fun {c₁ c₂} hdisj => ?_
        exact hdisj.mono (trimNNF_support_subset C c₁) (trimNNF_support_subset C c₂)

theorem trim_eval (C : DNNF Gate X) (f : X → Bool) (g : Gate) :
    C.trim.eval f g = C.eval f g := by
  suffices aux : ∀ k : ℕ, ∀ g : Gate, C.rank g = k → C.trim.eval f g = C.eval f g from
    aux (C.rank g) g rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro g hrank
    cases hk : C.kind g with
    | const b =>
      have hk' : C.trim.kind g = .const b := by simp [trim, trimNNF, trimKind, hk]
      rw [C.trim.eval_const hk', C.eval_const hk]
    | lit x b =>
      have hk' : C.trim.kind g = .lit x b := by simp [trim, trimNNF, trimKind, hk]
      rw [C.trim.eval_lit hk', C.eval_lit hk]
    | orGate cs =>
      have hk' : C.trim.kind g = .orGate cs := by simp [trim, trimNNF, trimKind, hk]
      apply Bool.eq_iff_iff.mpr
      rw [C.trim.eval_or_eq_true hk', C.eval_or_eq_true hk]
      refine exists_congr fun c => and_congr_right fun hc => ?_
      have hlt : C.rank c < k := hrank ▸ C.acyclic g c (by simp [hk, GateKind.children, hc])
      rw [ih _ hlt c rfl]
    | andGate cs =>
      by_cases hfalse : ∃ c ∈ cs, C.support c = ∅ ∧ C.eval (fun _ => false) c = false
      · have hk' : C.trim.kind g = .const false := by
          simp [trim, trimNNF, trimKind, hk, hfalse]
        rw [C.trim.eval_const hk']
        obtain ⟨c, hc, hcs, hcf⟩ := hfalse
        have hcf' : C.eval f c = false := by
          rw [eval_eq_of_support_empty C.toNNF c hcs f (fun _ => false), hcf]
        symm
        by_contra hne
        have htrue : C.eval f g = true := Bool.eq_true_of_not_eq_false hne
        have hct := (C.eval_and_eq_true hk).mp htrue c hc
        rw [hcf'] at hct
        cases hct
      · have hk' : C.trim.kind g = .andGate (cs.filter fun c => decide (C.support c).Nonempty) := by
          simp [trim, trimNNF, trimKind, hk, hfalse]
        apply Bool.eq_iff_iff.mpr
        rw [C.trim.eval_and_eq_true hk', C.eval_and_eq_true hk]
        constructor
        · intro hall c hc
          by_cases hne : (C.support c).Nonempty
          · have hmem : c ∈ cs.filter (fun c => decide (C.support c).Nonempty) :=
              List.mem_filter.mpr ⟨hc, decide_eq_true hne⟩
            have hlt : C.rank c < k := hrank ▸ C.acyclic g c (by simp [hk, GateKind.children, hc])
            rw [← ih _ hlt c rfl]
            exact hall c hmem
          · have hcs : C.support c = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
            have hnotfalse : C.eval (fun _ => false) c ≠ false := fun hf =>
              hfalse ⟨c, hc, hcs, hf⟩
            rw [eval_eq_of_support_empty C.toNNF c hcs f (fun _ => false)]
            exact Bool.eq_true_of_not_eq_false hnotfalse
        · intro hall c hc
          obtain ⟨hc', _⟩ := List.mem_filter.mp hc
          have hlt : C.rank c < k := hrank ▸ C.acyclic g c (by simp [hk, GateKind.children, hc'])
          rw [ih _ hlt c rfl]
          exact hall c hc'

theorem trim_accepts_iff (C : DNNF Gate X) (f : X → Bool) :
    C.trim.Accepts f ↔ C.Accepts f := by
  unfold NNF.Accepts
  change C.trim.eval f C.root = true ↔ C.eval f C.root = true
  rw [C.trim_eval]

private theorem length_le_card_foldr_union [Fintype X] (S : Gate → Finset X) :
    ∀ cs : List Gate,
      (∀ c ∈ cs, (S c).Nonempty) →
      cs.Pairwise (fun c₁ c₂ => Disjoint (S c₁) (S c₂)) →
      cs.length ≤ (cs.foldr (fun c acc => S c ∪ acc) ∅).card
  | [], _, _ => by simp
  | c :: cs, hne, hpw => by
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hpw
    have ih := length_le_card_foldr_union S cs
      (fun d hd => hne d (List.mem_cons_of_mem _ hd)) htail
    have hdisj : Disjoint (S c) (cs.foldr (fun d acc => S d ∪ acc) ∅) := by
      refine disjoint_left.mpr fun x hxc hxacc => ?_
      have hex : ∃ d ∈ cs, x ∈ S d := by
        clear hhead htail ih hne hxc hpw
        induction cs with
        | nil => simp at hxacc
        | cons d ds ihd =>
          rcases mem_union.mp hxacc with hd | hds
          · exact ⟨d, List.mem_cons_self .., hd⟩
          · obtain ⟨e, he, hxe⟩ := ihd hds
            exact ⟨e, List.mem_cons_of_mem _ he, hxe⟩
      obtain ⟨d, hd, hxd⟩ := hex
      exact disjoint_left.mp (hhead d hd) hxc hxd
    have hcpos : 1 ≤ (S c).card := Finset.Nonempty.card_pos (hne c (List.mem_cons_self ..))
    simp only [List.length_cons, List.foldr_cons]
    rw [card_union_of_disjoint hdisj]
    omega

theorem trim_and_length_le [Fintype X] (C : DNNF Gate X) :
    ∀ v cs, C.trim.kind v = .andGate cs → cs.length ≤ Fintype.card X := by
  intro v cs' hk'
  change trimKind C v = .andGate cs' at hk'
  unfold trimKind at hk'
  cases hk : C.kind v with
  | const _ => simp [hk] at hk'
  | lit _ _ => simp [hk] at hk'
  | orGate _ => simp [hk] at hk'
  | andGate cs =>
    by_cases hfalse : ∃ c ∈ cs, C.support c = ∅ ∧ C.eval (fun _ => false) c = false
    · simp [hk, hfalse] at hk'
    · simp only [hk, hfalse, ↓reduceIte, GateKind.andGate.injEq] at hk'
      subst hk'
      have hlen := length_le_card_foldr_union C.support
        (cs.filter fun c => decide (C.support c).Nonempty)
        (fun c hc => of_decide_eq_true (List.mem_filter.mp hc).2)
        ((C.decomp v cs hk).filter _)
      exact hlen.trans (card_le_univ _)

end DNNF

/-! ## Section 2: Shared Counting and Quotient Helpers -/

/-- For `N ≥ 2 * K ^ 2` and `1 ≤ K`, exact quotient `N / (N / K) = K`. -/
private theorem div_div_eq_self {N K : ℕ} (hK : 1 ≤ K) (hN : 2 * K ^ 2 ≤ N) :
    N / (N / K) = K := by
  let B := N / K
  have hKpos : 0 < K := hK
  have hBge : 2 * K ≤ B := by
    rw [Nat.le_div_iff_mul_le hKpos]
    have : 2 * K * K = 2 * K ^ 2 := by ring
    omega
  have hBpos : 0 < B := by omega
  have hlo : K ≤ N / B := by
    rw [Nat.le_div_iff_mul_le hBpos]
    rw [mul_comm]
    exact Nat.div_mul_le_self N K
  have hhi : N / B < K + 1 := by
    rw [Nat.div_lt_iff_lt_mul hBpos]
    have hlt : N < K * (B + 1) := by
      have := Nat.lt_mul_div_succ N hKpos
      simpa [B, mul_comm] using this
    have hKB : K * (B + 1) ≤ (K + 1) * B := by
      have : K ≤ B := by omega
      nlinarith
    exact lt_of_lt_of_le hlt hKB
  dsimp only [B] at hlo hhi
  omega

/-- If `E / 2^n < 1 / (4 * K * (lam + 2))` and `2 ≤ E`, then
`⌈(lam + 1) * E⌉ + 1 ≤ 2^n / K`. -/
private theorem ceil_entropy_le_div {lam E : ℝ} {K n : ℕ}
    (hlam : 1 ≤ lam) (hK : 1 ≤ K) (hE2 : 2 ≤ E)
    (hsmall : E / (2 : ℝ) ^ n < 1 / (4 * (K : ℝ) * (lam + 2))) :
    Nat.ceil ((lam + 1) * E) + 1 ≤ 2 ^ n / K := by
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h1 : E < (1 / (4 * (K : ℝ) * (lam + 2))) * (2 : ℝ) ^ n :=
    (div_lt_iff₀ h2n_pos).mp hsmall
  have hmul : (4 * (K : ℝ) * (lam + 2)) * E < (2 : ℝ) ^ n := by
    have hpos : (0 : ℝ) < 4 * (K : ℝ) * (lam + 2) := by positivity
    have h2 := mul_lt_mul_of_pos_left h1 hpos
    have hcancel : (4 * (K : ℝ) * (lam + 2)) *
        (1 / (4 * (K : ℝ) * (lam + 2)) * (2 : ℝ) ^ n) = (2 : ℝ) ^ n := by field_simp
    linarith only [h2, hcancel]
  let O := Nat.ceil ((lam + 1) * E) + 1
  have hO_r : (O : ℝ) ≤ (lam + 1) * E + 2 := by
    have hceil : (Nat.ceil ((lam + 1) * E) : ℝ) < (lam + 1) * E + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    dsimp only [O]
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [hceil]
  have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  have hOK1 : (O : ℝ) * (K : ℝ) ≤ ((lam + 1) * E + 2) * (K : ℝ) :=
    mul_le_mul_of_nonneg_right hO_r hK_nn
  have hOK2 : ((lam + 1) * E + 2) * (K : ℝ) ≤ (lam + 2) * (K : ℝ) * E := by
    nlinarith only [hE2, hK_nn]
  have hOK3 : (lam + 2) * (K : ℝ) * E ≤ (2 : ℝ) ^ n := by
    have h4 : (lam + 2) * (K : ℝ) * E ≤ (4 * (K : ℝ) * (lam + 2)) * E := by
      have : 0 ≤ (K : ℝ) * (lam + 2) * E := by positivity
      linarith only [this]
    linarith only [h4, hmul]
  have hOK_r : ((O * K : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    linarith only [hOK1, hOK2, hOK3]
  exact (Nat.le_div_iff_mul_le (by omega : 0 < K)).mpr (Nat.cast_le.mp hOK_r)

/-- If `log₂ c ≤ (lam + δ) * E` with `δ ≤ 1`, then `c < 2 ^ (⌈(lam + 1) * E⌉ + 2)`. -/
private theorem card_lt_two_pow_ceil_succ {lam δ E : ℝ} {c : ℕ}
    (hδ1 : δ ≤ 1) (hE_nn : 0 ≤ E) (hc_pos : 1 ≤ c)
    (hlog : Real.logb 2 (c : ℝ) ≤ (lam + δ) * E) :
    c < 2 ^ (Nat.ceil ((lam + 1) * E) + 1 + 1) := by
  have hlog_lt : Real.logb 2 (c : ℝ) < ((Nat.ceil ((lam + 1) * E) + 1 + 1 : ℕ) : ℝ) := by
    have hceil : (lam + 1) * E ≤ (Nat.ceil ((lam + 1) * E) : ℝ) := Nat.le_ceil _
    have h1 : (lam + δ) * E ≤ (lam + 1) * E :=
      mul_le_mul_of_nonneg_right (by linarith only [hδ1]) hE_nn
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]
    linarith only [hlog, h1, hceil]
  have hreal : (c : ℝ) < ((2 ^ (Nat.ceil ((lam + 1) * E) + 1 + 1) : ℕ) : ℝ) := by
    have h1 : (c : ℝ) = (2 : ℝ) ^ Real.logb 2 (c : ℝ) :=
      (Real.rpow_logb (by norm_num) (by norm_num) (Nat.cast_pos.mpr hc_pos)).symm
    rw [h1]
    have h2 : (2 : ℝ) ^ Real.logb 2 (c : ℝ) <
        (2 : ℝ) ^ ((Nat.ceil ((lam + 1) * E) + 1 + 1 : ℕ) : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlog_lt
    rw [Real.rpow_natCast] at h2
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact h2
  exact Nat.cast_lt.mp hreal

private theorem lt_succ_mul_div {N K : ℕ} (hK : 1 ≤ K) (hN : 4 * K ^ 2 ≤ N) :
    N < (K + 1) * (N / K) := by
  have hlt : N < K * (N / K + 1) := by
    have := Nat.lt_mul_div_succ N hK
    simpa [mul_comm] using this
  have hKB : K ≤ N / K := by
    rw [Nat.le_div_iff_mul_le hK]
    nlinarith only [hN]
  nlinarith only [hlt, hKB]

/-- Upper bound on `Real.logb 2 |A_a|` for `a = ⌊lam * s n⌋₊`, extracted from
`circuit_count_bitBank_le`. -/
private theorem logb_allowed_le_bitBank (lam : ℝ) (hlam : 1 ≤ lam)
    (δ : ℝ) (hδ : 0 < δ)
    (s : ℕ → ℕ) (hns : ∀ n, n ≤ s n) :
    ∃ n₁, ∀ n ≥ n₁,
      let a := ⌊lam * (s n : ℝ)⌋₊
      Real.logb 2 (Fintype.card {f : Wire (Fin (2 ^ n)) // Cost (bitBank n) a {f}} : ℝ) ≤
        (lam + δ) * ((s n : ℝ) * Real.logb 2 (s n)) := by
  let C_lam : ℝ := 12 + 4 * lam + (lam + 1) * Real.logb 2 (lam + 2)
  have hClam_nn : 0 ≤ C_lam := by
    have hlog_nn : 0 ≤ Real.logb 2 (lam + 2) := Real.logb_nonneg (by norm_num) (by linarith)
    nlinarith
  let K_log : ℕ := Nat.ceil ((2 * C_lam + 4) / δ) + 4
  refine ⟨2 ^ K_log, fun n hn => ?_⟩
  intro a
  have hsn_ge_n : n ≤ s n := hns n
  have hsn_2 : 2 ≤ s n := by
    have : 2 ≤ 2 ^ K_log := by
      have : 1 ≤ K_log := by omega
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ K_log := Nat.pow_le_pow_right (by decide) this
    omega
  have hsn_pos : 1 ≤ s n := by omega
  have hlog_ge : (K_log : ℝ) ≤ Real.logb 2 (s n) := by
    have hpow : 2 ^ K_log ≤ s n := hn.trans hsn_ge_n
    have hlog : K_log ≤ Nat.log 2 (s n) :=
      (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hpow
    exact (Nat.cast_le.mpr hlog).trans (nat_log_le_logb hsn_pos)
  have hlog_pos : 0 < Real.logb 2 (s n) := by
    have : (4 : ℝ) ≤ (K_log : ℝ) := by exact_mod_cast (by omega : 4 ≤ K_log)
    linarith
  have hcard_pos : 1 ≤ Fintype.card {f : Wire (Fin (2 ^ n)) // Cost (bitBank n) a {f}} := by
    refine Fintype.card_pos_iff.mpr ⟨⟨fun _ => false, ?_⟩⟩
    exact Cost.free (Set.singleton_subset_iff.mpr (false_mem_bitBank n))
  have hpos : (0 : ℝ) < (Fintype.card {f : Wire (Fin (2 ^ n)) // Cost (bitBank n) a {f}} : ℝ) :=
    Nat.cast_pos.mpr hcard_pos
  have hcnt_r : (Fintype.card {f : Wire (Fin (2 ^ n)) // Cost (bitBank n) a {f}} : ℝ) ≤
      3 * (3 : ℝ) ^ (n + 2) * (9 : ℝ) ^ a * ((n + 2 + a : ℕ) : ℝ) ^ (a + 1) := by
    exact_mod_cast circuit_count_bitBank_le n a
  have hlog_le := Real.logb_le_logb_of_le (b := 2) (by norm_num) hpos hcnt_r
  have hlog2_1 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  have hlog3 : Real.logb 2 3 ≤ 2 := by
    have h34 : (3 : ℝ) ≤ (2 : ℝ) ^ (2 : ℕ) := by norm_num
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) h34
    simpa [Real.logb_pow, hlog2_1] using this
  have hlog9 : Real.logb 2 9 ≤ 4 := by
    have h916 : (9 : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ) := by norm_num
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) h916
    simpa [Real.logb_pow, hlog2_1] using this
  have ha_le : (a : ℝ) ≤ lam * (s n : ℝ) := Nat.floor_le (by positivity)
  have harg_pos : (0 : ℝ) < ((n + 2 + a : ℕ) : ℝ) := by positivity
  have harg_le : ((n + 2 + a : ℕ) : ℝ) ≤ (lam + 2) * (s n : ℝ) := by
    have hn_r : (n : ℝ) ≤ (s n : ℝ) := Nat.cast_le.mpr hsn_ge_n
    have h2_r : (2 : ℝ) ≤ (s n : ℝ) := by exact_mod_cast hsn_2
    push_cast
    linarith
  have hlog_arg : Real.logb 2 ((n + 2 + a : ℕ) : ℝ) ≤
      Real.logb 2 (lam + 2) + Real.logb 2 (s n : ℝ) := by
    have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) harg_pos harg_le
    rw [Real.logb_mul (by positivity) (Nat.cast_pos.mpr hsn_pos).ne'] at h1
    exact h1
  have hrhs_expand : Real.logb 2
      (3 * (3 : ℝ) ^ (n + 2) * (9 : ℝ) ^ a * ((n + 2 + a : ℕ) : ℝ) ^ (a + 1)) =
      Real.logb 2 3 + ((n + 2 : ℕ) : ℝ) * Real.logb 2 3 +
        (a : ℝ) * Real.logb 2 9 +
        ((a + 1 : ℕ) : ℝ) * Real.logb 2 ((n + 2 + a : ℕ) : ℝ) := by
    rw [Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by norm_num) (by positivity),
      Real.logb_pow, Real.logb_pow, Real.logb_pow]
  rw [hrhs_expand] at hlog_le
  have h1 : Real.logb 2 (Fintype.card {f : Wire (Fin (2 ^ n)) // Cost (bitBank n) a {f}} : ℝ) ≤
      lam * ((s n : ℝ) * Real.logb 2 (s n : ℝ)) +
        C_lam * (s n : ℝ) + Real.logb 2 (s n : ℝ) := by
    have hn_r : (n : ℝ) ≤ (s n : ℝ) := Nat.cast_le.mpr hsn_ge_n
    have h2_r : (2 : ℝ) ≤ (s n : ℝ) := by exact_mod_cast hsn_2
    have h1_r : (1 : ℝ) ≤ (s n : ℝ) := by linarith
    have hlog_lam_nn : 0 ≤ Real.logb 2 (lam + 2) :=
      Real.logb_nonneg (by norm_num) (by linarith)
    have ha1_cast : ((a + 1 : ℕ) : ℝ) = (a : ℝ) + 1 := Nat.cast_succ a
    have hn2_cast : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := Nat.cast_add n 2
    have hprod_bound : ((a + 1 : ℕ) : ℝ) * Real.logb 2 ((n + 2 + a : ℕ) : ℝ) ≤
        (lam * (s n : ℝ) + 1) * (Real.logb 2 (lam + 2) + Real.logb 2 (s n : ℝ)) := by
      have hstep1 : ((a + 1 : ℕ) : ℝ) * Real.logb 2 ((n + 2 + a : ℕ) : ℝ) ≤
          ((a + 1 : ℕ) : ℝ) * (Real.logb 2 (lam + 2) + Real.logb 2 (s n : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_arg (Nat.cast_nonneg _)
      have hstep2 : ((a + 1 : ℕ) : ℝ) * (Real.logb 2 (lam + 2) + Real.logb 2 (s n : ℝ)) ≤
          (lam * (s n : ℝ) + 1) * (Real.logb 2 (lam + 2) + Real.logb 2 (s n : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      exact hstep1.trans hstep2
    have hterm_log3 : ((n + 2 : ℕ) : ℝ) * Real.logb 2 3 ≤ 2 * (s n : ℝ) + 4 := by
      rw [hn2_cast]
      have h1 : ((n : ℝ) + 2) * Real.logb 2 3 ≤ ((n : ℝ) + 2) * 2 :=
        mul_le_mul_of_nonneg_left hlog3 (by positivity)
      linarith only [h1, hn_r]
    have hterm_log9 : (a : ℝ) * Real.logb 2 9 ≤ 4 * lam * (s n : ℝ) := by
      have h1 : (a : ℝ) * Real.logb 2 9 ≤ (a : ℝ) * 4 :=
        mul_le_mul_of_nonneg_left hlog9 (Nat.cast_nonneg a)
      linarith only [h1, ha_le]
    have hterm_const : Real.logb 2 (lam + 2) + 6 ≤
        (Real.logb 2 (lam + 2) + 6) * (s n : ℝ) := by
      have : 0 ≤ Real.logb 2 (lam + 2) + 6 := by linarith only [hlog_lam_nn]
      nlinarith only [this, h1_r]
    have hcomb_allow :
        Real.logb 2 3 + ((n + 2 : ℕ) : ℝ) * Real.logb 2 3 + (a : ℝ) * Real.logb 2 9 +
          ((a + 1 : ℕ) : ℝ) * Real.logb 2 ((n + 2 + a : ℕ) : ℝ) ≤
        lam * ((s n : ℝ) * Real.logb 2 (s n : ℝ)) +
          C_lam * (s n : ℝ) + Real.logb 2 (s n : ℝ) := by
      dsimp only [C_lam]
      have hexp : (lam * (s n : ℝ) + 1) * (Real.logb 2 (lam + 2) + Real.logb 2 (s n : ℝ)) =
          lam * ((s n : ℝ) * Real.logb 2 (s n : ℝ)) +
          lam * Real.logb 2 (lam + 2) * (s n : ℝ) +
          Real.logb 2 (lam + 2) + Real.logb 2 (s n : ℝ) := by ring
      linarith only [hlog3, hterm_log3, hterm_log9, hprod_bound, hexp, hterm_const]
    exact hlog_le.trans hcomb_allow
  have hKlog_ge : (2 * C_lam + 4) / δ ≤ (K_log : ℝ) := by
    have h1 : (2 * C_lam + 4) / δ ≤ (Nat.ceil ((2 * C_lam + 4) / δ) : ℝ) := Nat.le_ceil _
    have hle : (Nat.ceil ((2 * C_lam + 4) / δ) : ℝ) ≤ (K_log : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil ((2 * C_lam + 4) / δ) ≤ K_log)
    linarith only [h1, hle]
  have hKlog_mul : 2 * C_lam + 4 ≤ δ * Real.logb 2 (s n : ℝ) := by
    have h := (div_le_iff₀ hδ).mp (hKlog_ge.trans hlog_ge)
    linarith only [h]
  have hKlog_sn : (K_log : ℝ) ≤ (s n : ℝ) := by
    have hle : K_log ≤ 2 ^ K_log := (Nat.lt_two_pow_self).le
    exact_mod_cast (hle.trans (hn.trans hsn_ge_n))
  have hKlog_sn_mul : 2 ≤ δ * (s n : ℝ) := by
    have h := (div_le_iff₀ hδ).mp (hKlog_ge.trans hKlog_sn)
    linarith only [h, hClam_nn]
  have hterm_a : C_lam * (s n : ℝ) ≤ (δ / 2) * ((s n : ℝ) * Real.logb 2 (s n : ℝ)) := by
    have h1 : C_lam ≤ (δ / 2) * Real.logb 2 (s n : ℝ) := by linarith only [hKlog_mul]
    have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) (s n))
    linarith only [h2]
  have hterm_b : Real.logb 2 (s n : ℝ) ≤ (δ / 2) * ((s n : ℝ) * Real.logb 2 (s n : ℝ)) := by
    have h1 : 1 ≤ (δ / 2) * (s n : ℝ) := by linarith only [hKlog_sn_mul]
    have h2 := mul_le_mul_of_nonneg_right h1 hlog_pos.le
    linarith only [h2]
  linarith only [h1, hterm_a, hterm_b]

/-! ## Section 3: Asymptotic Theorem 1 Lower Bound for Syntactic `ReadOnceNBP` -/

/-- Theorem 1 (fixed gap `lam ≥ 1`) for syntactic read-once NBPs:
for fixed `lam ≥ 1`, any `ε > 0`, and any `s : ℕ → ℕ` with `n ≤ s n` and
`s n * log₂(s n) = o(2^n)`, eventually every syntactic `ReadOnceNBP S (Fin (2^n))`
accepting a set between `A_{s n}` and `A_{⌊lam * s n⌋}` satisfies
`(1 - ε) * s n * log₂(s n) ≤ log₂ |S|`. -/
theorem theorem1_nbp_fixed_gap_lower (lam : ℝ) (hlam : 1 ≤ lam)
    (ε : ℝ) (hε : 0 < ε)
    (s : ℕ → ℕ) (hns : ∀ n, n ≤ s n)
    (ho : Tendsto (fun n => (s n : ℝ) * Real.logb 2 (s n) / (2 : ℝ) ^ n) atTop (nhds 0)) :
    ∃ n₀, ∀ n ≥ n₀,
      ∀ (S : Type) [Fintype S] (P : ReadOnceNBP S (Fin (2 ^ n))),
        (∀ f, P.Accepts f → Cost (bitBank n) ⌊lam * (s n : ℝ)⌋₊ {f}) →
        (∀ f, Cost (bitBank n) (s n) {f} → P.Accepts f) →
        (1 - ε) * ((s n : ℝ) * Real.logb 2 (s n)) ≤
          Real.logb 2 (Fintype.card S : ℝ) := by
  let δ : ℝ := min (1 / 4) (ε / 4)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_eps4 : δ ≤ ε / 4 := min_le_right _ _
  have hδ_le_1 : δ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  -- Fixed block count `K` so that `m ≥ K - 2 ≥ 4 * (lam + 1) / ε`.
  let K : ℕ := max 6 (Nat.ceil (4 * (lam + 1) / ε) + 4)
  have hK6 : 6 ≤ K := le_max_left _ _
  let q : ℕ := (2 * K + 2) * (K + 1) + 1
  have hq1 : 1 ≤ q := by omega
  let p : ℕ := max 2 q
  have hp2 : 2 ≤ p := le_max_left _ _
  let Q : ℕ := 16 * p ^ 2
  have hq_le_Q : q ≤ Q := by
    have hqp : q ≤ p := le_max_right _ _
    have hp_le_p2 : p ≤ p ^ 2 := by nlinarith
    dsimp only [Q]
    omega
  -- Lemma 3 parameters at fixed `p`.
  obtain ⟨n₁, hn₁⟩ := exists_lemma3_params p hp2 δ hδ_pos s hns ho
  -- Circuit-counting bound for `allowed`.
  obtain ⟨n₂, hn₂⟩ := logb_allowed_le_bitBank lam hlam δ hδ_pos s hns
  -- `E / 2^n` small enough so `O ≤ B`.
  have h_small : ∀ᶠ n in atTop,
      (s n : ℝ) * Real.logb 2 (s n) / (2 : ℝ) ^ n < 1 / (4 * (K : ℝ) * (lam + 2)) := by
    have hpos : (0 : ℝ) < 1 / (4 * (K : ℝ) * (lam + 2)) := by positivity
    exact ho.eventually (gt_mem_nhds hpos)
  rw [Filter.eventually_atTop] at h_small
  obtain ⟨n₃, hn₃⟩ := h_small
  -- Constant overhead from `nbp_lower_charged` (depends only on `K` and `Q`).
  let C_nbp : ℝ :=
    (K : ℝ) * Real.logb 2 (K : ℝ) +
    (K : ℝ) * Real.logb 2 (4 * (2 * ((K : ℝ) * (2 * (Q : ℝ) ^ 2)) + 1) * (K : ℝ)) +
    Real.logb 2 (2 * (2 * ((K : ℝ) * (2 * (Q : ℝ) ^ 2)) + 1)) +
    (K : ℝ) * Real.logb 2 (K : ℝ)
  let K_c : ℕ := Nat.ceil (max 0 C_nbp / (ε / 4)) + 4
  let n_K : ℕ := Nat.log 2 (4 * K ^ 2) + 4
  let n₀ : ℕ := max (max n₁ n₂) (max (max n₃ n_K) (max K_c 16))
  refine ⟨n₀, fun n hn S _ P hsound hcov => ?_⟩
  have hn₁' : n₁ ≤ n := le_of_max_le_left (le_of_max_le_left hn)
  have hn₂' : n₂ ≤ n := le_of_max_le_right (le_of_max_le_left hn)
  have hn₃' : n₃ ≤ n := le_of_max_le_left (le_of_max_le_left (le_of_max_le_right hn))
  have hnK' : n_K ≤ n := le_of_max_le_right (le_of_max_le_left (le_of_max_le_right hn))
  have hnKc' : K_c ≤ n := le_of_max_le_left (le_of_max_le_right (le_of_max_le_right hn))
  have hn16 : 16 ≤ n := le_of_max_le_right (le_of_max_le_right (le_of_max_le_right hn))
  have hsn_ge_n : n ≤ s n := hns n
  have hsn_pos : 1 ≤ s n := by omega
  have hlog_ge_1 : (1 : ℝ) ≤ Real.logb 2 (s n) := by
    have h2 : 2 ≤ s n := by omega
    have hlog1 : 1 ≤ Nat.log 2 (s n) :=
      (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by simpa using h2)
    exact (by exact_mod_cast hlog1 : (1 : ℝ) ≤ (Nat.log 2 (s n) : ℝ)).trans
      (nat_log_le_logb hsn_pos)
  have hE_pos : 0 < (s n : ℝ) * Real.logb 2 (s n) :=
    mul_pos (Nat.cast_pos.mpr hsn_pos) (by linarith)
  obtain ⟨g, L, r, h, X, Y, d, w, u, t, hBudget, hXeq, hYeq, hl, _, hwu, hcost, hpop⟩ :=
    hn₁ n hn₁'
  subst hXeq
  subst hYeq
  let a := ⌊lam * (s n : ℝ)⌋₊
  let P_pad := Fin (2 ^ (n - (w + u)))
  have hPne : Nonempty P_pad := ⟨⟨0, Nat.two_pow_pos _⟩⟩
  let e : Address (2 ^ w) (2 ^ u) P_pad ≃ Fin (2 ^ n) := addressBitEquiv n w u hwu
  have hcard_addr : Fintype.card (Address (2 ^ w) (2 ^ u) P_pad) = 2 ^ n := by
    rw [Fintype.card_congr e, Fintype.card_fin]
  let allowed : Finset (Address (2 ^ w) (2 ^ u) P_pad → Bool) :=
    univ.filter (fun f => Cost (bitBank n) a {pullWire e.symm f})
  have hallow_pos : 1 ≤ allowed.card := by
    refine Finset.card_pos.mpr ⟨fun _ => false, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    exact Cost.free (Set.singleton_subset_iff.mpr (false_mem_bitBank n))
  have hallow_le_card : allowed.card ≤
      Fintype.card {f : Wire (Fin (2 ^ n)) // Cost (bitBank n) a {f}} := by
    let ι : {f : Address (2 ^ w) (2 ^ u) P_pad → Bool // f ∈ allowed} →
        {f : Wire (Fin (2 ^ n)) // Cost (bitBank n) a {f}} :=
      fun x => ⟨pullWire e.symm x.1, (mem_filter.mp x.2).2⟩
    have hι : Function.Injective ι := by
      intro x y hxy
      have hfun : pullWire e.symm x.1 = pullWire e.symm y.1 := congrArg Subtype.val hxy
      apply Subtype.ext
      funext z
      have := congrFun hfun (e z)
      simpa [pullWire] using this
    calc
      allowed.card = Fintype.card {f : Address (2 ^ w) (2 ^ u) P_pad → Bool // f ∈ allowed} :=
        (Fintype.card_coe allowed).symm
      _ ≤ Fintype.card {f : Wire (Fin (2 ^ n)) // Cost (bitBank n) a {f}} :=
        @Fintype.card_le_of_injective _ _ _ _ ι hι
  have hlog_allow : Real.logb 2 (allowed.card : ℝ) ≤
      (lam + δ) * ((s n : ℝ) * Real.logb 2 (s n)) := by
    have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num)
      (Nat.cast_pos.mpr hallow_pos) (Nat.cast_le.mpr hallow_le_card)
    exact h1.trans (hn₂ n hn₂')
  -- Set `B = 2^n / K` and `O = Nat.ceil ((lam + 1) * E) + 1`.
  let N := 2 ^ n
  let B := N / K
  let O := Nat.ceil ((lam + 1) * ((s n : ℝ) * Real.logb 2 (s n))) + 1
  have h2n_ge : 4 * K ^ 2 ≤ N := by
    have h1 : 4 * K ^ 2 < 2 ^ (Nat.log 2 (4 * K ^ 2) + 1) :=
      Nat.lt_pow_succ_log_self (by decide) _
    have h2 : 2 ^ (Nat.log 2 (4 * K ^ 2) + 1) ≤ 2 ^ n :=
      Nat.pow_le_pow_right (by decide) (by omega)
    exact h1.le.trans h2
  have hNB_eq : N / B = K := div_div_eq_self (by omega) (by omega)
  have hB_pos : 0 < B := Nat.div_pos (by nlinarith) (by omega)
  have hO_le_B : O ≤ B := by
    have hE_ge_2 : (2 : ℝ) ≤ (s n : ℝ) * Real.logb 2 (s n) := by
      have : (2 : ℝ) ≤ (s n : ℝ) := by exact_mod_cast (by omega : 2 ≤ s n)
      nlinarith only [this, hlog_ge_1]
    exact ceil_entropy_le_div hlam (by omega) hE_ge_2 (hn₃ n hn₃')
  have hKB_le_N : K * B ≤ N := by rw [mul_comm]; exact Nat.div_mul_le_self N K
  have h3BO_le_N : 3 * B + O ≤ N := by
    have : 4 * B ≤ K * B := Nat.mul_le_mul_right B (by omega)
    omega
  have hallow_lt : allowed.card < 2 ^ (O + 1) :=
    card_lt_two_pow_ceil_succ hδ_le_1 hE_pos.le hallow_pos hlog_allow
  -- Pull back `P` along `e` and invoke `nbp_lower_charged`.
  let P' : ReadOnceNBP S (Address (2 ^ w) (2 ^ u) P_pad) := pullNBP e P
  have hsound' : ∀ f, P'.Accepts f → f ∈ allowed := by
    intro f hf
    rw [pullNBP_accepts_iff] at hf
    exact mem_filter.mpr ⟨mem_univ _, hsound _ hf⟩
  have hcov' : ∀ f, Cost (addressBank (2 ^ w) (2 ^ u) w u P_pad)
      (witnessCost g L r h (2 ^ w) (2 ^ u) w u t) {f} → P'.Accepts f := by
    intro f hf
    have hf1 : Cost (pullWire e '' bitBank n) (s n) {f} :=
      hf.mono (addressBank_subset_pullWire_bitBank n w u hwu) hcost Set.Subset.rfl
    have hf2 : Cost (bitBank n) (s n) {pullWire e.symm f} := by
      have hpull := cost_pullWire_singleton e.symm hf1
      have hbank_eq : pullWire e.symm '' (pullWire e '' bitBank n) = bitBank n := by
        ext g0
        constructor
        · rintro ⟨_, ⟨h0, hh0, rfl⟩, rfl⟩
          have : pullWire e.symm (pullWire e h0) = h0 := by funext x; simp [pullWire]
          rwa [this]
        · intro hg0
          refine ⟨pullWire e g0, ⟨g0, hg0, rfl⟩, ?_⟩
          funext x; simp [pullWire]
      rwa [hbank_eq] at hpull
    exact (pullNBP_accepts_iff e P f).mpr (hcov _ hf2)
  have hBO : 2 * B + O ≤ Fintype.card (Address (2 ^ w) (2 ^ u) P_pad) := by
    rw [hcard_addr]; omega
  have hsmall : q ^ 2 * (3 * B + O) ≤ Q ^ 2 * Fintype.card (Address (2 ^ w) (2 ^ u) P_pad) := by
    rw [hcard_addr]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hq_le_Q 2) h3BO_le_N
  have hlarge : (2 * (Fintype.card (Address (2 ^ w) (2 ^ u) P_pad) / B) + 2) *
      Fintype.card (Address (2 ^ w) (2 ^ u) P_pad) < q * B := by
    rw [hcard_addr, hNB_eq]
    have hN_lt : N < (K + 1) * B := lt_succ_mul_div (by omega) h2n_ge
    have h1 : (2 * K + 2) * N < (2 * K + 2) * ((K + 1) * B) :=
      Nat.mul_lt_mul_of_pos_left hN_lt (by omega)
    have h2 : (2 * K + 2) * ((K + 1) * B) ≤ q * B := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right B (by dsimp only [q]; omega)
    exact lt_of_lt_of_le h1 h2
  obtain ⟨m, hm_lo, hm_hi, hm_pos, hfin⟩ :=
    nbp_lower_charged P_pad S hBudget le_rfl le_rfl hl B O q hB_pos hq1
      hBO hsmall hlarge allowed hallow_lt P' hsound' hcov'
  rw [hcard_addr] at hm_lo hm_hi hfin
  rw [show 2 ^ n / B = K from hNB_eq] at hm_hi hfin
  -- Deduce `K - 2 ≤ m` and `m + 1 ≤ K`.
  have hm_ge : K - 2 ≤ m := by
    have h1 : (K - 1) * B ≤ 2 ^ n - O := by
      have : (K - 1) * B + B = K * B := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
      have hKB' : K * B ≤ 2 ^ n := hKB_le_N
      omega
    have h2 : K - 1 ≤ (2 ^ n - O) / B := (Nat.le_div_iff_mul_le hB_pos).mpr h1
    omega
  -- Take `Real.logb 2` of `hfin`.
  have hS_pos : 1 ≤ Fintype.card S := Fintype.card_pos_iff.mpr ⟨P.src⟩
  have hfin_r : ((2 : ℝ) ^ (h * r * (g * L) * (m + 1))) ≤
      ((K : ℝ) ^ (m + 1)) *
      (((4 * (2 * ((m + 1) * (2 * Q ^ 2)) + 1) * (m + 1) : ℕ) : ℝ) * (Fintype.card S : ℝ)) ^ m *
      (((2 * (2 * ((m + 1) * (2 * Q ^ 2)) + 1) : ℕ) : ℝ) *
        (allowed.card : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (m + 1)) *
      ((2 : ℝ) ^ ((g * L + h * r * d) * (m + 1))) := by
    have hcast : ((2 ^ (h * r * (g * L) * (m + 1)) : ℕ) : ℝ) ≤
        ((K ^ (m + 1) *
          (4 * (2 * ((m + 1) * (2 * Q ^ 2)) + 1) * (m + 1) * Fintype.card S) ^ m *
          (2 * (2 * ((m + 1) * (2 * Q ^ 2)) + 1) * (allowed.card * (m + 1) ^ (m + 1))) *
          2 ^ ((g * L + h * r * d) * (m + 1)) : ℕ) : ℝ) := Nat.cast_le.mpr hfin
    simpa [Nat.cast_mul, Nat.cast_pow, mul_assoc] using hcast
  have hlog2_1 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  have hlog_fin := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hfin_r
  have hlhs_log : Real.logb 2 ((2 : ℝ) ^ (h * r * (g * L) * (m + 1))) =
      ((h * r * (g * L) * (m + 1) : ℕ) : ℝ) := by
    rw [Real.logb_pow, hlog2_1, mul_one]
  have hS_r_pos : (0 : ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.mpr hS_pos
  have hallow_r_pos : (0 : ℝ) < (allowed.card : ℝ) := Nat.cast_pos.mpr hallow_pos
  have hfactor1_pos : (0 : ℝ) < ((4 * (2 * ((m + 1) * (2 * Q ^ 2)) + 1) * (m + 1) : ℕ) : ℝ) := by
    positivity
  have hfactor2_pos : (0 : ℝ) < ((2 * (2 * ((m + 1) * (2 * Q ^ 2)) + 1) : ℕ) : ℝ) := by
    positivity
  have hrhs_log : Real.logb 2
      (((K : ℝ) ^ (m + 1)) *
        (((4 * (2 * ((m + 1) * (2 * Q ^ 2)) + 1) * (m + 1) : ℕ) : ℝ) * (Fintype.card S : ℝ)) ^ m *
        (((2 * (2 * ((m + 1) * (2 * Q ^ 2)) + 1) : ℕ) : ℝ) *
          (allowed.card : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (m + 1)) *
        ((2 : ℝ) ^ ((g * L + h * r * d) * (m + 1)))) =
      ((m + 1 : ℕ) : ℝ) * Real.logb 2 (K : ℝ) +
      (m : ℝ) * Real.logb 2 ((4 * (2 * ((m + 1) * (2 * Q ^ 2)) + 1) * (m + 1) : ℕ) : ℝ) +
      (m : ℝ) * Real.logb 2 (Fintype.card S : ℝ) +
      Real.logb 2 ((2 * (2 * ((m + 1) * (2 * Q ^ 2)) + 1) : ℕ) : ℝ) +
      Real.logb 2 (allowed.card : ℝ) +
      ((m + 1 : ℕ) : ℝ) * Real.logb 2 ((m + 1 : ℕ) : ℝ) +
      (((g * L + h * r * d) * (m + 1) : ℕ) : ℝ) := by
    rw [Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_pow, Real.logb_pow, Real.logb_pow, hlog2_1, mul_one,
      Real.logb_mul hfactor1_pos.ne' hS_r_pos.ne',
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul hfactor2_pos.ne' hallow_r_pos.ne',
      Real.logb_pow]
    ring
  rw [hlhs_log, hrhs_log] at hlog_fin
  -- Bound all `m`-dependent overhead terms by `C_nbp`.
  have hover_le :
      ((m + 1 : ℕ) : ℝ) * Real.logb 2 (K : ℝ) +
      (m : ℝ) * Real.logb 2 ((4 * (2 * ((m + 1) * (2 * Q ^ 2)) + 1) * (m + 1) : ℕ) : ℝ) +
      Real.logb 2 ((2 * (2 * ((m + 1) * (2 * Q ^ 2)) + 1) : ℕ) : ℝ) +
      ((m + 1 : ℕ) : ℝ) * Real.logb 2 ((m + 1 : ℕ) : ℝ) ≤ C_nbp := by
    have hm1_le_K : ((m + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hm_hi
    have hm_le_K : (m : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : m ≤ K)
    have hlogK_nn : 0 ≤ Real.logb 2 (K : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ K))
    have ht1 : ((m + 1 : ℕ) : ℝ) * Real.logb 2 (K : ℝ) ≤ (K : ℝ) * Real.logb 2 (K : ℝ) :=
      mul_le_mul_of_nonneg_right hm1_le_K hlogK_nn
    have hf1_le : ((4 * (2 * ((m + 1) * (2 * Q ^ 2)) + 1) * (m + 1) : ℕ) : ℝ) ≤
        4 * (2 * ((K : ℝ) * (2 * (Q : ℝ) ^ 2)) + 1) * (K : ℝ) := by
      have hnat : 4 * (2 * ((m + 1) * (2 * Q ^ 2)) + 1) * (m + 1) ≤
          4 * (2 * (K * (2 * Q ^ 2)) + 1) * K :=
        Nat.mul_le_mul
          (Nat.mul_le_mul_left 4 (Nat.add_le_add_right
            (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hm_hi)) 1)) hm_hi
      have hcast : ((4 * (2 * ((m + 1) * (2 * Q ^ 2)) + 1) * (m + 1) : ℕ) : ℝ) ≤
          ((4 * (2 * (K * (2 * Q ^ 2)) + 1) * K : ℕ) : ℝ) := Nat.cast_le.mpr hnat
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using hcast
    have ht2 : (m : ℝ) * Real.logb 2 ((4 * (2 * ((m + 1) * (2 * Q ^ 2)) + 1) * (m + 1) : ℕ) : ℝ) ≤
        (K : ℝ) * Real.logb 2 (4 * (2 * ((K : ℝ) * (2 * (Q : ℝ) ^ 2)) + 1) * (K : ℝ)) := by
      have hlog_le := Real.logb_le_logb_of_le (b := 2) (by norm_num) hfactor1_pos hf1_le
      exact mul_le_mul hm_le_K hlog_le (Real.logb_nonneg (by norm_num)
        (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity :
          4 * (2 * ((m + 1) * (2 * Q ^ 2)) + 1) * (m + 1) ≠ 0)))
        (Nat.cast_nonneg K)
    have hf2_le : ((2 * (2 * ((m + 1) * (2 * Q ^ 2)) + 1) : ℕ) : ℝ) ≤
        2 * (2 * ((K : ℝ) * (2 * (Q : ℝ) ^ 2)) + 1) := by
      have hnat : 2 * (2 * ((m + 1) * (2 * Q ^ 2)) + 1) ≤ 2 * (2 * (K * (2 * Q ^ 2)) + 1) :=
        Nat.mul_le_mul_left 2 (Nat.add_le_add_right
          (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hm_hi)) 1)
      have hcast : ((2 * (2 * ((m + 1) * (2 * Q ^ 2)) + 1) : ℕ) : ℝ) ≤
          ((2 * (2 * (K * (2 * Q ^ 2)) + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using hcast
    have ht3 : Real.logb 2 ((2 * (2 * ((m + 1) * (2 * Q ^ 2)) + 1) : ℕ) : ℝ) ≤
        Real.logb 2 (2 * (2 * ((K : ℝ) * (2 * (Q : ℝ) ^ 2)) + 1)) :=
      Real.logb_le_logb_of_le (b := 2) (by norm_num) hfactor2_pos hf2_le
    have ht4 : ((m + 1 : ℕ) : ℝ) * Real.logb 2 ((m + 1 : ℕ) : ℝ) ≤ (K : ℝ) * Real.logb 2 (K : ℝ) := by
      have hlog_le := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hm1_le_K
      exact mul_le_mul hm1_le_K hlog_le
        (Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ m + 1)))
        (Nat.cast_nonneg K)
    dsimp only [C_nbp]
    linarith only [ht1, ht2, ht3, ht4]
  -- Bound `C_nbp ≤ (ε / 4) * E`.
  have hC_bound : C_nbp ≤ (ε / 4) * ((s n : ℝ) * Real.logb 2 (s n)) := by
    have hKc_ge : max 0 C_nbp / (ε / 4) ≤ (K_c : ℝ) := by
      have h1 : max 0 C_nbp / (ε / 4) ≤ (Nat.ceil (max 0 C_nbp / (ε / 4)) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (max 0 C_nbp / (ε / 4)) : ℝ) ≤ (K_c : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (max 0 C_nbp / (ε / 4)) ≤ K_c)
      linarith only [h1, h2]
    have hKc_sn : (K_c : ℝ) ≤ (s n : ℝ) := by exact_mod_cast (hnKc'.trans hsn_ge_n)
    have h1 : max 0 C_nbp ≤ (ε / 4) * (s n : ℝ) := by
      have h := (div_le_iff₀ (by positivity : 0 < ε / 4)).mp (hKc_ge.trans hKc_sn)
      linarith only [h]
    have h2 : C_nbp ≤ max 0 C_nbp := le_max_right 0 C_nbp
    have h3 : (ε / 4) * (s n : ℝ) ≤ (ε / 4) * ((s n : ℝ) * Real.logb 2 (s n)) := by
      have hmul := mul_le_mul_of_nonneg_left hlog_ge_1 (show 0 ≤ (ε / 4) * (s n : ℝ) by positivity)
      linarith only [hmul]
    linarith only [h1, h2, h3]
  -- Combine and divide by `m`.
  have hmul_m1 : ((h * r * (g * L) * (m + 1) : ℕ) : ℝ) -
      (((g * L + h * r * d) * (m + 1) : ℕ) : ℝ) =
      ((m + 1 : ℕ) : ℝ) * (((h * r * (g * L) : ℕ) : ℝ) - ((g * L + h * r * d : ℕ) : ℝ)) := by
    push_cast; ring
  have hpop_m1 : ((m + 1 : ℕ) : ℝ) * ((1 - δ) * ((s n : ℝ) * Real.logb 2 (s n))) ≤
      ((h * r * (g * L) * (m + 1) : ℕ) : ℝ) - (((g * L + h * r * d) * (m + 1) : ℕ) : ℝ) := by
    rw [hmul_m1]
    exact mul_le_mul_of_nonneg_left hpop (Nat.cast_nonneg _)
  have hcomb : (((m + 1 : ℕ) : ℝ) * (1 - δ) - (lam + δ) - ε / 4) *
      ((s n : ℝ) * Real.logb 2 (s n)) ≤ (m : ℝ) * Real.logb 2 (Fintype.card S : ℝ) := by
    linarith only [hlog_fin, hover_le, hlog_allow, hC_bound, hpop_m1]
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hlam_m : (lam + 1) ≤ (ε / 4) * (m : ℝ) := by
    have hceil_le : 4 * (lam + 1) / ε ≤ (m : ℝ) := by
      have h1 : 4 * (lam + 1) / ε ≤ (Nat.ceil (4 * (lam + 1) / ε) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (4 * (lam + 1) / ε) : ℝ) ≤ (m : ℝ) := by
        have hnat : Nat.ceil (4 * (lam + 1) / ε) ≤ K - 2 := by
          have : Nat.ceil (4 * (lam + 1) / ε) + 4 ≤ K := le_max_right _ _
          omega
        exact_mod_cast (hnat.trans hm_ge)
      linarith only [h1, h2]
    have hmul := (div_le_iff₀ hε).mp hceil_le
    linarith only [hmul]
  have hm_ge_1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
  have hcoeff : (m : ℝ) * (1 - ε) ≤ ((m + 1 : ℕ) : ℝ) * (1 - δ) - (lam + δ) - ε / 4 := by
    have hm1_eq : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := Nat.cast_succ m
    rw [hm1_eq]
    have hδ_quarter : δ ≤ 1 / 4 := min_le_left _ _
    have h1 : (m : ℝ) * δ ≤ (m : ℝ) * (ε / 4) := mul_le_mul_of_nonneg_left hδ_le_eps4 hm_pos_r.le
    have h2 : ε / 4 ≤ (m : ℝ) * (ε / 4) := by nlinarith only [hm_ge_1, hε]
    have h3 : 0 ≤ (m : ℝ) * (ε / 4) := by positivity
    linarith only [h1, h2, h3, hlam_m, hδ_quarter]
  have hfinal : (m : ℝ) * ((1 - ε) * ((s n : ℝ) * Real.logb 2 (s n))) ≤
      (m : ℝ) * Real.logb 2 (Fintype.card S : ℝ) := by
    calc
      (m : ℝ) * ((1 - ε) * ((s n : ℝ) * Real.logb 2 (s n)))
        = ((m : ℝ) * (1 - ε)) * ((s n : ℝ) * Real.logb 2 (s n)) := by ring
      _ ≤ (((m + 1 : ℕ) : ℝ) * (1 - δ) - (lam + δ) - ε / 4) *
            ((s n : ℝ) * Real.logb 2 (s n)) :=
          mul_le_mul_of_nonneg_right hcoeff hE_pos.le
      _ ≤ (m : ℝ) * Real.logb 2 (Fintype.card S : ℝ) := hcomb
  exact le_of_mul_le_mul_left hfinal hm_pos_r

/-! ## Section 4: Asymptotic Theorem 1 Lower Bound for Arbitrary-Fan-In `DNNF` -/

/-- Theorem 1 (fixed gap `lam ≥ 1`) for arbitrary-fan-in `DNNF`:
for fixed `lam ≥ 1`, any `ε > 0`, and any `s : ℕ → ℕ` with `n ≤ s n` and
`s n * log₂(s n) = o(2^n)`, eventually every `DNNF Gate (Fin (2^n))`
accepting a set between `A_{s n}` and `A_{⌊lam * s n⌋}` satisfies
`(1 - ε) * s n * log₂(s n) ≤ log₂ |Gate|`. -/
theorem theorem1_dnnf_fixed_gap_lower (lam : ℝ) (hlam : 1 ≤ lam)
    (ε : ℝ) (hε : 0 < ε)
    (s : ℕ → ℕ) (hns : ∀ n, n ≤ s n)
    (ho : Tendsto (fun n => (s n : ℝ) * Real.logb 2 (s n) / (2 : ℝ) ^ n) atTop (nhds 0)) :
    ∃ n₀, ∀ n ≥ n₀,
      ∀ (Gate : Type) [Fintype Gate] (C : DNNF Gate (Fin (2 ^ n))),
        (∀ f, C.Accepts f → Cost (bitBank n) ⌊lam * (s n : ℝ)⌋₊ {f}) →
        (∀ f, Cost (bitBank n) (s n) {f} → C.Accepts f) →
        (1 - ε) * ((s n : ℝ) * Real.logb 2 (s n)) ≤
          Real.logb 2 (Fintype.card Gate : ℝ) := by
  let δ : ℝ := min (1 / 4) (ε / 8)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_eps8 : δ ≤ ε / 8 := min_le_right _ _
  have hδ_le_1 : δ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  -- Fixed `H` so `1 / H ≤ ε / 8`.
  let H : ℕ := Nat.ceil (8 / ε) + 2
  have hH1 : 1 ≤ H := by omega
  -- Fixed `K` so `m ≥ (K - 4) / 3 ≥ 8 * (lam + 1) / ε` and `K ≥ 6`.
  let M_target : ℕ := max 2 (Nat.ceil (8 * (lam + 1) / ε) + 2)
  let K : ℕ := 3 * M_target + 4
  have hK6 : 6 ≤ K := by omega
  let q : ℕ := 2 * H * (K + 1) + 1
  have hq1 : 1 ≤ q := by omega
  let p : ℕ := max 2 q
  have hp2 : 2 ≤ p := le_max_left _ _
  let Q : ℕ := 16 * p ^ 2
  have hq_le_Q : q ≤ Q := by
    have hqp : q ≤ p := le_max_right _ _
    have hp_le_p2 : p ≤ p ^ 2 := by nlinarith
    dsimp only [Q]
    omega
  obtain ⟨n₁, hn₁⟩ := exists_lemma3_params p hp2 δ hδ_pos s hns ho
  obtain ⟨n₂, hn₂⟩ := logb_allowed_le_bitBank lam hlam δ hδ_pos s hns
  have h_small : ∀ᶠ n in atTop,
      (s n : ℝ) * Real.logb 2 (s n) / (2 : ℝ) ^ n < 1 / (4 * (K : ℝ) * (lam + 2)) := by
    have hpos : (0 : ℝ) < 1 / (4 * (K : ℝ) * (lam + 2)) := by positivity
    exact ho.eventually (gt_mem_nhds hpos)
  rw [Filter.eventually_atTop] at h_small
  obtain ⟨n₃, hn₃⟩ := h_small
  -- Constant overhead from `dnnf_general_lower_charged` (excluding `W = 2^n`).
  let C_dnnf : ℝ :=
    (K : ℝ) * Real.logb 2 ((K : ℝ) * (2 * ((K : ℝ) * (2 * (Q : ℝ) ^ 2)) + 1)) +
    (K : ℝ) * Real.logb 2 (4 * (K : ℝ)) +
    1 +
    (K : ℝ) * Real.logb 2 (K : ℝ) +
    (K : ℝ) * Real.logb 2 (K : ℝ) +
    (K : ℝ) * Real.logb 2 ((H : ℝ) * (K : ℝ))
  let K_c : ℕ := Nat.ceil (max 0 C_dnnf / (ε / 8)) + 4
  let K_n : ℕ := Nat.ceil (8 / ε) + 4
  let n_K : ℕ := Nat.log 2 (4 * K ^ 2) + 4
  let n₀ : ℕ := max (max n₁ n₂) (max (max n₃ n_K) (max K_c (2 ^ K_n)))
  refine ⟨n₀, fun n hn Gate _ C hsound hcov => ?_⟩
  have hn₁' : n₁ ≤ n := le_of_max_le_left (le_of_max_le_left hn)
  have hn₂' : n₂ ≤ n := le_of_max_le_right (le_of_max_le_left hn)
  have hn₃' : n₃ ≤ n := le_of_max_le_left (le_of_max_le_left (le_of_max_le_right hn))
  have hnK' : n_K ≤ n := le_of_max_le_right (le_of_max_le_left (le_of_max_le_right hn))
  have hnKc' : K_c ≤ n := le_of_max_le_left (le_of_max_le_right (le_of_max_le_right hn))
  have hnKn' : 2 ^ K_n ≤ n := le_of_max_le_right (le_of_max_le_right (le_of_max_le_right hn))
  have hsn_ge_n : n ≤ s n := hns n
  have hsn_2 : 2 ≤ s n := by
    have : 2 ≤ 2 ^ K_n := by
      have : 1 ≤ K_n := by omega
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ K_n := Nat.pow_le_pow_right (by decide) this
    omega
  have hsn_pos : 1 ≤ s n := by omega
  have hlog_ge_Kn : (K_n : ℝ) ≤ Real.logb 2 (s n) := by
    have hpow : 2 ^ K_n ≤ s n := hnKn'.trans hsn_ge_n
    have hlog : K_n ≤ Nat.log 2 (s n) :=
      (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hpow
    exact (Nat.cast_le.mpr hlog).trans (nat_log_le_logb hsn_pos)
  have hlog_ge_1 : (1 : ℝ) ≤ Real.logb 2 (s n) := by
    have : (4 : ℝ) ≤ (K_n : ℝ) := by exact_mod_cast (by omega : 4 ≤ K_n)
    linarith
  have hE_pos : 0 < (s n : ℝ) * Real.logb 2 (s n) :=
    mul_pos (Nat.cast_pos.mpr hsn_pos) (by linarith)
  obtain ⟨g, L, r, h, X, Y, d, w, u, t, hBudget, hXeq, hYeq, hl, _, hwu, hcost, hpop⟩ :=
    hn₁ n hn₁'
  subst hXeq
  subst hYeq
  let a := ⌊lam * (s n : ℝ)⌋₊
  let P_pad := Fin (2 ^ (n - (w + u)))
  have hPne : Nonempty P_pad := ⟨⟨0, Nat.two_pow_pos _⟩⟩
  let e : Address (2 ^ w) (2 ^ u) P_pad ≃ Fin (2 ^ n) := addressBitEquiv n w u hwu
  have hcard_addr : Fintype.card (Address (2 ^ w) (2 ^ u) P_pad) = 2 ^ n := by
    rw [Fintype.card_congr e, Fintype.card_fin]
  let allowed : Finset (Address (2 ^ w) (2 ^ u) P_pad → Bool) :=
    univ.filter (fun f => Cost (bitBank n) a {pullWire e.symm f})
  have hallow_pos : 1 ≤ allowed.card := by
    refine Finset.card_pos.mpr ⟨fun _ => false, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    exact Cost.free (Set.singleton_subset_iff.mpr (false_mem_bitBank n))
  have hallow_le_card : allowed.card ≤
      Fintype.card {f : Wire (Fin (2 ^ n)) // Cost (bitBank n) a {f}} := by
    let ι : {f : Address (2 ^ w) (2 ^ u) P_pad → Bool // f ∈ allowed} →
        {f : Wire (Fin (2 ^ n)) // Cost (bitBank n) a {f}} :=
      fun x => ⟨pullWire e.symm x.1, (mem_filter.mp x.2).2⟩
    have hι : Function.Injective ι := by
      intro x y hxy
      have hfun : pullWire e.symm x.1 = pullWire e.symm y.1 := congrArg Subtype.val hxy
      apply Subtype.ext
      funext z
      have := congrFun hfun (e z)
      simpa [pullWire] using this
    calc
      allowed.card = Fintype.card {f : Address (2 ^ w) (2 ^ u) P_pad → Bool // f ∈ allowed} :=
        (Fintype.card_coe allowed).symm
      _ ≤ Fintype.card {f : Wire (Fin (2 ^ n)) // Cost (bitBank n) a {f}} :=
        @Fintype.card_le_of_injective _ _ _ _ ι hι
  have hlog_allow : Real.logb 2 (allowed.card : ℝ) ≤
      (lam + δ) * ((s n : ℝ) * Real.logb 2 (s n)) := by
    have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num)
      (Nat.cast_pos.mpr hallow_pos) (Nat.cast_le.mpr hallow_le_card)
    exact h1.trans (hn₂ n hn₂')
  let N := 2 ^ n
  let B := N / K
  let O := Nat.ceil ((lam + 1) * ((s n : ℝ) * Real.logb 2 (s n))) + 1
  have h2n_ge : 4 * K ^ 2 ≤ N := by
    have h1 : 4 * K ^ 2 < 2 ^ (Nat.log 2 (4 * K ^ 2) + 1) :=
      Nat.lt_pow_succ_log_self (by decide) _
    have h2 : 2 ^ (Nat.log 2 (4 * K ^ 2) + 1) ≤ 2 ^ n :=
      Nat.pow_le_pow_right (by decide) (by omega)
    exact h1.le.trans h2
  have hNB_eq : N / B = K := div_div_eq_self (by omega) (by omega)
  have hB_pos : 1 ≤ B := Nat.div_pos (by nlinarith) (by omega)
  have hO_le_B : O ≤ B := by
    have hE_ge_2 : (2 : ℝ) ≤ (s n : ℝ) * Real.logb 2 (s n) := by
      have : (2 : ℝ) ≤ (s n : ℝ) := by exact_mod_cast hsn_2
      nlinarith only [this, hlog_ge_1]
    exact ceil_entropy_le_div hlam (by omega) hE_ge_2 (hn₃ n hn₃')
  have hKB_le_N : K * B ≤ N := by rw [mul_comm]; exact Nat.div_mul_le_self N K
  have h3BO_lt_N : 3 * B + O < N := by
    have : 5 * B ≤ K * B := Nat.mul_le_mul_right B (by omega)
    omega
  have hallow_lt : allowed.card < 2 ^ (O + 1) :=
    card_lt_two_pow_ceil_succ hδ_le_1 hE_pos.le hallow_pos hlog_allow
  -- Pull back `C` along `e` and trim empty-support AND children to bound fan-in by `W = 2^n`.
  let C' : DNNF Gate (Address (2 ^ w) (2 ^ u) P_pad) := (pullDNNF e C).trim
  have hW_bound : ∀ v cs, C'.kind v = .andGate cs → cs.length ≤ N := by
    intro v cs hkv
    have h1 := (pullDNNF e C).trim_and_length_le v cs hkv
    rwa [hcard_addr] at h1
  have hsound' : ∀ f, C'.Accepts f → f ∈ allowed := by
    intro f hf
    rw [DNNF.trim_accepts_iff, pullDNNF_accepts_iff] at hf
    exact mem_filter.mpr ⟨mem_univ _, hsound _ hf⟩
  have hcov' : ∀ f, Cost (addressBank (2 ^ w) (2 ^ u) w u P_pad)
      (witnessCost g L r h (2 ^ w) (2 ^ u) w u t) {f} → C'.Accepts f := by
    intro f hf
    have hf1 : Cost (pullWire e '' bitBank n) (s n) {f} :=
      hf.mono (addressBank_subset_pullWire_bitBank n w u hwu) hcost Set.Subset.rfl
    have hf2 : Cost (bitBank n) (s n) {pullWire e.symm f} := by
      have hpull := cost_pullWire_singleton e.symm hf1
      have hbank_eq : pullWire e.symm '' (pullWire e '' bitBank n) = bitBank n := by
        ext g0
        constructor
        · rintro ⟨_, ⟨h0, hh0, rfl⟩, rfl⟩
          have : pullWire e.symm (pullWire e h0) = h0 := by funext x; simp [pullWire]
          rwa [this]
        · intro hg0
          refine ⟨pullWire e g0, ⟨g0, hg0, rfl⟩, ?_⟩
          funext x; simp [pullWire]
      rwa [hbank_eq] at hpull
    rw [DNNF.trim_accepts_iff, pullDNNF_accepts_iff]
    exact hcov _ hf2
  have hBO : 3 * B + O < Fintype.card (Address (2 ^ w) (2 ^ u) P_pad) := by
    rw [hcard_addr]; exact h3BO_lt_N
  have hsmall : q ^ 2 * (3 * B + O) ≤ Q ^ 2 * Fintype.card (Address (2 ^ w) (2 ^ u) P_pad) := by
    rw [hcard_addr]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hq_le_Q 2) h3BO_lt_N.le
  have hlarge : 2 * H * Fintype.card (Address (2 ^ w) (2 ^ u) P_pad) < q * B := by
    rw [hcard_addr]
    have hN_lt : N < (K + 1) * B := lt_succ_mul_div (by omega) h2n_ge
    have h1 : 2 * H * N < 2 * H * ((K + 1) * B) := Nat.mul_lt_mul_of_pos_left hN_lt (by omega)
    have h2 : 2 * H * ((K + 1) * B) ≤ q * B := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right B (by dsimp only [q]; omega)
    exact lt_of_lt_of_le h1 h2
  obtain ⟨m, hm_lo, hm_hi, hm_pos, hfin⟩ :=
    dnnf_general_lower_charged P_pad Gate hBudget le_rfl le_rfl hl B O q H N
      hB_pos hq1 hH1 (Nat.one_le_two_pow) hBO hsmall hlarge allowed hallow_lt
      C' hW_bound hsound' hcov'
  rw [hcard_addr] at hm_lo hm_hi hfin
  rw [show 2 ^ n / B = K from hNB_eq] at hm_hi hfin
  -- Deduce `M_target ≤ m` from `N - O ≤ (m + 1) * (3 * B)`.
  have hm_ge : M_target ≤ m := by
    have h1 : (K - 1) * B ≤ 2 ^ n - O := by
      have : (K - 1) * B + B = K * B := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
      have hKB' : K * B ≤ 2 ^ n := hKB_le_N
      omega
    have h2 : (K - 1) * B ≤ (3 * (m + 1)) * B := by
      have : (m + 1) * (3 * B) = 3 * (m + 1) * B := by ring
      omega
    have h3 : K - 1 ≤ 3 * (m + 1) := Nat.le_of_mul_le_mul_right h2 hB_pos
    omega
  -- Take `Real.logb 2` of `hfin`.
  let e_exp := m + 1 - (m + 1) / H
  have hGate_pos : 1 ≤ Fintype.card Gate := Fintype.card_pos_iff.mpr ⟨C.root⟩
  have hfin_r : ((2 : ℝ) ^ (h * r * (g * L) * e_exp)) ≤
      ((K * (2 * ((m + 1) * (2 * Q ^ 2)) + 1) : ℕ) : ℝ) ^ e_exp *
      (((4 * (m + 1) : ℕ) : ℝ) * (Fintype.card Gate : ℝ) * (N : ℝ)) ^ m *
      (2 * ((m + 1 : ℕ) : ℝ) ^ m * (allowed.card : ℝ) *
        ((m + 1 : ℕ) : ℝ) ^ ((m + 1) / H) *
        ((H * (m + 1) : ℕ) : ℝ) ^ (m + 1)) *
      ((2 : ℝ) ^ ((g * L + h * r * d) * e_exp)) := by
    have hfin' : 2 ^ (h * r * (g * L) * e_exp) ≤
        (K * (2 * ((m + 1) * (2 * Q ^ 2)) + 1)) ^ e_exp *
        ((4 * (m + 1)) * Fintype.card Gate * N) ^ m *
        (2 * (m + 1) ^ m * allowed.card * (m + 1) ^ ((m + 1) / H) * (H * (m + 1)) ^ (m + 1)) *
        2 ^ ((g * L + h * r * d) * e_exp) := by
      have hre : 4 * (Fintype.card Gate * N * (m + 1)) = (4 * (m + 1)) * Fintype.card Gate * N := by
        ring
      rwa [hre] at hfin
    have hcast : ((2 ^ (h * r * (g * L) * e_exp) : ℕ) : ℝ) ≤
        (((K * (2 * ((m + 1) * (2 * Q ^ 2)) + 1)) ^ e_exp *
          ((4 * (m + 1)) * Fintype.card Gate * N) ^ m *
          (2 * (m + 1) ^ m * allowed.card * (m + 1) ^ ((m + 1) / H) * (H * (m + 1)) ^ (m + 1)) *
          2 ^ ((g * L + h * r * d) * e_exp) : ℕ) : ℝ) := Nat.cast_le.mpr hfin'
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
  have hlog2_1 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  have hlog_fin := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hfin_r
  have hlhs_log : Real.logb 2 ((2 : ℝ) ^ (h * r * (g * L) * e_exp)) =
      ((h * r * (g * L) * e_exp : ℕ) : ℝ) := by
    rw [Real.logb_pow, hlog2_1, mul_one]
  have hGate_r_pos : (0 : ℝ) < (Fintype.card Gate : ℝ) := Nat.cast_pos.mpr hGate_pos
  have hallow_r_pos : (0 : ℝ) < (allowed.card : ℝ) := Nat.cast_pos.mpr hallow_pos
  have hN_r_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.two_pow_pos n)
  have hlogN : Real.logb 2 (N : ℝ) = (n : ℝ) := by
    have hN_r : (N : ℝ) = (2 : ℝ) ^ n := by
      show ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n
      rw [Nat.cast_pow, Nat.cast_ofNat]
    rw [hN_r, Real.logb_pow, hlog2_1, mul_one]
  have hrhs_log : Real.logb 2
      (((K * (2 * ((m + 1) * (2 * Q ^ 2)) + 1) : ℕ) : ℝ) ^ e_exp *
        (((4 * (m + 1) : ℕ) : ℝ) * (Fintype.card Gate : ℝ) * (N : ℝ)) ^ m *
        (2 * ((m + 1 : ℕ) : ℝ) ^ m * (allowed.card : ℝ) *
          ((m + 1 : ℕ) : ℝ) ^ ((m + 1) / H) *
          ((H * (m + 1) : ℕ) : ℝ) ^ (m + 1)) *
        ((2 : ℝ) ^ ((g * L + h * r * d) * e_exp))) =
      (e_exp : ℝ) * Real.logb 2 ((K * (2 * ((m + 1) * (2 * Q ^ 2)) + 1) : ℕ) : ℝ) +
      (m : ℝ) * Real.logb 2 ((4 * (m + 1) : ℕ) : ℝ) +
      (m : ℝ) * Real.logb 2 (Fintype.card Gate : ℝ) +
      (m : ℝ) * (n : ℝ) +
      1 +
      (m : ℝ) * Real.logb 2 ((m + 1 : ℕ) : ℝ) +
      Real.logb 2 (allowed.card : ℝ) +
      (((m + 1) / H : ℕ) : ℝ) * Real.logb 2 ((m + 1 : ℕ) : ℝ) +
      ((m + 1 : ℕ) : ℝ) * Real.logb 2 ((H * (m + 1) : ℕ) : ℝ) +
      (((g * L + h * r * d) * e_exp : ℕ) : ℝ) := by
    rw [Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_pow, Real.logb_pow, Real.logb_pow, hlog2_1, mul_one,
      Real.logb_mul (by positivity) hN_r_pos.ne',
      Real.logb_mul (by positivity) hGate_r_pos.ne',
      hlogN,
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) hallow_r_pos.ne',
      Real.logb_mul (by norm_num) (by positivity),
      hlog2_1, Real.logb_pow, Real.logb_pow, Real.logb_pow]
    ring
  rw [hlhs_log, hrhs_log] at hlog_fin
  -- Bound all constant overhead terms by `C_dnnf`.
  have hover_le :
      (e_exp : ℝ) * Real.logb 2 ((K * (2 * ((m + 1) * (2 * Q ^ 2)) + 1) : ℕ) : ℝ) +
      (m : ℝ) * Real.logb 2 ((4 * (m + 1) : ℕ) : ℝ) +
      1 +
      (m : ℝ) * Real.logb 2 ((m + 1 : ℕ) : ℝ) +
      (((m + 1) / H : ℕ) : ℝ) * Real.logb 2 ((m + 1 : ℕ) : ℝ) +
      ((m + 1 : ℕ) : ℝ) * Real.logb 2 ((H * (m + 1) : ℕ) : ℝ) ≤ C_dnnf := by
    have hm1_le_K : ((m + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hm_hi
    have hm_le_K : (m : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : m ≤ K)
    have he_le_K : (e_exp : ℝ) ≤ (K : ℝ) := by
      have : e_exp ≤ m + 1 := Nat.sub_le _ _
      exact_mod_cast (this.trans hm_hi)
    have hdiv_le_K : (((m + 1) / H : ℕ) : ℝ) ≤ (K : ℝ) := by
      have : (m + 1) / H ≤ m + 1 := Nat.div_le_self _ _
      exact_mod_cast (this.trans hm_hi)
    have ht1 : (e_exp : ℝ) * Real.logb 2 ((K * (2 * ((m + 1) * (2 * Q ^ 2)) + 1) : ℕ) : ℝ) ≤
        (K : ℝ) * Real.logb 2 ((K : ℝ) * (2 * ((K : ℝ) * (2 * (Q : ℝ) ^ 2)) + 1)) := by
      have harg : ((K * (2 * ((m + 1) * (2 * Q ^ 2)) + 1) : ℕ) : ℝ) ≤
          (K : ℝ) * (2 * ((K : ℝ) * (2 * (Q : ℝ) ^ 2)) + 1) := by
        have hnat : K * (2 * ((m + 1) * (2 * Q ^ 2)) + 1) ≤ K * (2 * (K * (2 * Q ^ 2)) + 1) :=
          Nat.mul_le_mul_left K (Nat.add_le_add_right
            (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hm_hi)) 1)
        have hcast : ((K * (2 * ((m + 1) * (2 * Q ^ 2)) + 1) : ℕ) : ℝ) ≤
            ((K * (2 * (K * (2 * Q ^ 2)) + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
        simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using hcast
      exact mul_le_mul he_le_K
        (Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) harg)
        (Real.logb_nonneg (by norm_num)
          (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity :
            K * (2 * ((m + 1) * (2 * Q ^ 2)) + 1) ≠ 0)))
        (Nat.cast_nonneg K)
    have ht2 : (m : ℝ) * Real.logb 2 ((4 * (m + 1) : ℕ) : ℝ) ≤
        (K : ℝ) * Real.logb 2 (4 * (K : ℝ)) := by
      have harg : ((4 * (m + 1) : ℕ) : ℝ) ≤ 4 * (K : ℝ) := by
        have : 4 * (m + 1) ≤ 4 * K := Nat.mul_le_mul_left 4 hm_hi
        have hcast : ((4 * (m + 1) : ℕ) : ℝ) ≤ ((4 * K : ℕ) : ℝ) := Nat.cast_le.mpr this
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using hcast
      exact mul_le_mul hm_le_K
        (Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) harg)
        (Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ 4 * (m + 1))))
        (Nat.cast_nonneg K)
    have hlogm1_le : Real.logb 2 ((m + 1 : ℕ) : ℝ) ≤ Real.logb 2 (K : ℝ) :=
      Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hm1_le_K
    have hlogm1_nn : 0 ≤ Real.logb 2 ((m + 1 : ℕ) : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ m + 1))
    have ht4 : (m : ℝ) * Real.logb 2 ((m + 1 : ℕ) : ℝ) ≤ (K : ℝ) * Real.logb 2 (K : ℝ) :=
      mul_le_mul hm_le_K hlogm1_le hlogm1_nn (Nat.cast_nonneg K)
    have ht5 : (((m + 1) / H : ℕ) : ℝ) * Real.logb 2 ((m + 1 : ℕ) : ℝ) ≤
        (K : ℝ) * Real.logb 2 (K : ℝ) :=
      mul_le_mul hdiv_le_K hlogm1_le hlogm1_nn (Nat.cast_nonneg K)
    have ht6 : ((m + 1 : ℕ) : ℝ) * Real.logb 2 ((H * (m + 1) : ℕ) : ℝ) ≤
        (K : ℝ) * Real.logb 2 ((H : ℝ) * (K : ℝ)) := by
      have harg : ((H * (m + 1) : ℕ) : ℝ) ≤ (H : ℝ) * (K : ℝ) := by
        have : H * (m + 1) ≤ H * K := Nat.mul_le_mul_left H hm_hi
        have hcast : ((H * (m + 1) : ℕ) : ℝ) ≤ ((H * K : ℕ) : ℝ) := Nat.cast_le.mpr this
        simpa only [Nat.cast_mul] using hcast
      exact mul_le_mul hm1_le_K
        (Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) harg)
        (Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.mul_pos hH1 (Nat.succ_pos m)))
        (Nat.cast_nonneg K)
    dsimp only [C_dnnf]
    linarith only [ht1, ht2, ht4, ht5, ht6]
  -- Bound `C_dnnf ≤ (ε / 8) * E` and `n ≤ (ε / 8) * E`.
  have hC_bound : C_dnnf ≤ (ε / 8) * ((s n : ℝ) * Real.logb 2 (s n)) := by
    have hKc_ge : max 0 C_dnnf / (ε / 8) ≤ (K_c : ℝ) := by
      have h1 : max 0 C_dnnf / (ε / 8) ≤ (Nat.ceil (max 0 C_dnnf / (ε / 8)) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (max 0 C_dnnf / (ε / 8)) : ℝ) ≤ (K_c : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (max 0 C_dnnf / (ε / 8)) ≤ K_c)
      linarith only [h1, h2]
    have hKc_sn : (K_c : ℝ) ≤ (s n : ℝ) := by exact_mod_cast (hnKc'.trans hsn_ge_n)
    have h1 : max 0 C_dnnf ≤ (ε / 8) * (s n : ℝ) := by
      have h := (div_le_iff₀ (by positivity : 0 < ε / 8)).mp (hKc_ge.trans hKc_sn)
      linarith only [h]
    have h2 : C_dnnf ≤ max 0 C_dnnf := le_max_right 0 C_dnnf
    have h3 : (ε / 8) * (s n : ℝ) ≤ (ε / 8) * ((s n : ℝ) * Real.logb 2 (s n)) := by
      have hmul := mul_le_mul_of_nonneg_left hlog_ge_1 (show 0 ≤ (ε / 8) * (s n : ℝ) by positivity)
      linarith only [hmul]
    linarith only [h1, h2, h3]
  have hn_bound : (n : ℝ) ≤ (ε / 8) * ((s n : ℝ) * Real.logb 2 (s n)) := by
    have hKn_ge : 8 / ε ≤ (K_n : ℝ) := by
      have h1 : 8 / ε ≤ (Nat.ceil (8 / ε) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (8 / ε) : ℝ) ≤ (K_n : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (8 / ε) ≤ K_n)
      linarith only [h1, h2]
    have h1 : 1 ≤ (ε / 8) * Real.logb 2 (s n) := by
      have h := (div_le_iff₀ hε).mp (hKn_ge.trans hlog_ge_Kn)
      linarith only [h]
    have hn_r : (n : ℝ) ≤ (s n : ℝ) := Nat.cast_le.mpr hsn_ge_n
    have h2 : (s n : ℝ) ≤ (ε / 8) * ((s n : ℝ) * Real.logb 2 (s n)) := by
      have hmul := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) (s n))
      linarith only [hmul]
    linarith only [hn_r, h2]
  -- Lower bound `e_exp ≥ m * (1 - 1 / H)`.
  have he_lb : (m : ℝ) * (1 - ε / 8) ≤ (e_exp : ℝ) := by
    have hH_ge : 8 / ε ≤ (H : ℝ) := by
      have h1 : 8 / ε ≤ (Nat.ceil (8 / ε) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (8 / ε) : ℝ) ≤ (H : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (8 / ε) ≤ H)
      linarith only [h1, h2]
    have h1_H : 1 / (H : ℝ) ≤ ε / 8 := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hH1)]
      have h := (div_le_iff₀ hε).mp hH_ge
      linarith only [h]
    have hdiv_r : (((m + 1) / H : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / (H : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hH1)]
      exact_mod_cast Nat.div_mul_le_self (m + 1) H
    have he_cast : (e_exp : ℝ) = ((m + 1 : ℕ) : ℝ) - (((m + 1) / H : ℕ) : ℝ) :=
      Nat.cast_sub (Nat.div_le_self _ _)
    rw [he_cast]
    have hdiv_le : ((m + 1 : ℕ) : ℝ) / (H : ℝ) ≤ (ε / 8) * ((m + 1 : ℕ) : ℝ) := by
      rw [div_eq_mul_one_div]
      have := mul_le_mul_of_nonneg_left h1_H (Nat.cast_nonneg (α := ℝ) (m + 1))
      linarith only [this]
    have hm1_cast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := Nat.cast_succ m
    have h1_minus_nn : 0 ≤ 1 - ε / 8 ∨ ε / 8 > 1 := by
      rcases le_or_gt (ε / 8) 1 with h | h
      · left; linarith
      · right; exact h
    rcases h1_minus_nn with hnn | hbig
    · have : (m : ℝ) * (1 - ε / 8) ≤ ((m + 1 : ℕ) : ℝ) * (1 - ε / 8) := by
        rw [hm1_cast]; nlinarith only [hnn]
      linarith only [this, hdiv_r, hdiv_le]
    · have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hneg : (m : ℝ) * (1 - ε / 8) ≤ 0 := by nlinarith only [hbig, hm_nn]
      have hpos : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) - (((m + 1) / H : ℕ) : ℝ) := by
        rw [← he_cast]; exact Nat.cast_nonneg _
      linarith only [hneg, hpos]
  -- Combine and divide by `m`.
  have hmul_e : ((h * r * (g * L) * e_exp : ℕ) : ℝ) -
      (((g * L + h * r * d) * e_exp : ℕ) : ℝ) =
      (e_exp : ℝ) * (((h * r * (g * L) : ℕ) : ℝ) - ((g * L + h * r * d : ℕ) : ℝ)) := by
    push_cast; ring
  have hpop_e : (e_exp : ℝ) * ((1 - δ) * ((s n : ℝ) * Real.logb 2 (s n))) ≤
      ((h * r * (g * L) * e_exp : ℕ) : ℝ) - (((g * L + h * r * d) * e_exp : ℕ) : ℝ) := by
    rw [hmul_e]
    exact mul_le_mul_of_nonneg_left hpop (Nat.cast_nonneg _)
  have hcomb : ((e_exp : ℝ) * (1 - δ) - (lam + δ) - ε / 8 - (m : ℝ) * (ε / 8)) *
      ((s n : ℝ) * Real.logb 2 (s n)) ≤ (m : ℝ) * Real.logb 2 (Fintype.card Gate : ℝ) := by
    have hmn : (m : ℝ) * (n : ℝ) ≤ (m : ℝ) * ((ε / 8) * ((s n : ℝ) * Real.logb 2 (s n))) :=
      mul_le_mul_of_nonneg_left hn_bound (Nat.cast_nonneg m)
    linarith only [hlog_fin, hover_le, hlog_allow, hC_bound, hpop_e, hmn]
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hlam_m : (lam + 1) ≤ (ε / 8) * (m : ℝ) := by
    have hceil_le : 8 * (lam + 1) / ε ≤ (m : ℝ) := by
      have h1 : 8 * (lam + 1) / ε ≤ (Nat.ceil (8 * (lam + 1) / ε) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (8 * (lam + 1) / ε) : ℝ) ≤ (m : ℝ) := by
        have hnat : Nat.ceil (8 * (lam + 1) / ε) ≤ M_target := by
          have : Nat.ceil (8 * (lam + 1) / ε) + 2 ≤ M_target := le_max_right _ _
          omega
        exact_mod_cast (hnat.trans hm_ge)
      linarith only [h1, h2]
    have hmul := (div_le_iff₀ hε).mp hceil_le
    linarith only [hmul]
  have hm_ge_1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
  have hcoeff : (m : ℝ) * (1 - ε) ≤
      (e_exp : ℝ) * (1 - δ) - (lam + δ) - ε / 8 - (m : ℝ) * (ε / 8) := by
    have h1 : (m : ℝ) * (1 - ε / 8) * (1 - δ) ≤ (e_exp : ℝ) * (1 - δ) :=
      mul_le_mul_of_nonneg_right he_lb (by linarith only [hδ_le_1])
    have h2 : (m : ℝ) * (1 - ε / 8 - δ) ≤ (m : ℝ) * (1 - ε / 8) * (1 - δ) := by
      have hprod : 0 ≤ (m : ℝ) * (ε / 8) * δ := by positivity
      linarith only [hprod]
    have h3 : (m : ℝ) * δ ≤ (m : ℝ) * (ε / 8) := mul_le_mul_of_nonneg_left hδ_le_eps8 hm_pos_r.le
    have h4 : ε / 8 ≤ (m : ℝ) * (ε / 8) := by nlinarith only [hm_ge_1, hε]
    have h5 : 0 ≤ (m : ℝ) * (ε / 8) := by positivity
    linarith only [h1, h2, h3, h4, h5, hlam_m, hδ_le_1]
  have hfinal : (m : ℝ) * ((1 - ε) * ((s n : ℝ) * Real.logb 2 (s n))) ≤
      (m : ℝ) * Real.logb 2 (Fintype.card Gate : ℝ) := by
    calc
      (m : ℝ) * ((1 - ε) * ((s n : ℝ) * Real.logb 2 (s n)))
        = ((m : ℝ) * (1 - ε)) * ((s n : ℝ) * Real.logb 2 (s n)) := by ring
      _ ≤ ((e_exp : ℝ) * (1 - δ) - (lam + δ) - ε / 8 - (m : ℝ) * (ε / 8)) *
            ((s n : ℝ) * Real.logb 2 (s n)) :=
          mul_le_mul_of_nonneg_right hcoeff hE_pos.le
      _ ≤ (m : ℝ) * Real.logb 2 (Fintype.card Gate : ℝ) := hcomb
  exact le_of_mul_le_mul_left hfinal hm_pos_r

/-! ## Section 5: Matching Upper Bounds for `ReadOnceNBP` and `DNNF` -/

section UpperBounds

/-- Explicit syntactic `ReadOnceNBP` accepting exactly a finite set `A ⊆ (Fin N → Bool)`
via disjoint full-assignment paths (size `|A| * N + 2`). -/
def nbpOfFinset {N : ℕ} (hN : 0 < N) (A : Finset (Fin N → Bool)) :
    ReadOnceNBP (Option (Option (↥A × Fin N))) (Fin N) where
  src := none
  sink := some none
  edge u ℓ v :=
    (u = none ∧ ℓ = .free ∧ ∃ f : ↥A, v = some (some (f, ⟨0, hN⟩))) ∨
    (∃ (f : ↥A) (i : Fin N) (hi : i.val + 1 < N),
      u = some (some (f, i)) ∧ ℓ = .lit i (f.1 i) ∧
      v = some (some (f, ⟨i.val + 1, hi⟩))) ∨
    (∃ (f : ↥A) (i : Fin N), i.val + 1 = N ∧
      u = some (some (f, i)) ∧ ℓ = .lit i (f.1 i) ∧ v = some none)
  rank
    | none => 0
    | some (some (_, i)) => i.val + 1
    | some none => N + 1
  acyclic u ℓ v h := by
    rcases h with ⟨rfl, _, f, rfl⟩ | ⟨f, i, hi, rfl, _, rfl⟩ | ⟨f, i, hi, rfl, _, rfl⟩
    · simp
    · simp
    · simp
  readOnce ls hpath := by
    have aux : ∀ {u v : Option (Option (↥A × Fin N))} {ls : List (EdgeLabel (Fin N))},
        NBPPath (fun u ℓ v =>
          (u = none ∧ ℓ = .free ∧ ∃ f : ↥A, v = some (some (f, ⟨0, hN⟩))) ∨
          (∃ (f : ↥A) (i : Fin N) (hi : i.val + 1 < N),
            u = some (some (f, i)) ∧ ℓ = .lit i (f.1 i) ∧
            v = some (some (f, ⟨i.val + 1, hi⟩))) ∨
          (∃ (f : ↥A) (i : Fin N), i.val + 1 = N ∧
            u = some (some (f, i)) ∧ ℓ = .lit i (f.1 i) ∧ v = some none))
          u v ls →
        v = some none →
        NoDupVars ls ∧
        (∀ f i, u = some (some (f, i)) → ∀ x ∈ testedVars ls, i.val ≤ x.val) := by
      intro u v ls p
      induction p with
      | nil _ =>
        intro hv
        subst hv
        exact ⟨trivial, fun _ _ h => by cases h⟩
      | @cons u v w ℓ ls' he rest ih =>
        intro hw
        obtain ⟨ih1, ih2⟩ := ih hw
        rcases he with ⟨rfl, rfl, f, rfl⟩ | ⟨f, i, hi, rfl, rfl, rfl⟩ | ⟨f, i, hi, rfl, rfl, rfl⟩
        · refine ⟨ih1, fun _ _ h => by cases h⟩
        · have hnot : i ∉ testedVars ls' := by
            intro hmem
            have hle := ih2 f ⟨i.val + 1, hi⟩ rfl i hmem
            simp at hle
          refine ⟨⟨hnot, ih1⟩, fun f' i' hEq x hx => ?_⟩
          cases hEq
          simp only [testedVars, EdgeLabel.varSet, mem_union, mem_singleton] at hx
          rcases hx with rfl | hx2
          · exact le_rfl
          · have hle := ih2 f ⟨i.val + 1, hi⟩ rfl x hx2
            simp at hle; omega
        · have hnil : ls' = [] := by
            cases rest with
            | nil => rfl
            | cons he' _ =>
              rcases he' with ⟨h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ <;> cases h
          subst hnil
          refine ⟨⟨by simp [testedVars], trivial⟩, fun f' i' hEq x hx => ?_⟩
          cases hEq
          simp only [testedVars, EdgeLabel.varSet, union_empty, mem_singleton] at hx
          subst hx; exact le_rfl
    exact (aux hpath rfl).1

private theorem nbpOfFinset_accepts_iff {N : ℕ} (hN : 0 < N) (A : Finset (Fin N → Bool))
    (g : Fin N → Bool) :
    (nbpOfFinset hN A).Accepts g ↔ g ∈ A := by
  constructor
  · rintro ⟨ls, hpath, hsat⟩
    -- Forward: extract the chosen branch `f : ↥A` and verify `g x = f.1 x` for all `x`.
    have hwalk : ∀ (f : ↥A) (i : Fin N) (ls' : List (EdgeLabel (Fin N))),
        (nbpOfFinset hN A).Path (some (some (f, i))) (some none) ls' →
        SatisfiesPath g ls' → ∀ x : Fin N, i.val ≤ x.val → g x = f.1 x := by
      intro f i ls' p
      suffices aux : ∀ d : ℕ, ∀ (i : Fin N) (ls' : List (EdgeLabel (Fin N))),
          N - i.val = d →
          (nbpOfFinset hN A).Path (some (some (f, i))) (some none) ls' →
          SatisfiesPath g ls' → ∀ x : Fin N, i.val ≤ x.val → g x = f.1 x from
        aux (N - i.val) i ls' rfl p
      intro d
      induction d with
      | zero => intro i _ hd; have := i.isLt; omega
      | succ d ih =>
        intro i ls' hd p hsat' x hx
        cases p with
        | cons he rest =>
          rcases he with ⟨h, _⟩ | ⟨f', i', hi', hEq, rfl, rfl⟩ | ⟨f', i', hi', hEq, rfl, rfl⟩
          · cases h
          · cases hEq
            have hgi : g i = f.1 i := hsat' _ (List.mem_cons_self ..)
            rcases Nat.eq_or_lt_of_le hx with heq | hlt
            · exact (Fin.ext heq.symm) ▸ hgi
            · exact ih ⟨i.val + 1, hi'⟩ _ (by simp; omega) rest
                (fun ℓ hℓ => hsat' ℓ (List.mem_cons_of_mem _ hℓ)) x hlt
          · cases hEq
            have hgi : g i = f.1 i := hsat' _ (List.mem_cons_self ..)
            have hxi : x = i := Fin.ext (by have := x.isLt; omega)
            subst hxi; exact hgi
    cases hpath with
    | cons he rest =>
      rcases he with ⟨_, rfl, f, rfl⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩
      · have hEq : g = f.1 := funext fun x =>
          hwalk f ⟨0, hN⟩ _ rest (fun ℓ hℓ => hsat ℓ (List.mem_cons_of_mem _ hℓ)) x (Nat.zero_le _)
        rw [hEq]; exact f.2
      · cases h
      · cases h
  · intro hg
    let f : ↥A := ⟨g, hg⟩
    -- Build the path from `(f, i)` to `sink` by descending induction on `N - i`.
    have hbuild : ∀ d : ℕ, ∀ i : Fin N, N - i.val = d →
        ∃ ls, (nbpOfFinset hN A).Path (some (some (f, i))) (some none) ls ∧
          SatisfiesPath g ls := by
      intro d
      induction d with
      | zero => intro i hd; have := i.isLt; omega
      | succ d ih =>
        intro i hd
        by_cases hlt : i.val + 1 < N
        · obtain ⟨ls, hpath, hsat⟩ := ih ⟨i.val + 1, hlt⟩ (by simp; omega)
          refine ⟨.lit i (f.1 i) :: ls, .cons ?_ hpath, ?_⟩
          · exact Or.inr (Or.inl ⟨f, i, hlt, rfl, rfl, rfl⟩)
          · intro ℓ hℓ
            rcases List.mem_cons.mp hℓ with rfl | hℓ'
            · rfl
            · exact hsat ℓ hℓ'
        · refine ⟨[.lit i (f.1 i)], .cons ?_ (.nil _), ?_⟩
          · exact Or.inr (Or.inr ⟨f, i, by omega, rfl, rfl, rfl⟩)
          · intro ℓ hℓ
            simp only [List.mem_singleton] at hℓ
            subst hℓ; rfl
    obtain ⟨ls, hpath, hsat⟩ := hbuild N ⟨0, hN⟩ (by simp)
    refine ⟨.free :: ls, .cons (Or.inl ⟨rfl, rfl, f, rfl⟩) hpath, ?_⟩
    intro ℓ hℓ
    rcases List.mem_cons.mp hℓ with rfl | hℓ'
    · trivial
    · exact hsat ℓ hℓ'

/-- Matching upper bound for Theorem 1 (`ReadOnceNBP`):
for any `ε > 0` and any `s : ℕ → ℕ` with `n ≤ s n`, eventually there is a syntactic
`ReadOnceNBP S (Fin (2^n))` accepting exactly `A_{s n}` with
`log₂ |S| ≤ (1 + ε) * s n * log₂(s n)`. -/
theorem theorem1_nbp_upper (ε : ℝ) (hε : 0 < ε)
    (s : ℕ → ℕ) (hns : ∀ n, n ≤ s n) :
    ∃ n₀, ∀ n ≥ n₀,
      ∃ (S : Type) (_ : Fintype S) (P : ReadOnceNBP S (Fin (2 ^ n))),
        (∀ f, P.Accepts f ↔ Cost (bitBank n) (s n) {f}) ∧
        Real.logb 2 (Fintype.card S : ℝ) ≤
          (1 + ε) * ((s n : ℝ) * Real.logb 2 (s n)) := by
  obtain ⟨n₁, hn₁⟩ := logb_allowed_le_bitBank 1 le_rfl (ε / 2) (by positivity) s hns
  let K_n : ℕ := Nat.ceil (4 / ε) + 4
  refine ⟨max n₁ (2 ^ K_n), fun n hn => ?_⟩
  have hn₁' : n₁ ≤ n := le_of_max_le_left hn
  have hnKn' : 2 ^ K_n ≤ n := le_of_max_le_right hn
  have hsn_ge_n : n ≤ s n := hns n
  have hsn_pos : 1 ≤ s n := by
    have : 1 ≤ 2 ^ K_n := Nat.one_le_two_pow
    omega
  have hlog_ge_Kn : (K_n : ℝ) ≤ Real.logb 2 (s n) := by
    have hpow : 2 ^ K_n ≤ s n := hnKn'.trans hsn_ge_n
    have hlog : K_n ≤ Nat.log 2 (s n) :=
      (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hpow
    exact (Nat.cast_le.mpr hlog).trans (nat_log_le_logb hsn_pos)
  let A : Finset (Fin (2 ^ n) → Bool) := univ.filter fun f => Cost (bitBank n) (s n) {f}
  let P := nbpOfFinset (Nat.two_pow_pos n) A
  refine ⟨Option (Option (↥A × Fin (2 ^ n))), inferInstance, P, ?_, ?_⟩
  · intro f
    rw [nbpOfFinset_accepts_iff]
    simp [A]
  · have hA_pos : 1 ≤ A.card := by
      refine Finset.card_pos.mpr ⟨fun _ => false, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      exact Cost.free (Set.singleton_subset_iff.mpr (false_mem_bitBank n))
    have hcard_eq : Fintype.card (Option (Option (↥A × Fin (2 ^ n)))) =
        A.card * 2 ^ n + 2 := by
      simp [Fintype.card_option, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
    have hcard_le : Fintype.card (Option (Option (↥A × Fin (2 ^ n)))) ≤ 4 * 2 ^ n * A.card := by
      rw [hcard_eq]
      have h2n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      nlinarith
    have hA_eq : A.card = Fintype.card {f : Wire (Fin (2 ^ n)) // Cost (bitBank n) (s n) {f}} := by
      rw [← Fintype.card_coe A]
      refine Fintype.card_congr
        { toFun := fun x => ⟨x.1, (mem_filter.mp x.2).2⟩
          invFun := fun x => ⟨x.1, mem_filter.mpr ⟨mem_univ _, x.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hlog2_1 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
    have hlog_card : Real.logb 2 (Fintype.card (Option (Option (↥A × Fin (2 ^ n)))) : ℝ) ≤
        2 + (n : ℝ) + Real.logb 2 (A.card : ℝ) := by
      have hpos : (0 : ℝ) < (Fintype.card (Option (Option (↥A × Fin (2 ^ n)))) : ℝ) := by
        rw [hcard_eq]; positivity
      have hle_r : (Fintype.card (Option (Option (↥A × Fin (2 ^ n)))) : ℝ) ≤
          (2 : ℝ) ^ (2 : ℕ) * (2 : ℝ) ^ n * (A.card : ℝ) := by
        have : ((Fintype.card (Option (Option (↥A × Fin (2 ^ n)))) : ℕ) : ℝ) ≤
            ((4 * 2 ^ n * A.card : ℕ) : ℝ) := Nat.cast_le.mpr hcard_le
        simpa [Nat.cast_mul, Nat.cast_pow, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num] using this
      have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hpos hle_r
      rw [Real.logb_mul (by positivity) (Nat.cast_pos.mpr hA_pos).ne',
        Real.logb_mul (by positivity) (by positivity),
        Real.logb_pow, Real.logb_pow, hlog2_1, mul_one, mul_one] at h1
      simpa using h1
    have hlog_A : Real.logb 2 (A.card : ℝ) ≤
        (1 + ε / 2) * ((s n : ℝ) * Real.logb 2 (s n)) := by
      have h := hn₁ n hn₁'
      have hfl : ⌊(1 : ℝ) * (s n : ℝ)⌋₊ = s n := by simp
      rw [hA_eq]
      simpa [hfl] using h
    have h2n_bound : 2 + (n : ℝ) ≤ (ε / 2) * ((s n : ℝ) * Real.logb 2 (s n)) := by
      have hKn_ge : 4 / ε ≤ (K_n : ℝ) := by
        have h1 : 4 / ε ≤ (Nat.ceil (4 / ε) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (4 / ε) : ℝ) ≤ (K_n : ℝ) := by
          exact_mod_cast (by omega : Nat.ceil (4 / ε) ≤ K_n)
        linarith only [h1, h2]
      have h1 : 2 ≤ (ε / 2) * Real.logb 2 (s n) := by
        have h := (div_le_iff₀ hε).mp (hKn_ge.trans hlog_ge_Kn)
        linarith only [h]
      have hn2_le : 2 + (n : ℝ) ≤ 2 * (s n : ℝ) := by
        have h2 : 2 ≤ s n := by
          have : 2 ≤ 2 ^ K_n := by
            have : 1 ≤ K_n := by omega
            calc 2 = 2 ^ 1 := (pow_one 2).symm
              _ ≤ 2 ^ K_n := Nat.pow_le_pow_right (by decide) this
          omega
        have hn_r : (n : ℝ) ≤ (s n : ℝ) := Nat.cast_le.mpr hsn_ge_n
        have h2_r : (2 : ℝ) ≤ (s n : ℝ) := by exact_mod_cast h2
        linarith
      have hmul := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) (s n))
      linarith only [hn2_le, hmul]
    linarith only [hlog_card, hlog_A, h2n_bound]

/-- Explicit `DNNF` accepting exactly a finite set `A ⊆ (Fin N → Bool)` as a disjunction of
complete-assignment conjunctions (size `1 + |A| + 2 * N`). -/
def dnnfOfFinsetNNF {N : ℕ} (A : Finset (Fin N → Bool)) :
    NNF (Unit ⊕ ↥A ⊕ (Fin N × Bool)) (Fin N) where
  root := Sum.inl ()
  kind
    | Sum.inl () => .orGate ((univ : Finset ↥A).toList.map fun f => Sum.inr (Sum.inl f))
    | Sum.inr (Sum.inl f) =>
      .andGate ((List.finRange N).map fun x => Sum.inr (Sum.inr (x, f.1 x)))
    | Sum.inr (Sum.inr (x, b)) => .lit x b
  rank
    | Sum.inl () => 2
    | Sum.inr (Sum.inl _) => 1
    | Sum.inr (Sum.inr _) => 0
  acyclic g c hc := by
    cases g with
    | inl u =>
      simp only [GateKind.children, List.mem_map] at hc
      obtain ⟨f, _, rfl⟩ := hc
      simp
    | inr g' =>
      cases g' with
      | inl f =>
        simp only [GateKind.children, List.mem_map] at hc
        obtain ⟨x, _, rfl⟩ := hc
        simp
      | inr xb =>
        simp [GateKind.children] at hc

def dnnfOfFinset {N : ℕ} (A : Finset (Fin N → Bool)) :
    DNNF (Unit ⊕ ↥A ⊕ (Fin N × Bool)) (Fin N) where
  toNNF := dnnfOfFinsetNNF A
  decomp g cs hk := by
    cases g with
    | inl _ => cases hk
    | inr g' =>
      cases g' with
      | inl f =>
        cases hk
        rw [List.pairwise_map]
        refine (List.nodup_finRange N).imp fun {x y} hne => ?_
        have hx : (dnnfOfFinsetNNF A).support (Sum.inr (Sum.inr (x, f.1 x))) = {x} :=
          (dnnfOfFinsetNNF A).support_lit rfl
        have hy : (dnnfOfFinsetNNF A).support (Sum.inr (Sum.inr (y, f.1 y))) = {y} :=
          (dnnfOfFinsetNNF A).support_lit rfl
        rw [hx, hy]
        exact Finset.disjoint_singleton.mpr hne
      | inr _ => cases hk

private theorem dnnfOfFinset_accepts_iff {N : ℕ} (A : Finset (Fin N → Bool))
    (g : Fin N → Bool) :
    (dnnfOfFinset A).Accepts g ↔ g ∈ A := by
  unfold NNF.Accepts
  change (dnnfOfFinsetNNF A).eval g (Sum.inl ()) = true ↔ g ∈ A
  rw [(dnnfOfFinsetNNF A).eval_or_eq_true rfl]
  constructor
  · rintro ⟨c, hc, hce⟩
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hc
    rw [(dnnfOfFinsetNNF A).eval_and_eq_true rfl] at hce
    have hEq : g = f.1 := funext fun x => by
      have hx := hce (Sum.inr (Sum.inr (x, f.1 x)))
        (List.mem_map.mpr ⟨x, List.mem_finRange x, rfl⟩)
      rw [(dnnfOfFinsetNNF A).eval_lit rfl, decide_eq_true_eq] at hx
      exact hx
    rw [hEq]; exact f.2
  · intro hg
    let f : ↥A := ⟨g, hg⟩
    refine ⟨Sum.inr (Sum.inl f),
      List.mem_map.mpr ⟨f, mem_toList.mpr (mem_univ f), rfl⟩, ?_⟩
    rw [(dnnfOfFinsetNNF A).eval_and_eq_true rfl]
    intro c hc
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hc
    rw [(dnnfOfFinsetNNF A).eval_lit rfl, decide_eq_true_eq]

/-- Each occurrence in a child list costs one wire, including repeated inputs. -/
def DNNF.wireCount {Gate X : Type} [Fintype Gate] (C : DNNF Gate X) : ℕ :=
  ∑ g, (C.kind g).children.length

theorem dnnfOfFinset_wires {N : ℕ} (A : Finset (Fin N → Bool)) :
    (dnnfOfFinset A).wireCount = A.card + A.card * N := by
  simp [DNNF.wireCount, Fintype.sum_sum_type, dnnfOfFinset, dnnfOfFinsetNNF,
    GateKind.children]

/-- Matching upper bound for Theorem 1 (`DNNF`):
for any `ε > 0` and any `s : ℕ → ℕ` with `n ≤ s n`, eventually there is a
`DNNF Gate (Fin (2^n))` accepting exactly `A_{s n}` with
`log₂ |Gate| ≤ (1 + ε) * s n * log₂(s n)`. -/
theorem theorem1_dnnf_gate_wire_upper (ε : ℝ) (hε : 0 < ε)
    (s : ℕ → ℕ) (hns : ∀ n, n ≤ s n) :
    ∃ n₀, ∀ n ≥ n₀,
      ∃ (Gate : Type) (_ : Fintype Gate) (C : DNNF Gate (Fin (2 ^ n))),
        (∀ f, C.Accepts f ↔ Cost (bitBank n) (s n) {f}) ∧
        Real.logb 2 (Fintype.card Gate : ℝ) ≤
          (1 + ε) * ((s n : ℝ) * Real.logb 2 (s n)) ∧
        Real.logb 2 (C.wireCount : ℝ) ≤
          (1 + ε) * ((s n : ℝ) * Real.logb 2 (s n)) := by
  obtain ⟨n₁, hn₁⟩ := logb_allowed_le_bitBank 1 le_rfl (ε / 2) (by positivity) s hns
  let K_n : ℕ := Nat.ceil (4 / ε) + 4
  refine ⟨max n₁ (2 ^ K_n), fun n hn => ?_⟩
  have hn₁' : n₁ ≤ n := le_of_max_le_left hn
  have hnKn' : 2 ^ K_n ≤ n := le_of_max_le_right hn
  have hsn_ge_n : n ≤ s n := hns n
  have hsn_pos : 1 ≤ s n := by
    have : 1 ≤ 2 ^ K_n := Nat.one_le_two_pow
    omega
  have hlog_ge_Kn : (K_n : ℝ) ≤ Real.logb 2 (s n) := by
    have hpow : 2 ^ K_n ≤ s n := hnKn'.trans hsn_ge_n
    have hlog : K_n ≤ Nat.log 2 (s n) :=
      (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hpow
    exact (Nat.cast_le.mpr hlog).trans (nat_log_le_logb hsn_pos)
  let A : Finset (Fin (2 ^ n) → Bool) := univ.filter fun f => Cost (bitBank n) (s n) {f}
  let C := dnnfOfFinset A
  refine ⟨Unit ⊕ ↥A ⊕ (Fin (2 ^ n) × Bool), inferInstance, C, ?_, ?_⟩
  · intro f
    rw [dnnfOfFinset_accepts_iff]
    simp [A]
  · have hA_pos : 1 ≤ A.card := by
      refine Finset.card_pos.mpr ⟨fun _ => false, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      exact Cost.free (Set.singleton_subset_iff.mpr (false_mem_bitBank n))
    have hcard_eq : Fintype.card (Unit ⊕ ↥A ⊕ (Fin (2 ^ n) × Bool)) =
        1 + A.card + 2 ^ n * 2 := by
      simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
      ring
    have hcard_le : Fintype.card (Unit ⊕ ↥A ⊕ (Fin (2 ^ n) × Bool)) ≤ 4 * 2 ^ n * A.card := by
      rw [hcard_eq]
      have h2n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      nlinarith
    have hA_eq : A.card = Fintype.card {f : Wire (Fin (2 ^ n)) // Cost (bitBank n) (s n) {f}} := by
      rw [← Fintype.card_coe A]
      refine Fintype.card_congr
        { toFun := fun x => ⟨x.1, (mem_filter.mp x.2).2⟩
          invFun := fun x => ⟨x.1, mem_filter.mpr ⟨mem_univ _, x.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hlog2_1 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
    have hlog_card (w : ℕ) (hw : 0 < w) (hle : w ≤ 4 * 2 ^ n * A.card) :
        Real.logb 2 (w : ℝ) ≤ 2 + (n : ℝ) + Real.logb 2 (A.card : ℝ) := by
      have hpos := (Nat.cast_pos (α := ℝ)).mpr hw
      have hle_r : (w : ℝ) ≤ (2 : ℝ) ^ (2 : ℕ) * (2 : ℝ) ^ n * (A.card : ℝ) := by
        simpa [Nat.cast_mul, Nat.cast_pow, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num]
          using (Nat.cast_le (α := ℝ)).mpr hle
      have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hpos hle_r
      rw [Real.logb_mul (by positivity) (Nat.cast_pos.mpr hA_pos).ne',
        Real.logb_mul (by positivity) (by positivity),
        Real.logb_pow, Real.logb_pow, hlog2_1, mul_one, mul_one] at h1
      simpa using h1
    have hlog_A : Real.logb 2 (A.card : ℝ) ≤
        (1 + ε / 2) * ((s n : ℝ) * Real.logb 2 (s n)) := by
      have h := hn₁ n hn₁'
      have hfl : ⌊(1 : ℝ) * (s n : ℝ)⌋₊ = s n := by simp
      rw [hA_eq]
      simpa [hfl] using h
    have h2n_bound : 2 + (n : ℝ) ≤ (ε / 2) * ((s n : ℝ) * Real.logb 2 (s n)) := by
      have hKn_ge : 4 / ε ≤ (K_n : ℝ) := by
        have h1 : 4 / ε ≤ (Nat.ceil (4 / ε) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (4 / ε) : ℝ) ≤ (K_n : ℝ) := by
          exact_mod_cast (by omega : Nat.ceil (4 / ε) ≤ K_n)
        linarith only [h1, h2]
      have h1 : 2 ≤ (ε / 2) * Real.logb 2 (s n) := by
        have h := (div_le_iff₀ hε).mp (hKn_ge.trans hlog_ge_Kn)
        linarith only [h]
      have hn2_le : 2 + (n : ℝ) ≤ 2 * (s n : ℝ) := by
        have h2 : 2 ≤ s n := by
          have : 2 ≤ 2 ^ K_n := by
            have : 1 ≤ K_n := by omega
            calc 2 = 2 ^ 1 := (pow_one 2).symm
              _ ≤ 2 ^ K_n := Nat.pow_le_pow_right (by decide) this
          omega
        have hn_r : (n : ℝ) ≤ (s n : ℝ) := Nat.cast_le.mpr hsn_ge_n
        have h2_r : (2 : ℝ) ≤ (s n : ℝ) := by exact_mod_cast h2
        linarith
      have hmul := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) (s n))
      linarith only [hn2_le, hmul]
    have hbudget : 2 + (n : ℝ) + Real.logb 2 (A.card : ℝ) ≤
        (1 + ε) * ((s n : ℝ) * Real.logb 2 (s n)) := by
      linarith only [hlog_A, h2n_bound]
    refine ⟨(hlog_card _ (by rw [hcard_eq]; positivity) hcard_le).trans hbudget, ?_⟩
    change Real.logb 2 ((dnnfOfFinset A).wireCount : ℝ) ≤ _
    rw [dnnfOfFinset_wires]
    apply le_trans _ hbudget
    apply hlog_card _ (by positivity)
    have h2n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    nlinarith

theorem theorem1_dnnf_upper (ε : ℝ) (hε : 0 < ε)
    (s : ℕ → ℕ) (hns : ∀ n, n ≤ s n) :
    ∃ n₀, ∀ n ≥ n₀,
      ∃ (Gate : Type) (_ : Fintype Gate) (C : DNNF Gate (Fin (2 ^ n))),
        (∀ f, C.Accepts f ↔ Cost (bitBank n) (s n) {f}) ∧
        Real.logb 2 (Fintype.card Gate : ℝ) ≤
          (1 + ε) * ((s n : ℝ) * Real.logb 2 (s n)) := by
  obtain ⟨n₀, h⟩ := theorem1_dnnf_gate_wire_upper ε hε s hns
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨G, inst, C, hacc, hg, _⟩ := h n hn
  exact ⟨G, inst, C, hacc, hg⟩

end UpperBounds

#check theorem1_nbp_fixed_gap_lower
#check theorem1_dnnf_fixed_gap_lower
#check theorem1_nbp_upper
#check theorem1_dnnf_upper
#print axioms theorem1_nbp_fixed_gap_lower
#print axioms theorem1_dnnf_fixed_gap_lower
#print axioms theorem1_nbp_upper
#print axioms theorem1_dnnf_upper
#check theorem1_dnnf_gate_wire_upper
#print axioms theorem1_dnnf_gate_wire_upper

end
end AdaptiveMCSP
