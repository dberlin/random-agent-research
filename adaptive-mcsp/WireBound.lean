module

public import Theorem1GrowingGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
namespace AdaptiveMCSP
open Finset Classical Filter
noncomputable section

namespace DNNF
variable {G X : Type} [Fintype G] (C : DNNF G X)

/-- It suffices to keep the root and every gate used as an input, even if the
original gate universe contains arbitrarily many isolated gates. -/
private def used : Finset G :=
  insert C.root (univ.biUnion fun g => (C.kind g).children.toFinset)

private def index (g : G) : ↥C.used :=
  if h : g ∈ C.used then ⟨g, h⟩ else ⟨C.root, mem_insert_self ..⟩

private theorem index_child {g c : G} (h : c ∈ (C.kind g).children) :
    (C.index c).val = c := by
  have hc : c ∈ C.used := mem_insert_of_mem (mem_biUnion.mpr
    ⟨g, mem_univ _, List.mem_toFinset.mpr h⟩)
  simp [index, hc]

private def compactKind (g : ↥C.used) : GateKind (↥C.used) X :=
  match C.kind g.val with
  | .const b => .const b
  | .lit x b => .lit x b
  | .andGate cs => .andGate (cs.map C.index)
  | .orGate cs => .orGate (cs.map C.index)

private def compactNNF : NNF (↥C.used) X where
  root := ⟨C.root, mem_insert_self ..⟩
  rank g := C.rank g.val
  kind := C.compactKind
  acyclic g c hc := by
    have he : (C.compactKind g).children = (C.kind g.val).children.map C.index := by
      unfold compactKind
      cases C.kind g.val <;> rfl
    rw [he] at hc
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hc
    rw [C.index_child hu]
    exact C.acyclic _ _ hu

private theorem exists_index {cs : List G} {p : ↥C.used → Prop} :
    (∃ v ∈ cs.map C.index, p v) ↔ ∃ c ∈ cs, p (C.index c) := by
  constructor
  · rintro ⟨v, hv, hp⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hv
    exact ⟨c, hc, hp⟩
  · rintro ⟨c, hc, hp⟩
    exact ⟨_, List.mem_map.mpr ⟨c, hc, rfl⟩, hp⟩

private theorem compact_spec (g : ↥C.used) :
    C.compactNNF.support g = C.support g.val ∧
    ∀ f, C.compactNNF.eval f g = true ↔ C.eval f g.val = true := by
  suffices aux : ∀ k, ∀ u : ↥C.used, C.rank u.val = k →
      C.compactNNF.support u = C.support u.val ∧
      ∀ f, C.compactNNF.eval f u = true ↔ C.eval f u.val = true from aux _ g rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro u hu
    have child (c : G) (hc : c ∈ (C.kind u.val).children) :
        C.compactNNF.support (C.index c) = C.support c ∧
        ∀ f, C.compactNNF.eval f (C.index c) = true ↔ C.eval f c = true := by
      have h := ih (C.rank c) (hu ▸ C.acyclic _ _ hc) (C.index c) (by rw [C.index_child hc])
      rwa [C.index_child hc] at h
    cases hk : C.kind u.val with
    | const b =>
      have he : C.compactNNF.kind u = .const b := by simp [compactNNF, compactKind, hk]
      exact ⟨by rw [NNF.support_const _ he, NNF.support_const _ hk], fun f => by
        rw [NNF.eval_const _ he, NNF.eval_const _ hk]⟩
    | lit x b =>
      have he : C.compactNNF.kind u = .lit x b := by simp [compactNNF, compactKind, hk]
      exact ⟨by rw [NNF.support_lit _ he, NNF.support_lit _ hk], fun f => by
        rw [NNF.eval_lit _ he, NNF.eval_lit _ hk]⟩
    | andGate cs =>
      have he : C.compactNNF.kind u = .andGate (cs.map C.index) := by
        simp [compactNNF, compactKind, hk]
      rw [hk, GateKind.children] at child
      constructor
      · ext x
        rw [NNF.mem_support_and _ he, NNF.mem_support_and _ hk, C.exists_index]
        exact exists_congr fun c => and_congr_right fun hc => by rw [(child c hc).1]
      · intro f
        rw [NNF.eval_and_eq_true _ he, NNF.eval_and_eq_true _ hk, List.forall_mem_map]
        exact forall_congr' fun c => forall_congr' fun hc => (child c hc).2 f
    | orGate cs =>
      have he : C.compactNNF.kind u = .orGate (cs.map C.index) := by
        simp [compactNNF, compactKind, hk]
      rw [hk, GateKind.children] at child
      constructor
      · ext x
        rw [NNF.mem_support_or _ he, NNF.mem_support_or _ hk, C.exists_index]
        exact exists_congr fun c => and_congr_right fun hc => by rw [(child c hc).1]
      · intro f
        rw [NNF.eval_or_eq_true _ he, NNF.eval_or_eq_true _ hk, C.exists_index]
        exact exists_congr fun c => and_congr_right fun hc => (child c hc).2 f

theorem gates_le_wires_add_one :
    ∃ (H : Type) (_ : Fintype H) (D : DNNF H X),
      Fintype.card H ≤ C.wireCount + 1 ∧ (∀ f, D.Accepts f ↔ C.Accepts f) := by
  let D : DNNF (↥C.used) X := {
    toNNF := C.compactNNF
    decomp := by
      intro g cs he
      change C.compactKind g = .andGate cs at he
      unfold compactKind at he
      cases hk : C.kind g.val <;> rw [hk] at he <;> cases he
      rw [List.pairwise_map]
      refine (C.decomp _ _ hk).imp_of_mem fun {a b} ha hb hab => ?_
      rw [(C.compact_spec _).1, (C.compact_spec _).1,
        C.index_child (g := g.val) (c := a) (by simp [hk, GateKind.children, ha]),
        C.index_child (g := g.val) (c := b) (by simp [hk, GateKind.children, hb])]
      exact hab }
  refine ⟨↥C.used, inferInstance, D, ?_, fun f => (C.compact_spec C.compactNNF.root).2 f⟩
  rw [Fintype.card_coe]
  exact (card_insert_le ..).trans (Nat.add_le_add_right
    (card_biUnion_le.trans (sum_le_sum fun _ _ => List.toFinset_card_le _)) 1)

end DNNF

/-- Theorem 1 with wires as the size measure, with no reachability or fan-in premise. -/
theorem theorem1_dnnf_wire_lower
    (C ε_gap : ℝ) (hε_gap : 0 < ε_gap) (ε : ℝ) (hε : 0 < ε)
    (s : ℕ → ℕ) (hns : ∀ n, n ≤ s n)
    (lam : ℕ → ℝ) (hlam_ge : ∀ n, 1 ≤ lam n) (hlam_le : ∀ n, lam n ≤ (s n : ℝ) ^ C)
    (ho : Tendsto (fun n => (s n : ℝ) * Real.logb 2 (s n) * (lam n) ^ (2 + ε_gap) /
      (2 : ℝ) ^ n) atTop (nhds 0)) :
    ∃ n₀, ∀ n ≥ n₀, ∀ (G : Type) [Fintype G] (D : DNNF G (Fin (2 ^ n))),
      (∀ f : Wire (Fin (2 ^ n)), Cost (bitBank n) (s n) {f} → D.Accepts f) →
      (∀ f : Wire (Fin (2 ^ n)), D.Accepts f → Cost (bitBank n) ⌊lam n * (s n : ℝ)⌋₊ {f}) →
      (1 - ε) * ((s n : ℝ) * Real.logb 2 (s n)) ≤ Real.logb 2 (D.wireCount : ℝ) := by
  let δ := min (ε / 2) (1 / 2)
  have hd : 0 < δ := lt_min (by positivity) (by norm_num)
  obtain ⟨n₀, bound⟩ := theorem1_dnnf_growing_gap_lower C ε_gap hε_gap δ hd s hns
    lam hlam_ge hlam_le ho
  refine ⟨max n₀ (⌈2 / ε⌉₊ + 2), ?_⟩
  intro n hn G inst D cov sound
  obtain ⟨H, hf, D', hcard, he⟩ := D.gates_le_wires_add_one
  have low := bound n (le_of_max_le_left hn) H D'
    (fun f h => (he f).mpr (cov f h)) (fun f h => sound f ((he f).mp h))
  have hs := (le_of_max_le_right hn).trans (hns n)
  have hs2 : (2 : ℝ) ≤ s n := by exact_mod_cast (by omega : 2 ≤ s n)
  have hl : 1 ≤ Real.logb 2 (s n) := by
    simpa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using
      Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hs2
  let E := (s n : ℝ) * Real.logb 2 (s n)
  have hsE : (s n : ℝ) ≤ E := le_mul_of_one_le_right (by positivity) hl
  have hE := hs2.trans hsE
  have hpaid : 2 ≤ E * ε := (div_le_iff₀ hε).mp ((Nat.le_ceil (2 / ε)).trans
    ((Nat.cast_le.mpr (by omega : ⌈2 / ε⌉₊ ≤ s n)).trans hsE))
  have hp : (0 : ℝ) < Fintype.card H := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨D'.root⟩)
  have hhalf : δ ≤ 1 / 2 := min_le_right _ _
  have hw : 0 < D.wireCount := by
    by_contra! hz
    have one : Fintype.card H = 1 := by
      have : 0 < Fintype.card H := Nat.cast_pos.mp hp
      omega
    rw [one, Nat.cast_one, Real.logb_one] at low
    change (1 - δ) * E ≤ 0 at low
    nlinarith
  have hle : (Fintype.card H : ℝ) ≤ 2 * (D.wireCount : ℝ) := by
    exact_mod_cast (by omega : Fintype.card H ≤ 2 * D.wireCount)
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) hp hle
  rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)] at hlog
  have hde : δ ≤ ε / 2 := min_le_left _ _
  change (1 - δ) * E ≤ _ at low
  change (1 - ε) * E ≤ _
  linarith only [low, hlog, hpaid, mul_le_mul_of_nonneg_right hde (by linarith : 0 ≤ E)]

#check theorem1_dnnf_wire_lower
#print axioms theorem1_dnnf_wire_lower
end
end AdaptiveMCSP
