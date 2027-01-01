module

public import PromiseEndpointMatch

@[expose] public section
noncomputable section
namespace PartialComposition.Endpoint
open Finset Spectral
open scoped Classical
variable {I Ω : Type} [Fintype Ω] {B : Bits I Ω} {g : Promise Ω} {r i : ℕ}
    {α β p q u v : V Ω}

omit [Fintype Ω] in
lemma Matched.add (a : Matched B α β i p q) (b : Matched B α β i u v) :
    Matched B α β i (p+u) (q+v) := by
  obtain ⟨s,hs,rfl,rfl⟩ := a
  obtain ⟨t,ht,rfl,rfl⟩ := b
  refine ⟨_,hs.add ht,?_,?_⟩ <;> funext x <;> simp only [encode,Pi.add_apply,mul_add]

omit [Fintype Ω] in
lemma Matched.smul (a : Matched B α β i p q) (t : ℝ) : Matched B α β i (t • p) (t • q) := by
  obtain ⟨s,hs,rfl,rfl⟩ := a
  refine ⟨_,hs.smul t,?_,?_⟩ <;> funext x <;> simp only [encode,Pi.smul_apply,smul_eq_mul,mul_left_comm t]

abbrev low (B : Bits I Ω) (μ : V Ω) (r j : ℕ) := filtration B.coord (amp μ) (r+1) j
abbrev cut (B : Bits I Ω) (μ : V Ω) (r j : ℕ) := P B.coord (amp μ) (r+1) j

omit [Fintype Ω] in
lemma mem_low (le : i ≤ r) : p ∈ low B α r (i+1) ↔ ∃ s, Deg B.coord i s ∧ encode α s = p := by
  rw [low,level _ _ _ _ (Nat.lt_succ_of_le le)]
  exact exists_congr fun _ => and_congr_right fun _ => funext_iff.symm

omit [Fintype Ω] in
lemma Matched.low (a : Matched B α β i p q) (le : i ≤ r) :
    p ∈ Endpoint.low B α r (i+1) ∧ q ∈ Endpoint.low B β r (i+1) := by
  obtain ⟨s,hs,eq,eq'⟩ := a
  exact ⟨(mem_low le).mpr ⟨s,hs,eq⟩,(mem_low le).mpr ⟨s,hs,eq'⟩⟩

/-- Project first and transport only the matched component. This does
not choose inverses of singular Gram matrices. -/
structure Transport (B : Bits I Ω) (α β : V Ω) (r : ℕ) where
  forward : Op Ω
  backward : Op Ω
  left : ∀ p, Matched B α β r ((cut B α r (r+1)).op p) (forward p)
  right : ∀ q, Matched B α β r (backward q) ((cut B β r (r+1)).op q)

theorem transport (law : Oriented B g r α β) : Nonempty (Transport B α β r) := by
  have l (p : V Ω) : ∃ q, Matched B α β r ((cut B α r (r+1)).op p) q := by
    obtain ⟨a,ha,e⟩ := (mem_low le_rfl).mp ((cut B α r (r+1)).mem p)
    exact ⟨_,a,ha,e,rfl⟩
  have t (q : V Ω) : ∃ p, Matched B α β r p ((cut B β r (r+1)).op q) := by
    obtain ⟨a,ha,e⟩ := (mem_low le_rfl).mp ((cut B β r (r+1)).mem q)
    exact ⟨_,a,ha,rfl,e⟩
  choose F hf using l
  choose G hg using t
  let A : Op Ω := {
    toFun := F
    map_add' := fun x y => (match_unique law le_rfl (hf _) ((hf x).add (hf y))).mp (map_add _ x y)
    map_smul' := fun c x => (match_unique law le_rfl (hf _) ((hf x).smul c)).mp (map_smul _ c x) }
  let C : Op Ω := {
    toFun := G
    map_add' := fun x y => (match_unique law le_rfl (hg _) ((hg x).add (hg y))).mpr (map_add _ x y)
    map_smul' := fun c x => (match_unique law le_rfl (hg _) ((hg x).smul c)).mpr (map_smul _ c x) }
  exact ⟨⟨A,C,hf,hg⟩⟩

variable (T : Transport B α β r) (law : Oriented B g r α β)
include law

lemma on_match (T : Transport B α β r) (a : Matched B α β r p q) :
    T.forward p = q ∧ T.backward q = p := by
  obtain ⟨hp,hq⟩ := a.low le_rfl
  exact ⟨(match_unique law le_rfl (T.left p) a).mp ((cut ..).fix _ hp),
    (match_unique law le_rfl (T.right q) a).mpr ((cut ..).fix _ hq)⟩

lemma transport_adjoint (T : Transport B α β r) (x y : V Ω) :
    dot (T.forward x) y = dot x (T.backward y) := by
  have a := matched_dot law (T.left x) (T.right y) (by omega)
  have p := ((T.left x).low le_rfl).2
  have q := ((T.right y).low le_rfl).1
  rw [(cut B α r (r+1)).adj,(cut B α r (r+1)).fix _ q,← (cut B β r (r+1)).adj,
    (cut B β r (r+1)).fix _ p] at a
  exact a.symm

end PartialComposition.Endpoint
