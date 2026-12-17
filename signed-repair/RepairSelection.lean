module
public import RepairBox
@[expose] public section
noncomputable section
namespace SignedRepair.Box
open Finset Filter Topology SignedRepair.Finite

/-- Agreement on a finite closed cover suffices; no disjointness required. -/
theorem glue {X Y K : Type} [TopologicalSpace X] [TopologicalSpace Y] [Fintype K]
    (S : Set X) (C : K → Set X) (hC : ∀ i, IsClosed (C i))
    (f : K → X → Y) (hf : ∀ i, Continuous (f i))
    (R : X → Y) (hR : ∀ p ∈ S, ∃ i, p ∈ C i) (he : ∀ p ∈ S, ∀ i, p ∈ C i → R p = f i p) :
    ContinuousOn R S := by
  intro p hp
  apply tendsto_iff_forall_eventually_mem.mpr; intro U hU
  have hall : ∀ᶠ x in 𝓝 p, ∀ i, x ∈ C i → f i x ∈ U := by
    apply eventually_all.mpr; intro i
    by_cases hi : p ∈ C i
    · rw [he p hp i hi] at hU
      exact ((hf i).continuousAt.tendsto.eventually (show ∀ᶠ y in 𝓝 (f i p), y ∈ U from hU)).mono
        fun _ h _ => h
    · exact (show ∀ᶠ x in 𝓝 p, x ∈ (C i)ᶜ from (hC i).isOpen_compl.mem_nhds hi).mono
        fun _ h h' => (h h').elim
  filter_upwards [self_mem_nhdsWithin,hall.filter_mono nhdsWithin_le_nhds] with x hx hg
  obtain ⟨i,hi⟩ := hR _ hx
  rw [he _ hx _ hi]; exact hg i hi

variable {X J : Type} [Fintype X] [Fintype J] {A : X → V J} {c : X → ℝ}
abbrev Params (X J : Type) := (X → ℝ) × V J

def allowed (A : X → V J) : Set (Params X J) := {p | ∃ x, Feasible A p.1 p.2 x}

theorem selection (g : Generic A c) (ha : Full A) [Fintype (Vertex A c)] :
    ∃ R : Params X J → (X → ℝ), ContinuousOn R (allowed A) ∧
      (∀ p ∈ allowed A, Feasible A p.1 p.2 (R p) ∧
        ∀ y, Feasible A p.1 p.2 y → dot y c ≤ dot (R p) c → y = R p) ∧
      ∃ F : Vertex A c → Params X J →ₗ[ℝ] (X → ℝ), ∀ p ∈ allowed A, ∃ l, R p = F l p := by
  classical
  choose F hF using solve_linear g
  let C (l : Vertex A c) := {p : Params X J | 0 ≤ F l p ∧ F l p ≤ p.1}
  have hclosed (l) : IsClosed (C l) := by
    have h := (F l).continuous_of_finiteDimensional
    exact (isClosed_le continuous_const h).inter (isClosed_le h continuous_fst)
  have hcov (p) (hp : p ∈ allowed A) : ∃ l, p ∈ C l := by
    obtain ⟨x,hx⟩ := hp
    obtain ⟨l,hl⟩ := maximizer (c := c) ha hx
    have hs := solve_feasible g l (fun i => (hx.2 i).1.trans (hx.2 i).2) hl
    refine ⟨l,?_⟩
    change 0 ≤ F l (p.1,p.2) ∧ F l (p.1,p.2) ≤ p.1
    rw [hF]; exact ⟨fun i => (hs.2 i).1, fun i => (hs.2 i).2⟩
  have hopt (p : Params X J) (l) (hp : p ∈ C l) :
      Feasible A p.1 p.2 (F l p) ∧ (∀ y, Feasible A p.1 p.2 y → dot y c ≤ dot (F l p) c → y = F l p) ∧
      ∀ y, Feasible A p.1 p.2 y → dot (F l p) c ≤ dot y c := by
    have h := hF l p.1 p.2
    have hs : Settled A c p.1 l.val (F l p) := h.symm ▸ solve_settled g l
    have hf : Feasible A p.1 p.2 (F l p) := ⟨by rw [h,solve_push],fun i => ⟨hp.1 i,hp.2 i⟩⟩
    exact ⟨hf,fun _ => unique g l hf hs,fun _ hy => (exact_price l hf hs).symm.le.trans (weak l.val hy)⟩
  let R (p) := if hp : p ∈ allowed A then F (hcov p hp).choose p else 0
  have he (p) (hp : p ∈ allowed A) (l) (hl : p ∈ C l) : R p = F l p := by
    simp only [R,dite_eq_left hp]
    have hj := hopt p _ (hcov p hp).choose_spec
    exact (hopt _ _ hl).2.1 _ hj.1 (hj.2.2 _ (hopt _ _ hl).1)
  refine ⟨R,glue _ C hclosed (fun l => F l) (fun l => (F l).continuous_of_finiteDimensional) R hcov he,
    ?_,F,?_⟩
  · intro p hp; obtain ⟨l,hl⟩ := hcov p hp; rw [he _ hp _ hl]; exact ⟨(hopt _ _ hl).1,(hopt _ _ hl).2.1⟩
  · intro p hp; obtain ⟨l,hl⟩ := hcov p hp; exact ⟨l,he _ hp _ hl⟩
end SignedRepair.Box
