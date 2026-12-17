import ProjectedCounting.Decoder
import ProjectedCounting.Gauss
import ProjectedCounting.Strata

namespace ProjectedCounting
open scoped Classical
noncomputable section

variable {L X V : Type*} [AddCommGroup L] [Module Bit L]
  [AddCommGroup X] [Module Bit X] [AddCommGroup V] [Module Bit V]

namespace Quad
variable [Fintype (Dual₂ V)] [Fintype V]

/-- Solve one affine system on the radical, then enumerate only a translate
of the polar image, not the ambient dual. -/
def frequencies (q : Quad V) : Finset (Dual₂ V) :=
  let _ : Fintype q.polar.range := Fintype.ofFinite _
  if h : ∃ a, q.supported a then
    Finset.univ.image (fun w : q.polar.range => h.choose + w.val) else ∅

variable [FiniteDimensional Bit V]

theorem frequencies_eq (q : Quad V) :
    q.frequencies = Finset.univ.filter q.supported := by
  let _ : Fintype q.polar.range := Fintype.ofFinite _
  unfold frequencies
  dsimp only
  split
  next h =>
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨⟨w,hw⟩,_,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨v,rfl⟩ := hw
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro u hu
      have e : q.polar v u = q.polar u v := by
        have ht := q.add v u
        rw [add_comm v u, q.add u v, add_comm (q.val u)] at ht
        exact add_left_cancel ht
      change q.val u + (h.choose + q.polar v) u = 0
      rw [LinearMap.add_apply, e, LinearMap.mem_ker.mp hu, LinearMap.zero_apply, add_zero]
      exact h.choose_spec u hu
    · have hi : Function.Injective (fun w : q.polar.range => h.choose + w.val) :=
        fun _ _ he => Subtype.ext (add_left_cancel he)
      rw [Finset.card_image_iff.mpr hi.injOn, Finset.card_univ,
        Module.card_eq_pow_finrank (K := Bit), ZMod.card]
      exact q.support_bound
  next h =>
    push Not at h
    simp [h]

end Quad

namespace System
variable (s : System L X V)

variable [Fintype L] [Fintype (Dual₂ V)] [Fintype V]

/-- Rank test before generating each frequency row. -/
def build : Finset (L × Dual₂ V) :=
  (Finset.univ.filter fun l => (s.quad l).rank ≤ 4 * Module.finrank Bit L).biUnion
    fun l => (s.quad l).frequencies.image (Prod.mk l)

variable [FiniteDimensional Bit V]

theorem build_eq : s.build = s.dictionary := by
  ext ⟨l,a⟩
  simp [build, dictionary, Quad.frequencies_eq]

/-- Score computed by eliminating hidden quadratic characters. -/
def estimate (D : Finset (L × Dual₂ V)) (b : Dual₂ L) (S : Submodule Bit (L × Dual₂ V)) : ℚ :=
  (∑ p ∈ D, if p ∈ S then sign (b p.1) *
    (gauss (fun v => s.Q v p.1 + p.2 v) Finset.univ / Fintype.card V) else 0) / Fintype.card L

omit [FiniteDimensional Bit V] [Fintype (Dual₂ V)] [Fintype L] in
private theorem hidden_sum (l : L) (a : Dual₂ V) :
    gauss (fun v => s.Q v l + a v) Finset.univ / Fintype.card V = (s.quad l).walsh a := by
  have hd : DegreeLE 2 (fun v => s.Q v l + a v) := by
    simpa only [add_zero, quad] using (s.quad l).degree a 0
  rw [gauss_correct _ hd _ flat_univ]
  rfl

omit [FiniteDimensional Bit V] in
theorem estimate_eq (b : Dual₂ L) (S : Submodule Bit (L × Dual₂ V)) :
    s.estimate s.dictionary b S = s.score b S := by
  simp only [estimate, score, hidden_sum]

variable [Fintype X]

/-- Affine visible constraint, represented by its set of solutions. -/
def region (T : Submodule Bit (L × Dual₂ V)) :=
  Finset.univ.filter fun x => T ≤ (s.A x).graph

omit [Fintype L] [Fintype (Dual₂ V)] [Fintype V] [FiniteDimensional Bit V] in
theorem region_flat (T : Submodule Bit (L × Dual₂ V)) : Flat (s.region T) := by
  intro x hx y hy z hz
  have h (u : X) (hu : u ∈ s.region T) (p : L × Dual₂ V) (hp : p ∈ T) :
      s.cross u p.1 + s.linear p.1 = p.2 :=
    ((s.A u).mem_graph_iff p |>.mp ((Finset.mem_filter.mp hu).2 hp)).symm
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  intro p hp
  rw [LinearMap.mem_graph_iff]
  have e : s.cross y p.1 = s.cross z p.1 := add_right_cancel ((h y hy p hp).trans (h z hz p hp).symm)
  simp only [A, map_add, LinearMap.add_apply, e, twice, add_zero, h x hx p hp]

/-- The visible Fourier transform gives the containment histogram at b. -/
def query (b : Dual₂ L) (T : Submodule Bit (L × Dual₂ V)) : ℕ :=
  ⌊(∑ l : L, gauss (fun x => (s.c x - b) l) (s.region T)) / Fintype.card L⌋₊

omit [Fintype (Dual₂ V)] [Fintype V] [FiniteDimensional Bit V] in
theorem query_eq (b : Dual₂ L) (T : Submodule Bit (L × Dual₂ V)) :
    s.query b T = ((Finset.univ.filter fun x => s.c x = b).filter fun x => T ≤ (s.A x).graph).card := by
  have hd (l : L) : DegreeLE 2 (fun x => (s.c x - b) l) := by
    let q : Quad X := ⟨fun x => s.C x l, s.R l, s.polarC l⟩
    simpa only [c, LinearMap.neg_apply, LinearMap.add_apply, q, LinearMap.zero_apply,
      add_zero, sub_eq_add_neg, add_assoc] using q.degree 0 (s.offset l - b l)
  have eq (x : X) : (∑ l, sign ((s.c x - b) l)) / (Fintype.card L : ℚ) =
      if s.c x = b then 1 else 0 := by
    change mean (fun l => sign ((s.c x - b) l)) = _
    simp only [mean_character, sub_eq_zero]
  have e : ((Finset.univ.filter fun x => s.c x = b).filter fun x => T ≤ (s.A x).graph) =
      (s.region T).filter fun x => s.c x = b := by
    ext; simp [region, and_comm]
  unfold query
  simp only [fun l => gauss_correct _ (hd l) _ (s.region_flat T)]
  rw [Finset.sum_comm, Finset.sum_div, e]
  simp only [eq, Finset.sum_boole, Nat.floor_natCast]

variable [Fintype (Dual₂ L)]

/-- No iteration over visible assignments in the outer sum. Each (b,T)
query is the transform of a quadratic on an affine solution space. -/
def count : ℕ :=
  let D := s.build
  let k := Module.finrank Bit L
  let C := candidates D k
  ∑ b : Dual₂ L, ∑ S ∈ C with threshold k < s.estimate D b S, invert C (s.query b) S

variable [FiniteDimensional Bit L]

/-- Exact projected model count: witnesses are existential, not counted with multiplicity. -/
theorem count_correct : s.count = (Finset.univ.filter fun x => ∃ v, s.eval x v = 0).card := by
  let k := Module.finrank Bit L
  let xs := fun b => Finset.univ.filter fun x => s.c x = b
  let ok := fun x => ∃ v, s.eval x v = 0
  have row (b : Dual₂ L) :
      (∑ S ∈ candidates s.dictionary k with threshold k < s.score b S,
         invert (candidates s.dictionary k) (s.query b) S) =
          ((Finset.univ.filter ok).filter fun x => s.c x = b).card := by
    have eq : s.query b = fun T => ((xs b).filter fun x => T ≤ (s.A x).graph).card :=
      funext (s.query_eq b)
    rw [eq, invert_graphCounts_filter s.dictionary k le_rfl (xs b) s.A
      (fun S => threshold k < s.score b S)]
    congr 1
    ext x
    simp only [xs, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : s.c x = b
    · subst b
      simp only [and_true, true_and]
      exact s.decode x
    · simp [h]
  unfold count
  dsimp only
  rw [s.build_eq]
  simp only [estimate_eq]
  refine (Finset.sum_congr rfl (fun b _ => row b)).trans ?_
  simpa using (Finset.sum_fiberwise (Finset.univ.filter ok) s.c (fun _ => (1:ℕ)))

omit [Fintype X] in
/-- Size of the table indexed by constant vectors and candidate spans. -/
theorem table_bound : Fintype.card (Dual₂ L) * (candidates s.build (Module.finrank Bit L)).card ≤
    2^(5 * Module.finrank Bit L ^ 2 + 2 * Module.finrank Bit L) := by
  rw [s.build_eq, Module.card_eq_pow_finrank (K := Bit), ZMod.card,
    Module.finrank_linearMap, Module.finrank_self, mul_one]
  refine (Nat.mul_le_mul_left _ (card_candidates_le_exp s.dictionary _ s.dictionary_bound)).trans ?_
  rw [← pow_add]
  apply le_of_eq
  congr 1
  ring

end System
end
end ProjectedCounting
