module

public import Boxes

@[expose] public section

namespace GeodesicConsensus
open Finset
open scoped Classical
noncomputable section

variable {I J : Type} [DecidableEq I] [Fintype I] [Fintype J]

/-- Name a fiber by zeroing its chunk. No box choice can see its input signs there. -/
def exterior (R : Finset I) (x : Word I) : Word I := fun i => if i ∈ R then false else x i

variable {f : Word J → Bool} {d : Bool} {owner : J → Option I} {orig current : Word I → Word J}
  {U R : Finset I} {L : Finset (Word I)} {a x : Word I} {M : Moves I}

omit [Fintype I] in
lemma exterior_eq : exterior R x = exterior R a ↔ SameOff R x a := by
  constructor
  · intro e i hi; simpa [exterior,hi] using congrFun e i
  · intro h; funext i
    by_cases hi : i ∈ R
    · simp [exterior,hi]
    · simpa [exterior,hi] using h i hi

omit [Fintype I] in
lemma own_fiber (hx : x ∈ L) (R : Finset I) : x ∈ fiber L R (exterior R x) :=
  mem_filter.mpr ⟨hx,fun i hi => by simp [exterior,hi]⟩

lemma fiber_sums (L : Finset (Word I)) (R : Finset I) (g : Word I → Word I → ℝ) :
    ∑ x ∈ L, g (exterior R x) x =
      ∑ a ∈ L.image (exterior R), ∑ x ∈ fiber L R a, g a x := by
  have desc (a) (ha : a ∈ L.image (exterior R)) : fiber L R a = L.filter fun x => exterior R x = a := by
    obtain ⟨z,_,rfl⟩ := mem_image.mp ha
    ext x; simp only [fiber,mem_filter,exterior_eq]
    exact and_congr_right fun _ => ⟨fun h i hi => (h i hi).trans (by simp [exterior,hi]),
      fun h i hi => (h i hi).trans (by simp [exterior,hi])⟩
  symm
  calc
    _ = ∑ a ∈ L.image (exterior R), ∑ x ∈ L, if exterior R x = a then g a x else 0 := by
      apply sum_congr rfl
      intro a ha; rw [desc _ ha,sum_filter]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x hx; simp [mem_image_of_mem (exterior R) hx]

def Bad (f : Word J → Bool) (d : Bool) (owner : J → Option I) (current : Word I → Word J)
    (R : Finset I) (B : Finset (Word I)) (V : Finset I) (x : Word I) :=
  ¬ (x ∈ B ∧ V = R ∩ Free f d owner current x)

def misses (f : Word J → Bool) (d : Bool) (owner : J → Option I) (current : Word I → Word J)
    (R : Finset I) (L : Finset (Word I)) (B : Word I → Finset (Word I)) (V : Word I → Finset I) :=
  ∑ x ∈ L, bit (Bad f d owner current R (B (exterior R x)) (V (exterior R x)) x)

lemma bits_sum {α : Type} (s : Finset α) (P : α → Prop) :
    ∑ x ∈ s, bit (P x) = ((s.filter P).card:ℝ) := by
  calc
    _ = ∑ _x ∈ s.filter P, (1:ℝ) := by rw [sum_filter]; simp [bit]
    _ = _ := by simp

lemma Chart.chunk (h : Chart owner U current) (live : ∀ x, x ∈ L ↔ f (current x) = d)
    (mat : Matching (Cross f d current R) L (M R)) :
    ∃ (B : Word I → Finset (Word I)) (V : Word I → Finset I),
      (R ⊆ U → ∀ a, LiveBox f d owner current R (fiber L R a) (B a) (V a)) ∧
      (R ⊆ U → misses f d owner current R L B V ≤ 4 * moved M L R) := by
  by_cases hr : R ⊆ U
  · choose B V box cost using h.box live hr mat
    refine ⟨B,V,fun _ => box,fun _ => ?_⟩
    unfold misses moved
    rw [fiber_sums L R (fun a x => bit (Bad f d owner current R (B a) (V a) x)),
      fiber_sums L R (fun _ x => bit (M R x ≠ x)),mul_sum]
    apply sum_le_sum
    intro a _
    rw [bits_sum,bits_sum]
    norm_cast
    refine le_trans (card_le_card ?_) ((cost a).trans (Nat.mul_le_mul_left 4 (card_le_card ?_)))
    · intro x hx
      exact mem_filter.mpr (mem_filter.mp hx)
    · intro x hx
      exact mem_filter.mpr (mem_filter.mp hx)
  · exact ⟨fun _ => ∅,fun _ => ∅,fun g => (hr g).elim,fun g => (hr g).elim⟩

/-- All choices are simultaneous, depending only on the chunk and its exterior.
The count is unnormalised, so this also covers an empty live set. -/
theorem Chart.alignment [DecidableEq J] (h : Chart owner U current)
    (keep : ∀ a b i, i ∈ U → a i = b i → ∀ j, owner j = some i → orig a j = current b j)
    (live : ∀ x, x ∈ L ↔ f (current x) = d)
    {C : Set (Word I)} {K : ℕ} (low : ∀ z ∈ C, W f (orig z) ≤ K)
    {c : ℝ} (hc : c ∈ Set.Ioc (0:ℝ) 1) (hC : c ≤ density C) :
    ∃ (B : Finset I → Word I → Finset (Word I)) (V : Finset I → Word I → Finset I),
      (∀ R ⊆ U, ∀ a, LiveBox f d owner current R (fiber L R a) (B R a) (V R a)) ∧
      ∀ p ∈ Set.Ioc (0:ℝ) 1, toss U p (fun R => misses f d owner current R L (B R) (V R)) ≤
        256*((K/2:ℕ)+1:ℝ)*price c*p*L.card := by
  obtain ⟨M,mat⟩ := match_chunks f d current L
  choose B V boxes costs using fun R => h.chunk (M := M) live (mat R)
  refine ⟨B,V,boxes,?_⟩
  intro p hp
  have sw := h.swaps keep (fun x hx => (live x).mp hx) mat
  have bound := sw.movement_le low hc hC hp
  have avg := toss_mono (s := U) (p := p) (g := fun R => 4*moved M L R)
    ⟨hp.1.le,hp.2⟩ costs
  rw [toss_mul] at avg
  exact avg.trans ((mul_le_mul_of_nonneg_left bound (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring))

end
end GeodesicConsensus
