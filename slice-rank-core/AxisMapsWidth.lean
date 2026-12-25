module

public import AxisMaps

@[expose] public section
noncomputable section
namespace SliceCore.Block.AxisMaps
open Classical Finset

variable {I V F J : Type} [Field F] [Fintype I] {X : I → Type} {l t w : ℕ}

/-- Membership in the sum of the generated spaces, with unrestricted
multipliers on their actual blocks (not on any padded ambient alphabet). -/
def Generated (D : Fin l → Finset I) (g : ∀ k, Grid X (univ \ D k) → F)
    (T : Grid X univ → F) : Prop :=
  ∃ u : ∀ k, Grid X (D k) → F, ∀ x : ∀ i, X i,
    T (part univ x) = ∑ k, g k (part (univ \ D k) x) * u k (part (D k) x)

variable (π : ∀ i, V → X i) (bound : l ≤ t)
  (D : Fin l → Finset I) (g : ∀ k, Grid X (univ \ D k) → F)

private def pad (t : ℕ) : System (univ : Finset I) V F t where
  D k := if hk : k.val < l then D ⟨k,hk⟩ else ∅
  sub _ := subset_univ _
  g k := if hk : k.val < l then pull π _ (g ⟨k,hk⟩) else 0
  depends k := by
    by_cases hk : k.val < l
    · simp only [dite_eq_left hk]; exact pull_on π _ _
    · simp only [dite_eq_right hk]; exact fun _ _ _ => rfl

include bound in
/-- Padding with zero generators is harmless even after a sketch. -/
private theorem pad_mem (P : Sketch (univ : Finset I) V F) (T : Table I V F) :
    T ∈ (P.image (pad π D g t)).space ↔
      ∃ u : Fin l → Table I V F, (∀ k, On (D k) (u k)) ∧
        T = ∑ k, P.act (univ \ D k) (pull π _ (g k)) * u k := by
  let G := P.image (pad π D g t)
  have trim (v : Fin t → Table I V F) :
      ∑ k, P.act (univ \ D k) (pull π _ (g k)) * v (Fin.castLE bound k) =
        ∑ k, G.g k * v k := by
    apply Fintype.sum_of_injective (Fin.castLE bound)
    · exact fun _ _ e => Fin.ext (congrArg (fun k : Fin t => k.val) e)
    · intro k hk
      have miss : ¬k.val < l := fun h => hk ⟨⟨k,h⟩,rfl⟩
      simp [G, Sketch.image, pad, miss]
    · intro k
      simp [G, Sketch.image, pad]
  rw [System.mem]
  constructor
  · rintro ⟨v,hv,rfl⟩
    refine ⟨fun k => v (Fin.castLE bound k), fun k => ?_, (trim v).symm⟩
    simpa [Sketch.image, pad] using hv (Fin.castLE bound k)
  · rintro ⟨u,hu,rfl⟩
    let v (k : Fin t) := if hk : k.val < l then u ⟨k,hk⟩ else 0
    refine ⟨v, fun k => ?_, ?_⟩
    · by_cases hk : k.val < l
      · simpa only [v, Sketch.image, pad, dite_eq_left hk] using hu ⟨k,hk⟩
      · simp only [v, dite_eq_right hk]; exact fun _ _ _ => rfl
    · simpa [v] using trim v

include bound in
private theorem reflect (e : ∀ i, X i → V) (back : ∀ i x, π i (e i x) = x)
    (base : ∀ i, X i) (T : Grid X univ → F)
    (h : pull π univ T ∈ (pad π D g t).space) : Generated D g T := by
  obtain ⟨u,hu,eq⟩ := (pad_mem π bound D g Sketch.ident _).mp h
  let extend (k : Fin l) (x : Grid X (D k)) (i : I) :=
    e i (if h : i ∈ D k then x ⟨i,h⟩ else base i)
  refine ⟨fun k x => u k (extend k x), fun x => ?_⟩
  have ev (k : Fin l) : u k (fun i => e i (x i)) = u k (extend k (part (D k) x)) := by
    apply hu k
    intro i hi
    simp [extend, hi, part]
  simpa only [pull, Sketch.ident, LinearMap.id_apply, Finset.sum_apply,
    Pi.mul_apply, back, ev] using! congrFun eq (fun i => e i (x i))

variable [∀ i, Fintype (X i)] {B : Subfield F}

private def restrict (M : ∀ i, Matrix V (X i) B) (S : I → Finset V) :
    ∀ i, Matrix ↥(S i) (X i) B := fun i => Matrix.of fun y z => M i y z

private def extendZero (S : I → Finset V) (D : Finset I)
    (u : Grid (fun i => ↥(S i)) D → F) : Table I V F := fun y =>
  if h : ∀ i ∈ D, y i ∈ S i then u (fun i => ⟨y i, h i i.property⟩) else 0

omit [∀ i, Fintype (X i)] in
private theorem extend_on (S : I → Finset V) (D : Finset I)
    (u : Grid (fun i => ↥(S i)) D → F) : On D (extendZero S D u) := by
  intro y z h
  have ok : (∀ i ∈ D, y i ∈ S i) ↔ (∀ i ∈ D, z i ∈ S i) :=
    forall_congr' fun i => forall_congr' fun hi => by rw [h i hi]
  unfold extendZero
  by_cases hy : ∀ i ∈ D, y i ∈ S i
  · rw [dite_eq_left hy, dite_eq_left (ok.mp hy)]
    exact congrArg u (funext fun i => Subtype.ext (h i i.property))
  · rw [dite_eq_right hy, dite_eq_right (mt ok.mpr hy)]

include bound in
/-- Extend a hypothetical representation by zero. Outside the output box,
either the sketched generator or its complementary multiplier vanishes. -/
private theorem lift_solution (T : Grid X univ → F)
    (P : Sketch (univ : Finset I) V F) (S : I → Finset V) (small : P.Small S)
    (M : ∀ i, Matrix V (X i) B) (c : Finset I → F) (nz : ∀ D, c D ≠ 0)
    (formula : ∀ D (f : Grid X D → F) y,
      P.act D (pull π D f) y = c D * act (Y := fun _ => V) M D f (part D y))
    (h : Generated D (fun k => act (restrict M S) _ (g k)) (act (restrict M S) univ T)) :
    P.act univ (pull π univ T) ∈ (P.image (pad π D g t)).space := by
  obtain ⟨u,eq⟩ := h
  apply (pad_mem π bound D g P _).mpr
  refine ⟨fun k => extendZero S (D k) (fun x => c univ / c (univ \ D k) * u k x),
    fun k => extend_on _ _ _, ?_⟩
  funext y
  simp only [Finset.sum_apply, Pi.mul_apply]
  by_cases hy : ∀ i, y i ∈ S i
  · let z : ∀ i, ↥(S i) := fun i => ⟨y i, hy i⟩
    have at_z (E : Finset I) (f : Grid X E → F) :
        P.act E (pull π E f) y = c E * act (restrict M S) E f (part E z) := formula E f y
    rw [at_z, eq z, mul_sum]
    apply sum_congr rfl
    intro k _
    rw [at_z, extendZero, dite_eq_left (fun i _ => hy i)]
    change _ = c (univ \ D k) * _ * (c univ / c (univ \ D k) * u k (part (D k) z))
    field_simp [nz]
  · have zero : P.act univ (pull π univ T) y = 0 := by
      by_contra hn
      exact hy fun i => small (subset_univ _) (pull_on π _ _) y hn i (mem_univ _)
    rw [zero]
    symm
    apply sum_eq_zero
    intro k _
    by_cases hg : P.act (univ \ D k) (pull π _ (g k)) y = 0
    · rw [hg, zero_mul]
    have miss : ¬∀ i ∈ D k, y i ∈ S i := by
      intro ok
      apply hy
      intro i
      by_cases hi : i ∈ D k
      · exact ok i hi
      exact small (subset_univ _) (pull_on π _ _) y hg i (mem_sdiff.mpr ⟨mem_univ _,hi⟩)
    rw [extendZero, dite_eq_right miss, mul_zero]

variable {m : J → ℕ}

/-- Transfer any supported sketch separator to actual matrices with rows on
the small output alphabets. Take `π` and `e` to be identities for common
input alphabets, or projections and sections for unequal alphabets. -/
theorem of_sketch (B : Subfield F) (e : ∀ i, X i → V) (back : ∀ i x, π i (e i x) = x)
    (base : ∀ i, X i) (count : ∀ j, m j ≤ t)
    (D : ∀ j, Fin (m j) → Finset I) (g : ∀ j k, Grid X (univ \ D j k) → F)
    (T : J → Grid X univ → F) (bad : ∀ j, ¬Generated (D j) (g j) (T j))
    (sep : ∀ (G : J → System (univ : Finset I) V F t) (U : J → Table I V F),
      (∀ j, On univ (U j)) → (∀ j, U j ∉ (G j).space) →
      ∃ (P : Sketch (univ : Finset I) V F) (S : I → Finset V), (∀ i ∈ univ, (S i).card ≤ w) ∧
        P.Small S ∧ (∀ j, P.act univ (U j) ∉ (P.image (G j)).space) ∧
        ∀ f : Table I V F, (∀ x, f x ∈ B) → ∀ x, P.act univ f x ∈ B) :
    ∃ (S : I → Finset V) (M : ∀ i, Matrix ↥(S i) (X i) B), (∀ i, (S i).card ≤ w) ∧
      ∀ j, ¬Generated (D j) (fun k => act M _ (g j k)) (act M univ (T j)) := by
  by_cases hJ : Nonempty J
  · obtain ⟨j₀⟩ := hJ
    obtain ⟨P,S,size,small,keep,preserve⟩ := sep (fun j => pad π (D j) (g j) t)
      (fun j => pull π univ (T j)) (fun j => pull_on π _ _)
      (fun j h => bad j (reflect π (count j) (D j) (g j) e back base (T j) h))
    have ne : P.act univ (pull π univ (T j₀)) ≠ 0 := by
      intro zero
      apply keep j₀
      rw [zero]
      exact Submodule.zero_mem _
    obtain ⟨M,c,nz,formula⟩ := recover π P B preserve base _ ne
    exact ⟨S, restrict M S, fun i => size i (mem_univ _), fun j h => keep j
      (lift_solution π (count j) (D j) (g j) (T j) P S small M c nz formula h)⟩
  · exact ⟨fun _ => ∅, fun _ => 0, fun _ => by simp, fun j => (hJ ⟨j⟩).elim⟩

private theorem width (B : Subfield F) (count : ∀ j, m j ≤ t)
    (D : ∀ j, Fin (m j) → Finset I) (g : ∀ j k, Grid X (univ \ D j k) → F)
    (T : J → Grid X univ → F) (bad : ∀ j, ¬Generated (D j) (g j) (T j))
    (sep : ∀ {V : Type} [Fintype V] [Nonempty V]
      (G : J → System (univ : Finset I) V F t) (U : J → Table I V F),
      (∀ j, On univ (U j)) → (∀ j, U j ∉ (G j).space) →
      ∃ (P : Sketch (univ : Finset I) V F) (S : I → Finset V), (∀ i ∈ univ, (S i).card ≤ w) ∧
        P.Small S ∧ (∀ j, P.act univ (U j) ∉ (P.image (G j)).space) ∧
        ∀ f : Table I V F, (∀ x, f x ∈ B) → ∀ x, P.act univ f x ∈ B) :
    ∃ (S : I → Finset (∀ i, X i)) (M : ∀ i, Matrix ↥(S i) (X i) B), (∀ i, (S i).card ≤ w) ∧
      ∀ j, ¬Generated (D j) (fun k => act M _ (g j k)) (act M univ (T j)) := by
  by_cases h : Nonempty (∀ i, X i)
  · let a := Classical.choice h
    exact of_sketch (fun i z => z i) B (fun i v => Function.update a i v)
      (fun i v => Function.update_self i v a) a count D g T bad sep
  · refine ⟨fun _ => ∅, fun _ => 0, fun _ => by simp, fun j => ?_⟩
    exact (bad j ⟨fun _ => 0, fun x => (h ⟨x⟩).elim⟩).elim

variable [Fintype J]

/-- Lemma 8. The same matrices over the specified infinite subfield preserve
all failures, with unequal axis alphabets and individually varying lists. -/
theorem simultaneous_matrices (B : Subfield F) [Infinite B] (count : ∀ j, m j ≤ t)
    (D : ∀ j, Fin (m j) → Finset I) (g : ∀ j k, Grid X (univ \ D j k) → F)
    (T : J → Grid X univ → F) (bad : ∀ j, ¬Generated (D j) (g j) (T j)) :
    ∃ (S : I → Finset (∀ i, X i)) (M : ∀ i, Matrix ↥(S i) (X i) B),
      (∀ i, (S i).card ≤ (t+1) ^ degree (Fintype.card I)) ∧
      ∀ j, ¬Generated (D j) (fun k => act M _ (g j k)) (act M univ (T j)) := by
  apply width B count D g T bad
  intro V _ _ G U dep fail
  simpa only [card_univ] using simultaneous_over univ t B G U dep fail

/-- The three-axis improvement with actual matrices and arbitrary output
multipliers, including different systems in the same family. -/
theorem three_matrices (three : Fintype.card I = 3) (B : Subfield F) [Infinite B]
    (count : ∀ j, m j ≤ t) (D : ∀ j, Fin (m j) → Finset I)
    (g : ∀ j k, Grid X (univ \ D j k) → F)
    (T : J → Grid X univ → F) (bad : ∀ j, ¬Generated (D j) (g j) (T j)) :
    ∃ (S : I → Finset (∀ i, X i)) (M : ∀ i, Matrix ↥(S i) (X i) B),
      (∀ i, (S i).card ≤ (t+1) * Nat.sqrt (2*(t+1))) ∧
      ∀ j, ¬Generated (D j) (fun k => act M _ (g j k)) (act M univ (T j)) := by
  apply width B count D g T bad
  intro V _ _ G U dep fail
  exact three_width univ (card_univ.trans three) t B G U dep fail

#print Generated
#print act
#check of_sketch
#print axioms of_sketch
#check simultaneous_matrices
#print axioms simultaneous_matrices
#check three_matrices
#print axioms three_matrices
end SliceCore.Block.AxisMaps
