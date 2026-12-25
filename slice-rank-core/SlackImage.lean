module

public import SlackRead
public import SlackQuot
import all SlackRead
import all SlackQuot
import all JointRestoreAxis

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular.Slack
open Classical Finset Joint JointKernel SlackInterior

variable {m n N t : ℕ} {K X Y : Type} [Field K]

def scanLetters [Fintype X] (h : Fintype.card X ≤ N) : X ↪ Fin N :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_fin]))

/-- Only the orientation and alphabet sizes determine the common output layout. -/
def scanLayout [Fintype X] [Fintype Y] (a : (Bool ⊕ Fin m) ≃ Fin n)
    (hx : Fintype.card X ≤ N) (hy : Fintype.card Y ≤ N) :
    Layout (Fin n) (Fin N) X Y (Fin N) m :=
  ⟨a, scanLetters hx, scanLetters hy, fun _ => id⟩

private theorem pad_scan (e : X ↪ Fin N) (P : Scan N K X) :
    ∃ L : Module.End K (Fin N → K), ∀ v x, L v (e x) = P v x := by
  let rows (x : X) := (LinearMap.proj x).comp P
  refine ⟨LinearMap.pi (Function.extend e rows 0),fun v x => ?_⟩
  change Function.extend e rows 0 (e x) v = _
  rw [e.injective.extend_apply]
  rfl

-- Match the difference and axis updates in System.depends and Joint.oneAxis.
local instance : DecidableEq (Fin n) := fun _ _ => Classical.propDecidable _

private theorem product_sketch (L : Fin n → Module.End K (Fin N → K))
    (a b : Fin n) (hab : a ≠ b) (D : Finset (Fin n)) :
    ∃ R : Sketch (univ : Finset (Fin n)) (Fin N) K,
      (∀ u, R.act univ (pureTable u) = pureTable (fun i => if i ∈ D then L i (u i) else u i)) ∧
      ∀ M : Fin N → Fin N → K, R.act {a,b} (fun x => M (x a) (x b)) =
        fun x => compressPair (if a ∈ D then L a else LinearMap.id)
          (if b ∈ D then L b else LinearMap.id) M (x a) (x b) := by
  induction D using Finset.induction_on with
  | empty =>
    refine ⟨Sketch.ident,fun u => ?_,fun M => ?_⟩
    · simp [Sketch.ident]
    · simp only [notMem_empty,ite_false]; rfl
  | @insert i D hi ih =>
    obtain ⟨R,pure,pair⟩ := ih
    refine ⟨R.chain (oneAxis i (L i)),fun u => ?_,fun M => ?_⟩
    · change (oneAxis i (L i)).act univ (R.act univ (pureTable u)) = _
      rw [pure,along_pure]
      apply congrArg pureTable
      funext j
      by_cases h : j = i
      · subst j; simp [hi]
      · simp [h]
    · change along i (L i) {a,b} (R.act {a,b} _) = _
      rw [pair]
      exact step_pair L D i hi a b hab M

/-- When no generator fixes fewer than two axes, locality is exactly the
condition of fixing the two low axes. Restrict those axes to the layout. -/
private theorem local_pair_span [Nonempty (Fin N)] (B : Layout (Fin n) (Fin N) X Y (Fin N) m)
    (G : System (univ : Finset (Fin n)) (Fin N) K t) (two : ∀ j, (G.D j).card + 2 ≤ n) :
    B.localPair G = (pairSpan G (B.axis (.inl false)) (B.axis (.inl true))).map
      (compressPair (LinearMap.funLeft K K B.row) (LinearMap.funLeft K K B.col)) := by
  let a := B.axis (.inl false)
  let b := B.axis (.inl true)
  have ne : a ≠ b := B.axis.injective.ne (by simp)
  have loc (j) : (∀ i, i ∈ B.free (G.D j)) ↔ univ \ G.D j = {a,b} := by
    constructor
    · intro hj
      apply eq_of_subset_of_card_le
      · intro c hc
        obtain ⟨(u|i),rfl⟩ := B.axis.surjective c
        · cases u <;> simp [a,b]
        · exact ((mem_sdiff.mp hc).2 (mem_filter.mp (hj i)).2).elim
      · rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
          card_insert_of_notMem (by simpa using ne),card_singleton]
        have := two j
        omega
    · intro hj i
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      by_contra h
      have hi : B.axis (.inr i) ∈ univ \ G.D j := mem_sdiff.mpr ⟨mem_univ _,h⟩
      simp [hj,a,b] at hi
  let z : Fin m → Fin N := fun _ => Classical.choice inferInstance
  have fixed (j) (hj : ∀ i, i ∈ B.free (G.D j)) : a ∉ G.D j ∧ b ∉ G.D j := by
    have h := (loc j).mp hj
    exact ⟨(mem_sdiff.mp (show a ∈ univ \ G.D j by rw [h]; simp)).2,
      (mem_sdiff.mp (show b ∈ univ \ G.D j by rw [h]; simp)).2⟩
  let C := compressPair (LinearMap.funLeft K K B.row) (LinearMap.funLeft K K B.col)
  have eq (j) (hj : ∀ i, i ∈ B.free (G.D j)) :
      B.fibre (G.g j) z = C (pairVector G a b j) := by
    funext x y
    change G.g j (B.point x y z) = pairVector G a b j (B.row x) (B.col y)
    rw [← pairVector_at G a b ne j ((loc j).mp hj) (B.point x y z)]
    simp [Layout.point,a,b]
  rw [B.localPair_eq G z fixed,pairSpan,Submodule.map_span,← Set.range_comp]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact Submodule.subset_span ⟨j.val,(eq j.val j.property).symm⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change C (pairVector G a b j) ∈ _
    by_cases h : univ \ G.D j = {a,b}
    · exact Submodule.subset_span ⟨⟨j,(loc j).mpr h⟩,eq j ((loc j).mpr h)⟩
    · have zero : pairVector G a b j = 0 := by funext x y; simp [pairVector,h]
      rw [zero,map_zero]
      exact Submodule.zero_mem _

/-- Realize arbitrary product readings by a system on the original ambient
alphabet. All systems and readings with the same output types use one layout. -/
theorem scan_image [Fintype X] [Fintype Y] [Nonempty (Fin N)] (a : (Bool ⊕ Fin m) ≃ Fin n)
    (hx : Fintype.card X ≤ N) (hy : Fintype.card Y ≤ N)
    (G : System (univ : Finset (Fin n)) (Fin N) K t) (two : ∀ j, (G.D j).card + 2 ≤ n)
    (P : Scan N K X) (Q : Scan N K Y) (S : Fin m → Module.End K (Fin N → K)) :
    ∃ H : System (univ : Finset (Fin n)) (Fin N) K t,
      (∀ j, (H.D j).card + 2 ≤ n) ∧
      (scanLayout a hx hy).localPair H =
        (pairSpan G (a (.inl false)) (a (.inl true))).map (compressPair P Q) ∧
      ∀ T ∈ G.space, ∃ U ∈ H.space, ∀ x y z, (scanLayout a hx hy).fibre U z x y =
        readout a P Q (Z := fun _ => Fin N) S T x y z := by
  let B := scanLayout a hx hy
  obtain ⟨L,hL⟩ := pad_scan (scanLetters hx) P
  obtain ⟨R,hR⟩ := pad_scan (scanLetters hy) Q
  let A (i : Fin n) := Sum.elim (fun b : Bool => if b then R else L) S (a.symm i)
  have ne : a (.inl false) ≠ a (.inl true) := a.injective.ne (by simp)
  obtain ⟨F,pure,pair⟩ := product_sketch A _ _ ne univ
  refine ⟨F.image G,two,?_,fun T hT => ⟨F.act univ T,F.map_mem G hT,?_⟩⟩
  · have eq := image_pairSpan G F _ _ ne L R (by simpa [A] using pair)
    rw [local_pair_span B (F.image G) two]
    change (pairSpan (F.image G) (a (.inl false)) (a (.inl true))).map _ = _
    rw [eq,← Submodule.map_comp]
    congr 1
    apply LinearMap.ext
    intro M
    funext x y
    change R (fun j => L (fun i => M i j) (scanLetters hx x)) (scanLetters hy y) =
      Q (fun j => P (fun i => M i j) x) y
    simp only [hR,hL]
  · let E : Table (Fin n) (Fin N) K →ₗ[K] (X → Y → (Fin m → Fin N) → K) :=
      LinearMap.pi fun x => LinearMap.pi fun y => LinearMap.funLeft K K (B.point x y)
    have eq : E.comp (F.act univ) = readout a P Q (Z := fun _ => Fin N) S := by
      apply pure_ext
      intro u
      funext x y z
      change F.act univ (pureTable u) (B.point x y z) = _
      rw [pure,readout_pure,pureTable,prod_axes a]
      simp [A,B,Layout.point,scanLayout,hL,hR]
    intro x y z
    exact congrFun (congrFun (congrFun (DFunLike.congr_fun eq T) x) y) z

#check scanLetters
#print axioms scanLetters
#check scanLayout
#print axioms scanLayout
#check scan_image
#print axioms scan_image
end SliceCore.Block.Rectangular.Slack
