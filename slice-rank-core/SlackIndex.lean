module

public import SlackIndexGrid
public import SlackFinite
public import SlackPrices
public import SlackLift

noncomputable section
namespace SliceCore.Block.Rectangular.Slack
open Classical Module Submodule Joint JointKernel Finset

variable {I E K : Type} [Field E] [Field K] {X : I → Type} {s : I} {n N l q e b : ℕ}

private structure Padding (X : I → Type) (s : I) (n N : ℕ) where
  axes : Fin n ≃ {i : I // i ≠ s}
  base : ∀ i, X i
  letter : ∀ i, Fin N → X i
  onto : ∀ i, Function.Surjective (letter i)

namespace Padding
variable (P : Padding X s n N)

private def axis (a : Fin n) : I := (P.axes a).val

private theorem ne (a : Fin n) : P.axis a ≠ s := (P.axes a).property

private theorem inj : Function.Injective P.axis :=
  fun _ _ h => P.axes.injective (Subtype.ext h)

private theorem cover (i : I) (hi : i ≠ s) : ∃ a, P.axis a = i :=
  ⟨P.axes.symm ⟨i,hi⟩,congrArg Subtype.val (P.axes.apply_symm_apply _)⟩

private def decode (y : Fin n → Fin N) (i : I) : X i :=
  if h : i ≠ s then P.letter i (y (P.axes.symm ⟨i,h⟩)) else P.base i

private theorem at_axis (y : Fin n → Fin N) (a : Fin n) :
    P.decode y (P.axis a) = P.letter (P.axis a) (y a) := by
  rw [decode,dite_eq_left (P.ne a)]
  simp only [axis,Subtype.coe_eta,Equiv.symm_apply_apply]

-- Match the classical difference in `System.depends` and `pairVector`.
local instance : DecidableEq (Fin n) := fun _ _ => Classical.propDecidable _

private def grid (G : RowSystem X K s l) : System (univ : Finset (Fin n)) (Fin N) K l where
  D j := univ.filter (fun a => P.axis a ∈ G.block j)
  sub _ := subset_univ _
  g j y := G.gen j (P.decode y)
  depends := by
    intro j x y h
    apply G.dep j
    intro i hi
    obtain ⟨a,rfl⟩ := P.cover i (fun eq => hi (eq.symm ▸ G.contains j))
    rw [P.at_axis,P.at_axis,h a (by simp [hi])]

private theorem pull_mem (G : RowSystem X K s l) {T : (∀ i, X i) → K} (h : T ∈ G.space) :
    LinearMap.funLeft K K P.decode T ∈ (P.grid G).space := by
  obtain ⟨u,dep,rfl⟩ := h
  refine ⟨fun j y => u j (P.decode y),fun j x y h => ?_,?_⟩
  · apply dep j
    intro i hi
    obtain ⟨ne,mem⟩ := mem_erase.mp hi
    obtain ⟨a,rfl⟩ := P.cover i ne
    rw [P.at_axis,P.at_axis,h a (mem_filter.mpr ⟨mem_univ _,mem⟩)]
  · rw [map_sum]
    exact sum_congr rfl fun _ _ => rfl

/-- Restrict a hypothetical representation to sections of the alphabet maps,
then retract its coefficients. The output coordinate was fixed by decoding. -/
private theorem reflect_mem (G : RowSystem X E s l) (f : E →+* K) (H : (∀ i, X i) → E)
    (dep : ∀ x v, H (Function.update x s v) = H x)
    (mem : (fun y => f (H (P.decode y))) ∈ (P.grid (G.toField f)).space) : H ∈ G.space := by
  choose d hd using P.onto
  let encode (x : ∀ i, X i) (a : Fin n) := d (P.axis a) (x (P.axis a))
  have back (x : ∀ i, X i) : P.decode (encode x) = Function.update x s (P.base s) := by
    funext i
    by_cases hi : i = s
    · subst i; simp [decode]
    obtain ⟨a,rfl⟩ := P.cover i hi
    rw [P.at_axis,Function.update_of_ne hi]
    exact hd _ _
  obtain ⟨u,hu,eq⟩ := mem
  obtain ⟨r,ret,mul⟩ := retract_field f
  refine ⟨fun j x => r (u j (encode x)),fun j x y h => congrArg r (hu j _ _ ?_),?_⟩
  · intro a ha
    exact congrArg (d _) (h _ (mem_erase.mpr ⟨P.ne a,(mem_filter.mp ha).2⟩))
  · funext x
    have gen (j : Fin l) : G.gen j (Function.update x s (P.base s)) = G.gen j x := by
      apply G.dep j
      intro i hi
      exact Function.update_of_ne (show i ≠ s from fun eq => hi (eq.symm ▸ G.contains j)) _ _
    simpa only [grid,RowSystem.toField,Finset.sum_apply,Pi.mul_apply,back,dep,gen,map_sum,ret,mul]
      using congrArg r (congrFun eq (encode x))

variable [Fintype I]

private theorem single_iff (G : RowSystem X K s l) (j : Fin l) (a : Fin n) :
    univ \ (P.grid G).D j = {a} ↔ G.block j = univ.erase (P.axis a) := by
  constructor
  · intro h
    ext i
    by_cases hi : i = s
    · subst i; simp [G.contains j,(P.ne a).symm]
    obtain ⟨c,rfl⟩ := P.cover i hi
    have hc : c ∈ univ \ (P.grid G).D j ↔ c ∈ ({a} : Finset _) := by rw [h]
    simpa [grid,P.inj.eq_iff] using not_congr hc
  · intro h
    ext c
    simp [grid,h,P.inj.eq_iff]

private theorem pair_iff (G : RowSystem X K s l) (j : Fin l) (a b : Fin n) :
    univ \ (P.grid G).D j = {a,b} ↔ G.block j = (univ.erase (P.axis a)).erase (P.axis b) := by
  constructor
  · intro h
    ext i
    by_cases hi : i = s
    · subst i; simp [G.contains j,(P.ne a).symm,(P.ne b).symm]
    obtain ⟨c,rfl⟩ := P.cover i hi
    have hc : c ∈ univ \ (P.grid G).D j ↔ c ∈ ({a,b} : Finset _) := by rw [h]
    simpa [grid,P.inj.eq_iff,not_or,and_comm] using not_congr hc
  · intro h
    ext c
    simp [grid,h,P.inj.eq_iff]
    tauto

/-- A zero-padded list after a semilinear change spans the image of the
original span, allowing coefficients in the larger field. -/
private theorem image_span {V W : Type} [AddCommGroup V] [Module E V]
    [AddCommGroup W] [Module K W] {f : E →+* K} (L : V →ₛₗ[f] W)
    (g : Fin l → V) (ok : Fin l → Prop) (h : Fin l → W)
    (eq : ∀ j, ok j → h j = L (g j)) (zero : ∀ j, ¬ok j → h j = 0) :
    span K (Set.range h) = span K (Set.range fun v : span E {u | ∃ j, ok j ∧ u = g j} => L v.val) := by
  apply le_antisymm <;> apply span_le.mpr
  · rintro _ ⟨j,rfl⟩
    by_cases hj : ok j
    · rw [eq j hj]
      exact subset_span ⟨⟨g j,subset_span ⟨j,hj,rfl⟩⟩,rfl⟩
    · rw [zero j hj]; exact zero_mem _
  · rintro _ ⟨⟨v,hv⟩,rfl⟩
    change L v ∈ span K (Set.range h)
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨j,hj,rfl⟩ := hv
      exact subset_span ⟨j,eq j hj⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul c x _ hx => rw [map_smulₛₗ]; exact smul_mem _ _ hx

private theorem single_span (G : RowSystem X E s l) (f : E →+* K) (a : Fin n) :
    singleSpan (P.grid (G.toField f)) a = (extendSpace f (G.singles (P.axis a) P.base)).map
      (LinearMap.funLeft K K (P.letter (P.axis a))) := by
  let L : (X (P.axis a) → E) →ₛₗ[f] (Fin N → K) := {
    toFun v x := f (v (P.letter (P.axis a) x))
    map_add' := by intros; ext; simp
    map_smul' := by intros; ext; simp }
  rw [extendSpace,Submodule.map_span,← Set.range_comp]
  refine image_span L (fun j x => G.gen j (Function.update P.base (P.axis a) x))
    (fun j => G.block j = univ.erase (P.axis a)) _ ?_ ?_
  · intro j hj
    funext x
    rw [singletonVector,ite_eq_left ((P.single_iff (G.toField f) j a).mpr hj)]
    apply congrArg f
    apply G.dep j
    intro i hi
    simp [hj] at hi
    subst i
    rw [P.at_axis,Function.update_self]
  · intro j hj
    funext x
    rw [singletonVector,ite_eq_right (mt (P.single_iff (G.toField f) j a).mp hj)]
    rfl

private theorem pair_span (G : RowSystem X E s l) (f : E →+* K) (a b : Fin n) (ne : a ≠ b) :
    pairSpan (P.grid (G.toField f)) a b =
      (span K (Set.range fun M : G.pairs (P.axis a) (P.axis b) P.base => fun x y => f (M.val x y))).map
        (compressPair (LinearMap.funLeft K K (P.letter (P.axis a)))
          (LinearMap.funLeft K K (P.letter (P.axis b)))) := by
  let L : (X (P.axis a) → X (P.axis b) → E) →ₛₗ[f] (Fin N → Fin N → K) := {
    toFun M x y := f (M (P.letter (P.axis a) x) (P.letter (P.axis b) y))
    map_add' := by intros; ext; simp
    map_smul' := by intros; ext; simp }
  rw [Submodule.map_span,← Set.range_comp]
  refine image_span L (fun j x y => G.gen j
    (Function.update (Function.update P.base (P.axis a) x) (P.axis b) y))
    (fun j => G.block j = (univ.erase (P.axis a)).erase (P.axis b)) _ ?_ ?_
  · intro j hj
    funext x y
    rw [pairVector,ite_eq_left ((P.pair_iff (G.toField f) j a b).mpr hj)]
    apply congrArg f
    apply G.dep j
    intro i hi
    simp [hj] at hi
    by_cases hb : i = P.axis b
    · subst i
      rw [P.at_axis,Function.update_self,Function.update_self]
    · have ha := hi hb
      subst i
      rw [P.at_axis,Function.update_of_ne ne,Function.update_of_ne (P.inj.ne ne),Function.update_self]
  · intro j hj
    funext x y
    rw [pairVector,ite_eq_right (mt (P.pair_iff (G.toField f) j a b).mp hj)]
    rfl

variable [∀ i, Fintype (X i)]

private theorem priced {G : RowSystem X E s l} (he : e ≤ q) (hl : l < q)
    (hg : G.Qualifies e) (f : E →+* K) (hf : HasJointLifts f) :
    GridPriced q e (P.grid (G.toField f)) := by
  obtain ⟨R,single,pair⟩ := hg.prices he hl f hf
  refine ⟨P.axis ⁻¹' R,fun a ha => ?_,?_⟩
  · have bot : extendSpace f (⊥ : Submodule E (X (P.axis a) → E)) = ⊥ := by
      apply eq_bot_iff.mpr
      apply span_le.mpr
      rintro _ ⟨u,rfl⟩
      have hu : u.val = 0 := u.property
      change (fun x => f (u.val x)) = 0
      funext x
      simp [hu]
    rw [P.single_span,single _ ha,bot,Submodule.map_bot]
  · intro a b hab A D ha hd
    rw [P.single_span] at ha hd
    rw [P.pair_span G f a b hab]
    exact lift_prices _ _ _ (P.onto _) (P.onto _)
      (pair _ _ (P.inj.ne hab) (P.ne a).symm (P.ne b).symm P.base) A D ha hd

end Padding

/-- Number the axes other than `s` and give each a section into one alphabet
large enough for every low and high region. The same pullback works for all
the witnesses, before and after any changes of field. -/
public theorem finiteProbe_of_gridProbe [Fintype I] [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (hn : n = Fintype.card I - 1) (he : e ≤ q) (probe : GridProbe n q e b) :
    FiniteProbe X s q e b := by
  have card : Fintype.card {i : I // i ≠ s} = n := by
    rw [Fintype.card_subtype_compl (· = s),hn]
    simp
  let high (i : Fin n) := Joint.width q (n^n) i.val
  let size (i : I) := Fintype.card (X i)
  let N := max (Widths.low q n) (max (univ.sup high) (univ.sup size))
  have low : Widths.low q n ≤ N := le_max_left _ _
  have large (i : Fin n) : high i ≤ N :=
    (le_sup (f := high) (mem_univ i)).trans ((le_max_left _ _).trans (le_max_right _ _))
  have fit (i : I) : Fintype.card (X i) ≤ N :=
    (le_sup (f := size) (mem_univ i)).trans ((le_max_right _ _).trans (le_max_right _ _))
  let _ : Nonempty (Fin N) := ⟨⟨0,Fintype.card_pos.trans_le (fit s)⟩⟩
  have exists_letter (i : I) : ∃ p : Fin N → X i, Function.Surjective p := by
    obtain ⟨d⟩ := Function.Embedding.nonempty_of_card_le
      ((fit i).trans (Fintype.card_fin N).ge)
    exact ⟨Function.invFun d,(Function.leftInverse_invFun d.injective).surjective⟩
  choose p hp using exists_letter
  let P : Padding X s n N :=
    ⟨(Fintype.equivFinOfCardEq card).symm,fun _ => Classical.ofNonempty,p,hp⟩
  intro J _ E _ K _ _ f hf B _ l hl G hg H dep out
  let U (j : J) := P.grid ((G j).toField (f j))
  let T (j : J) := fun y => f j (H j (P.decode y))
  obtain ⟨D,inst,L,bound,keep,inside⟩ := probe N low large K B J l hl U
    (fun j => P.priced he (hl j) (hg j) (f j) (hf j)) T
    (fun j h => out j (P.reflect_mem (G j) (f j) (H j) (dep j) h))
  let A := LinearMap.funLeft K K P.decode
  refine ⟨D,inst,L.comp A,bound,?_,fun v hv => inside (A v) (fun _ => hv _)⟩
  rintro j ⟨v,hv,eq⟩
  exact keep j ⟨A v,P.pull_mem _ hv,eq⟩

#check finiteProbe_of_gridProbe
#print axioms finiteProbe_of_gridProbe
end SliceCore.Block.Rectangular.Slack
