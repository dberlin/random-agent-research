module
public import AuxiliaryPencilPack
public import ExactCost
@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList.AuxPencil
open Classical Finset

variable {I K L R F : Type} [Fintype I] [Fintype K] [Field F]
    {X : I → Type} {A C J : Finset I} {c : K → Cut I}
local notation "Pt" => Tuple X

abbrev AxisCoords (X : I → Type) (J : Finset I) := ∀ i : J, X i.val

omit [Fintype I] in
theorem card_axisCoords [∀ i, Fintype (X i)] (J : Finset I) :
    Fintype.card (AxisCoords X J) = volume X J := by
  rw [Fintype.card_pi (α := fun i : J => X i.val),prod_coe_sort J (fun i => Fintype.card (X i))]
  rfl

def fillCoords (b : Pt) (t : AxisCoords X J) : Pt :=
  fun i => if hi : i ∈ J then t ⟨i,hi⟩ else b i

variable (P : Frame X A C c L R F)

/-- Contract the actual residual form by a coordinate vector on `J`. The
remaining argument is a tensor on precisely the other active axes. -/
def Frame.contraction (J : Finset I) (z : L × AxisCoords X J) :
    (AxisCoords X (A \ J) → F) →ₗ[F] F where
  toFun f := P.φ z.1 (fun x => f ((A \ J).restrict x) * (if J.restrict x = z.2 then 1 else 0))
  map_add' f g := by
    rw [← map_add]
    congr 1
    funext x
    simp only [Pi.add_apply,add_mul]
  map_smul' a f := by
    rw [RingHom.id_apply,← map_smul]
    congr 1
    funext x
    simp only [Pi.smul_apply,smul_mul_assoc]

variable [Fintype R] [∀ i, Fintype (X i)]
    (size : Fintype.card R = volume X (A \ C)) (b : Tuple X)

/-- The frame duality separates the samples on the free block. The volume
identity from `Tight` therefore makes their coordinate map exhaustive. -/
def Frame.sampleEquiv : R ≃ AxisCoords X (A \ C) :=
  Equiv.ofBijective (fun r => (A \ C).restrict (P.s r)) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_,size.trans (card_axisCoords _).symm⟩
    intro r t eq
    have h := P.dw r (P.s r) (P.s t) (fun i hi => congrFun eq ⟨i,hi⟩)
    by_contra ne
    simp [P.dual,ne] at h)

/-- Freeze omitted free coordinates at `b`, without changing any old form. -/
def Frame.subsetIndex (t : AxisCoords X J) : R :=
  (P.sampleEquiv size).symm ((A \ C).restrict (fillCoords b t))

variable (hJ : J ⊆ A \ C)

include hJ in
theorem Frame.subset_coordinates (t : AxisCoords X J) :
    J.restrict (P.s (P.subsetIndex size b t)) = t ∧
      ∀ i ∈ (A \ C) \ J, P.s (P.subsetIndex size b t) i = b i := by
  have eq : (A \ C).restrict (P.s (P.subsetIndex size b t)) =
      (A \ C).restrict (fillCoords b t) := (P.sampleEquiv size).apply_symm_apply _
  constructor
  · funext i
    exact (congrFun eq ⟨i.val,hJ i.property⟩).trans (dite_eq_left i.property)
  · intro i hi
    exact (congrFun eq ⟨i,(mem_sdiff.mp hi).1⟩).trans (dite_eq_right (mem_sdiff.mp hi).2)

omit [Fintype I] in
theorem fixed_subset (hJ : J ⊆ A \ C) : C ⊆ A → C ⊆ A \ J :=
  fun sub _ hi => mem_sdiff.mpr ⟨sub hi,fun hj => (mem_sdiff.mp (hJ hj)).2 hi⟩

/-- Keep exactly `J` free. In particular `J = ∅` leaves one slot and
`J = A \ C` keeps the full block. The old generators and residual maps are
unchanged, and even multipliers involving later axes are read at old samples. -/
def Frame.subsetFrame : Frame X A (A \ J) c L (AxisCoords X J) F where
  sub := sdiff_subset
  early := P.early
  g := P.g
  fixed := P.fixed
  φ := P.φ
  kill := P.kill
  cover := P.cover
  s := fun t => P.s (P.subsetIndex size b t)
  w := fun t x => if J.restrict x = t then 1 else 0
  v := fun l t => P.v l (P.subsetIndex size b t)
  dw := by
    intro t x y e
    have eq : J.restrict x = J.restrict y := funext fun i => e i.val (mem_sdiff.mpr
      ⟨(mem_sdiff.mp (hJ i.property)).1,fun m => (mem_sdiff.mp m).2 i.property⟩)
    simp only [eq]
  dv := fun l _ x y e => P.dv l _ x y (fun i hi => e i (fixed_subset hJ P.sub hi))
  dual := by
    intro t u
    rw [(P.subset_coordinates size b hJ u).1]
    by_cases h : t = u
    · simp [h]
    · simp [h,Ne.symm h]
  read := fun l m _ u du => P.read l m _ u (fun x y e => du x y fun i hi =>
    e i (mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_sdiff.mp hi).2 (fixed_subset hJ P.sub h)⟩))

include size b hJ in
theorem Frame.subset_independent [Fintype L] :
    LinearIndependent F (P.contraction J) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha z
  let r := P.subsetIndex size b z.2
  let v (y : AxisCoords X (A \ J)) := P.v z.1 r (fillCoords b y)
  have hv (x : Pt) : v ((A \ J).restrict x) = P.v z.1 r x := by
    apply P.dv
    intro i hi
    exact dite_eq_left (fixed_subset hJ P.sub hi)
  have test (w : L × AxisCoords X J) : P.contraction J w v = if w = z then 1 else 0 := by
    let u (x : Pt) : F := if J.restrict x = w.2 then 1 else 0
    have du : Dep (univ \ C) u := by
      intro x y e
      have eq : J.restrict x = J.restrict y := funext fun i => e i.val
        (mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp (hJ i.property)).2⟩)
      simp only [u,eq]
    change P.φ w.1 (fun x => v ((A \ J).restrict x) * u x) = _
    simp only [hv,P.read _ _ _ _ du]
    simp [u,r,(P.subset_coordinates size b hJ z.2).1,Prod.ext_iff,ite_and,eq_comm]
  have zero := DFunLike.congr_fun ha v
  simpa [LinearMap.sum_apply,LinearMap.smul_apply,test,mul_ite] using zero

variable {Z D B : Type} {T : Finset I} {G : Layer X A T Z} {i j : I}
    {p : Z → D} {q : Z → B} (S : Side G i j p q)

include hJ S in
/-- One generator realizes arbitrary equations indexed by the subset product.
The projection is the original frame's. The value formula holds for every
legal multiplier; the last equivalence says these are exactly the equations
imposed, separately at every coordinate of the other new axis. -/
theorem Frame.subset_pack [Fintype L] [Fintype B] (d : AxisCoords X J → L → D → F) :
    ∃ g : Pt → F, Dep (insert i (A \ J)) g ∧
      (∀ u : Pt → F, Dep (univ \ insert i (A \ J)) u → ∀ l z,
        project P G (fun x => g x * u x) l z =
          ∑ t, d t l (p z) * u (G.put z (P.s (P.subsetIndex size b t)))) ∧
      (∀ t y, ∃ u : Pt → F, Dep (univ \ insert i (A \ J)) u ∧
        Dep T (fun x => g x * u x) ∧ project P G (fun x => g x * u x) = spread p q (d t) y) ∧
      ∀ χ : (L → Z → F) →ₗ[F] F,
        (∀ u : Pt → F, Dep (univ \ insert i (A \ J)) u →
          χ (project P G (fun x => g x * u x)) = 0) ↔ ∀ t y, χ (spread p q (d t) y) = 0 := by
  let Q := P.subsetFrame size b hJ
  let e : AxisCoords X J ↪ Unit × AxisCoords X J := ⟨fun t => ((),t),fun _ _ h => congrArg Prod.snd h⟩
  refine ⟨pack (G := G) (p := p) Q e d (),pack_fixed Q S e d (),?_,pack_mem Q S e d,?_⟩
  · intro u du l z
    refine (pack_value Q S e d () u du l z).trans ?_
    exact sum_congr rfl fun t _ => ite_eq_left (show (e t).1 = () from rfl)
  · intro χ
    constructor
    · intro zero t y
      obtain ⟨u,du,_,eq⟩ := pack_mem Q S e d t y
      rw [← eq]
      exact zero u du
    · exact fun zero => pack_kill Q S e d χ zero ()

#print axioms AxisCoords
#print axioms card_axisCoords
#print axioms fillCoords
#print axioms fixed_subset
#print axioms Frame.contraction
#print axioms Frame.sampleEquiv
#print axioms Frame.subsetIndex
#print axioms Frame.subset_coordinates
#check Frame.subsetFrame
#print axioms Frame.subsetFrame
#check Frame.subset_independent
#print axioms Frame.subset_independent
#check Frame.subset_pack
#print axioms Frame.subset_pack
end SliceCore.Block.Joint.TwoList.AuxPencil
