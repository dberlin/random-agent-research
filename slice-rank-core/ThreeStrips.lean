module

public import ThreeStripsSlices
public import ThreeWidth

@[expose] public section
noncomputable section
namespace SliceCore.Block
open Classical
variable {I V F J : Type} [Field F] {A : Finset I} {t q m : ℕ}

namespace TensorBasis
variable {n p : ℕ}

/-- Independent generic bases over the specified infinite subfield, shared
by every failure. Only the union of the three low-low strips is read. -/
theorem common_strips [Finite J] (B : Subfield F) [Infinite B]
    (s : J → Fin t → Slot m n p F) (T : J → Grid m n p → F)
    (bad : ∀ j, T j ∉ generated (s j)) :
    ∃ x : Params m n p → F, (∀ a, x a ∈ B) ∧ Function.Injective (change x) ∧
      ∀ j, ∀ V ∈ generated (s j), ∃ i, TwoLow (t+1) i ∧ change x (T j) i ≠ change x V i := by
  let U j := generated (s j) ⊔ Submodule.span F {T j}
  obtain ⟨x,base,inj,gen⟩ := strip_bases B U
  refine ⟨x,base,inj,fun j V hv => ?_⟩
  obtain ⟨r,eq⟩ := transport_slots x inj (s j)
  obtain ⟨H⟩ := present_slots r (change x (T j))
  have generic : StripGeneric (generated r ⊔ Submodule.span F {change x (T j)}) := by
    simpa only [U,Submodule.map_sup,Submodule.map_span,Set.image_singleton,eq] using gen j
  have hr : change x V ∈ generated r := eq ▸ Submodule.mem_map_of_mem hv
  by_contra! same
  have residual : change x (T j) - change x V ∈ generated r := by
    apply H.strips generic le_sup_left
    · exact Submodule.sub_mem _ (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
        (Submodule.mem_sup_left hr)
    exact fun i hi => sub_eq_zero.mpr (same i hi)
  have out := (generated r).add_mem residual hr
  rw [sub_add_cancel,← eq] at out
  obtain ⟨u,hu,e⟩ := out
  exact bad j (inj e ▸ hu)

private abbrev Addresses (m q : ℕ) := Fin 3 × Fin m × Fin q × Fin q

private def address (h : q ≤ m) (a : Addresses m q) : Grid m m m :=
  let x := a.2.2.1.castLE h
  let y := a.2.2.2.castLE h
  match a.1 with
  | 0 => (x,y,a.2.1)
  | 1 => (x,a.2.1,y)
  | 2 => (a.2.1,x,y)

private theorem covers (h : q ≤ m) (i : Grid m m m) (low : TwoLow q i) :
    ∃ a, address h a = i := by
  rcases i with ⟨i,j,k⟩
  rcases low with ⟨hi,hj⟩ | ⟨hi,hk⟩ | ⟨hj,hk⟩
  · exact ⟨(0,k,⟨i.val,hi⟩,⟨j.val,hj⟩),rfl⟩
  · exact ⟨(1,j,⟨i.val,hi⟩,⟨k.val,hk⟩),rfl⟩
  exact ⟨(2,i,⟨j.val,hj⟩,⟨k.val,hk⟩),rfl⟩

/-- On a compressed cube the three strips use `3m q²` scalar readings,
including repeated entries in the central cube. -/
theorem cube_strips (three : A.card = 3) (h : t+1 ≤ m) (B : Subfield F) [Infinite B] :
    Probes A (Fin m) B t (3*m*(t+1)^2) := by
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := Finset.card_eq_three.mp three
  intro J _ G T dep bad
  let e := Equiv.refl (Fin m)
  let base : I → Fin m := fun _ => ⟨0,by omega⟩
  let R := readThree (F := F) e a b c base
  choose s eq using fun j => read_slots e a b c base hab hac hbc (G j) ⟨T j,dep j,bad j⟩
  have fail (j) : R (T j) ∉ generated (s j) := by
    rw [← eq]
    rintro ⟨u,hu,he⟩
    exact bad j (readThree_inj e a b c base hab hac hbc ((G j).on_space hu) (dep j) he ▸ hu)
  obtain ⟨x,hx,_,detect⟩ := common_strips B s (fun j => R (T j)) fail
  let P := (LinearMap.funLeft F F (address h)).comp ((change x).comp R)
  refine ⟨Addresses m (t+1),inferInstance,P,?_,?_,fun U hu i => change_mem x B hx (R U)
    (fun _ => hu _) (address h i)⟩
  · simp [Addresses,pow_two,mul_assoc]
  rintro j ⟨v,hv,he⟩
  obtain ⟨i,hi,ne⟩ := detect j (R v) (by rw [← eq]; exact ⟨v,hv,rfl⟩)
  obtain ⟨d,rfl⟩ := covers h i hi
  exact ne (congrFun he.symm d)

#check common_strips
#print axioms common_strips
#check cube_strips
#print axioms cube_strips
end TensorBasis

private def stripRead (e : I → Fin m → V) : Table I V F →ₗ[F] Table I (Fin m) F :=
  LinearMap.funLeft F F fun x i => e i (x i)

private theorem stripRead_on (e : I → Fin m → V) {T : Table I V F} (h : On A T) :
    On A (stripRead e T) := fun _ _ same => h _ _ fun i hi => congrArg (e i) (same i hi)

/-- Reading a possibly padded support preserves membership. A putative
representation is pulled back with zero extension on its free axes; outside
the fixed axes' supports the generators already vanish. -/
private theorem stripRead_system [NeZero m] (S : I → Finset V) (e : I → Fin m → V)
    (cover : ∀ i ∈ A, ∀ v ∈ S i, v ∈ Set.range (e i))
    (G : System A V F t) (fits : ∀ j, Fits S (A \ G.D j) (G.g j)) :
    ∃ H : System A (Fin m) F t, ∀ T, On A T → Fits S A T →
      (stripRead e T ∈ H.space ↔ T ∈ G.space) := by
  let H : System A (Fin m) F t := {
    D := G.D, sub := G.sub, g := fun j => stripRead e (G.g j),
    depends := fun j => stripRead_on e (G.depends j) }
  refine ⟨H,fun T dep fit => ⟨?_,?_⟩⟩
  · intro h
    obtain ⟨u,hu,eq⟩ := (H.mem _).mp h
    let back (x : I → V) (i : I) := Function.invFun (e i) (x i)
    let U j (x : I → V) := if ∀ i ∈ G.D j, x i ∈ S i then u j (back x) else 0
    refine (G.mem _).mpr ⟨U,fun j x y same => ?_,?_⟩
    · have iff : (∀ i ∈ G.D j, x i ∈ S i) ↔ ∀ i ∈ G.D j, y i ∈ S i :=
        forall_congr' fun i => forall_congr' fun hi => by rw [same i hi]
      have h := hu j (back x) (back y) fun i hi => congrArg (Function.invFun (e i)) (same i hi)
      simp only [U,iff,h]
    funext x
    rw [Finset.sum_apply]
    by_cases inside : ∀ i ∈ A, x i ∈ S i
    · let y := fun i => e i (back x i)
      have same : ∀ i ∈ A, y i = x i := fun i hi => Function.invFun_eq (cover i hi _ (inside i hi))
      have h := congrFun eq (back x)
      change T y = _ at h
      rw [dep y x same,Finset.sum_apply] at h
      rw [h]
      refine Finset.sum_congr rfl fun j _ => ?_
      change G.g j y * u j (back x) = G.g j x * U j x
      rw [G.depends j y x (fun i hi => same _ (Finset.sdiff_subset hi)),
        show U j x = u j (back x) from ite_eq_left (fun i hi => inside _ (G.sub j hi))]
    have zero : T x = 0 := by by_contra ne; exact inside (fit x ne)
    rw [zero]
    symm
    apply Finset.sum_eq_zero
    intro j _
    rw [Pi.mul_apply]
    by_cases nz : G.g j x = 0
    · rw [nz,zero_mul]
    have out : ¬ ∀ i ∈ G.D j, x i ∈ S i := by
      intro sub
      apply inside
      intro i hi
      by_cases hd : i ∈ G.D j
      · exact sub i hd
      exact fits j x nz i (Finset.mem_sdiff.mpr ⟨hi,hd⟩)
    simp [U,out]
  · intro h
    obtain ⟨u,hu,rfl⟩ := (G.mem _).mp h
    refine (H.mem _).mpr ⟨fun j => stripRead e (u j),fun j => stripRead_on e (hu j),?_⟩
    rw [map_sum]
    exact Finset.sum_congr rfl fun _ _ => rfl

private theorem strip_pad {k : ℕ} (G : System A V F k) (le : k ≤ t) :
    ∃ H : System A V F t, H.space = G.space := by
  induction le with
  | refl => exact ⟨G,rfl⟩
  | step _ ih =>
    obtain ⟨H,h⟩ := ih
    let K := H.pencil 0 (fun _ _ _ => rfl)
    refine ⟨K,Eq.trans ?_ h⟩
    ext T
    constructor
    · intro mem
      obtain ⟨u,dep,rfl⟩ := (K.mem _).mp mem
      refine (H.mem _).mpr ⟨fun j => u j.succ,
        fun j => by simpa [K,System.pencil] using dep j.succ,?_⟩
      simp [K,System.pencil,Fin.sum_univ_succ]
    intro mem
    simpa using K.space.neg_mem (H.pencil_mem 0 (fun _ _ _ => rfl) T mem)

section
variable [Fintype I] [Fintype V] [Nonempty V]

/-- Theorem 13, separate three-strip construction. First compress to width
`q floor(sqrt(2q))`, then use common bases and the two-pass strip tests. -/
theorem three_strip_probe (A : Finset I) (three : A.card = 3) (t : ℕ)
    (B : Subfield F) [Infinite B] : Probes A V B t (3*(t+1)^3*Nat.sqrt (2*(t+1))) := by
  intro J _ G T dep bad
  obtain ⟨P,S,size,small,keep,base⟩ := three_width A three t B G T dep bad
  let w := (t+1) * Nat.sqrt (2*(t+1))
  have wide : t+1 ≤ w := Nat.le_mul_of_pos_right _ (Nat.sqrt_pos.mpr (by omega))
  have : NeZero w := ⟨by omega⟩
  have read (i : I) : ∃ e : Fin w → V, i ∈ A → ∀ v ∈ S i, v ∈ Set.range e := by
    by_cases hi : i ∈ A
    · obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := ↥(S i)) (β := Fin w)
        (by simpa only [Fintype.card_coe,Fintype.card_fin] using size i hi)
      exact ⟨Function.extend f Subtype.val (fun _ => Classical.arbitrary V),
        fun _ v hv => ⟨f ⟨v,hv⟩,f.injective.extend_apply _ _ _⟩⟩
    exact ⟨fun _ => Classical.arbitrary V,fun h => (hi h).elim⟩
  choose e cover using read
  choose H mem using fun j => stripRead_system S e cover (P.image (G j))
    (fun k => small Finset.sdiff_subset ((G j).depends k))
  let R := (stripRead e).comp (P.act A)
  have onT j := P.localize (Finset.Subset.refl A) (dep j)
  have fail (j) : R (T j) ∉ (H j).space := fun h => keep j ((mem j _ (onT j)
    (small (Finset.Subset.refl A) (dep j))).mp h)
  obtain ⟨D,inst,L,card,detect,inside⟩ := TensorBasis.cube_strips three wide B H
    (fun j => R (T j)) (fun j => stripRead_on e (onT j)) fail
  refine ⟨D,inst,L.comp R,card.trans ?_,?_,fun v hv i => inside (R v) (fun _ => base v hv _) i⟩
  · unfold w; ring_nf; exact le_rfl
  rintro j ⟨v,hv,eq⟩
  have onV := (G j).on_space hv
  exact detect j ⟨R v,(mem j _ (P.localize (Finset.Subset.refl A) onV)
    (small (Finset.Subset.refl A) onV)).mpr (P.map_mem (G j) hv),eq⟩

end

/-- Relabel the three active axes only. Inactive indices need not even form
a finite type. -/
private theorem strip_axes (base : V) (G : System A V F t) :
    let R := LinearMap.funLeft F F (fun x : ↥A → V => fun i =>
      if h : i ∈ A then x ⟨i,h⟩ else base)
    ∃ H : System (Finset.univ : Finset ↥A) V F t, ∀ T, On A T → (R T ∈ H.space ↔ T ∈ G.space) := by
  intro R
  let _ : DecidableEq ↥A := fun _ _ => Classical.propDecidable _
  let D j := Finset.univ.filter (fun a : ↥A => a.val ∈ G.D j)
  let H : System (Finset.univ : Finset ↥A) V F t := {
    D := D
    sub := fun _ => Finset.subset_univ _
    g := fun j => R (G.g j)
    depends := by
      intro j x y same
      apply G.depends j
      intro i hi
      obtain ⟨ha,hd⟩ := Finset.mem_sdiff.mp hi
      have no : (⟨i,ha⟩ : ↥A) ∉ D j := by simp [D,hd]
      simp only [dite_eq_left ha,same _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,no⟩)] }
  refine ⟨H,fun T dep => ⟨?_,?_⟩⟩
  · intro mem
    obtain ⟨u,hu,eq⟩ := (H.mem _).mp mem
    let pack (x : I → V) (a : ↥A) := x a.val
    refine (G.mem _).mpr ⟨fun j x => u j (pack x),fun j x y same =>
      hu j _ _ fun a ha => same _ (Finset.mem_filter.mp ha).2,?_⟩
    funext x
    have at_x {B : Finset I} {v : Table I V F} (sub : B ⊆ A) (hv : On B v) :
        R v (pack x) = v x := hv _ x fun i hi => by simp [pack,sub hi]
    have h := congrFun eq (pack x)
    rw [at_x (Finset.Subset.refl A) dep,Finset.sum_apply] at h
    rw [h,Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => congrArg (· * u j (pack x))
      (at_x Finset.sdiff_subset (G.depends j))
  intro mem
  obtain ⟨u,hu,rfl⟩ := (G.mem _).mp mem
  refine (H.mem _).mpr ⟨fun j => R (u j),fun j x y same => ?_,?_⟩
  · apply hu j
    intro i hi
    have ha := G.sub j hi
    have hd : (⟨i,ha⟩ : ↥A) ∈ H.D j := by simp [H,D,hi]
    simp only [dite_eq_left ha,same _ hd]
  rw [map_sum]
  exact Finset.sum_congr rfl fun _ _ => rfl

/-- A single subfield-defined map preserves every membership answer, with
different numbers of generators allowed and no assumptions on the targets
beyond their active axes. -/
theorem three_strip_family [Finite V] [Finite J] {r : J → ℕ} (B : Subfield F) [Infinite B]
    (three : A.card = 3) (G : ∀ j, System A V F (r j)) (size : ∀ j, r j < q)
    (T : J → Table I V F) (dep : ∀ j, On A (T j)) :
    ∃ (D : Type) (_ : Fintype D) (P : Table I V F →ₗ[F] (D → F)),
      Fintype.card D ≤ 3*q^3*Nat.sqrt (2*q) ∧
      (∀ j, P (T j) ∈ (G j).space.map P ↔ T j ∈ (G j).space) ∧
      ∀ v : Table I V F, (∀ z, v z ∈ B) → ∀ i, P v i ∈ B := by
  by_cases ok : ∀ j, T j ∈ (G j).space
  · exact ⟨Empty,inferInstance,0,by simp,fun j => ⟨fun _ => ok j,
      fun h => Submodule.mem_map_of_mem h⟩,fun _ _ i => nomatch i⟩
  obtain ⟨j,hj⟩ := not_forall.mp ok
  have pos := size j
  obtain _ | q := q
  · omega
  have nonzero : T j ≠ 0 := fun h => hj (h.symm ▸ (G j).space.zero_mem)
  obtain ⟨x,_⟩ := Function.ne_iff.mp nonzero
  obtain ⟨a,_⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  let _ : Nonempty V := ⟨x a⟩
  let _ := Fintype.ofFinite V
  let Bad := {j // T j ∉ (G j).space}
  let _ := Fintype.ofFinite Bad
  choose H eq using fun b : Bad => strip_pad (G b.val) (Nat.le_of_lt_succ (size b.val))
  let R := LinearMap.funLeft F F (fun u : ↥A → V => fun i => if h : i ∈ A then u ⟨i,h⟩ else x a)
  choose K mem using fun b => strip_axes (x a) (H b)
  have fail (b : Bad) : R (T b.val) ∉ (K b).space := by
    intro h
    exact b.property (eq b ▸ (mem b _ (dep b.val)).mp h)
  have axes : (Finset.univ : Finset ↥A).card = 3 := by simp [three]
  have full (b : Bad) : On Finset.univ (R (T b.val)) := fun u v h =>
    congrArg (R (T b.val)) (funext fun i => h i (Finset.mem_univ _))
  obtain ⟨D,inst,P,card,detect,base⟩ := three_strip_probe _ axes q B K
    (fun b => R (T b.val)) full fail
  refine ⟨D,inst,P.comp R,card,fun k => ⟨?_,fun h => Submodule.mem_map_of_mem h⟩,
    fun v hv i => base (R v) (fun _ => hv _) i⟩
  rintro ⟨v,hv,h⟩
  by_contra bad
  let b : Bad := ⟨k,bad⟩
  exact detect b ⟨R v,(mem b v ((G k).on_space hv)).mpr (by rw [eq]; exact hv),h⟩

#check three_strip_family
#print axioms three_strip_family
#check three_strip_probe
#print axioms three_strip_probe
end SliceCore.Block
