module

public import SlackInteriorSplit
public import SlackWidths
public import JointRestricted

@[expose] public section
noncomputable section
namespace SliceCore.Block.SlackInterior.Layout
open Classical Finset Module Submodule JointKernel Rectangular.Slack

variable {n m t q r : ℕ} {I V X Y Z K H : Type} [Field K] {A : Finset I}
  (B : Layout I V X Y Z m) (G : System A V K t) (z : H → Fin m → Z)

/-- A list of high tuples, not necessarily the whole product. Keep the row
index separate for the compression that must commute with row elimination. -/
def readBox : Table I V K →ₗ[K] (X → Y × H → K) where
  toFun T x p := B.fibre T (z p.2) x p.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def restricted : Submodule K (X → Y × H → K) := G.space.map (B.readBox z)

/-- All the high fibres of the low pair space. -/
def pairFibres : Submodule K (X → Y × H → K) where
  carrier := {M | ∀ h, (fun x y => M x (y,h)) ∈ B.localPair G}
  zero_mem' _ := zero_mem _
  add_mem' ha hb h := add_mem (ha h) (hb h)
  smul_mem' a _ ha h := smul_mem _ a (ha h)

/-- Columns are tested at every high tuple, before the fresh compression. -/
def columnKernel (c : Fin r → Dual K (Y → K)) : Submodule K (X → Y × H → K) where
  carrier := {M | ∀ h j, colOutput (c j) (fun x y => M x (y,h)) = 0}
  zero_mem' _ j := map_zero (colOutput (X := X) (c j))
  add_mem' {M N} ha hb h j := by
    change colOutput (c j) ((fun x y => M x (y,h)) + (fun x y => N x (y,h))) = 0
    rw [map_add, ha h j, hb h j, add_zero]
  smul_mem' a M ha h j := by
    change colOutput (c j) (a • (fun x y => M x (y,h))) = 0
    rw [map_smul, ha h j, smul_zero]

def residual (c : Fin r → Dual K (Y → K)) : Submodule K (X → Y × H → K) :=
  B.restricted G z ⊓ columnKernel c

theorem mem_residual {c : Fin r → Dual K (Y → K)} {T : Table I V K} (mem : T ∈ G.space)
    (zero : ∀ h j, colOutput (c j) (B.fibre T (z h)) = 0) :
    B.readBox z T ∈ B.residual G z c := ⟨⟨T,mem,rfl⟩,zero⟩

/-- In particular, retaining actual columns gives the required kernel membership. -/
theorem mem_residual_cols {T : Table I V K} (mem : T ∈ G.space) (y : Fin r → Y)
    (zero : ∀ h j x, B.fibre T (z h) x (y j) = 0) :
    B.readBox z T ∈ B.residual G z (fun j => LinearMap.proj (y j)) :=
  B.mem_residual G z mem fun h j => funext (zero h j)

theorem pair_killed {c : Fin r → Dual K (Y → K)}
    (detect : Detects (B.localPair G) (0 : Fin 0 → _) c) :
    B.pairFibres (H := H) G ⊓ columnKernel c = ⊥ := by
  apply eq_bot_iff.mpr
  intro M hM
  change M = 0
  funext x p
  have zero := detect _ (hM.1 p.2) (fun i => Fin.elim0 i) (hM.2 p.2)
  exact congrFun (congrFun zero x) p.1

/-- Raw or quotient letters may be clipped or repeated. Only the actual
coordinate sets of the sampled points have to fit the nominal widths. -/
def Within (q : ℕ) (σ : I ≃ Fin n) : Prop :=
  ∃ S : I → Finset V, (∀ i, (S i).card ≤ Widths.cap q n (σ i).val) ∧
    ∀ x y h i, B.point x y (z h) i ∈ S i

theorem within_of_letters {σ : I ≃ Fin n} {L : I → Type} [∀ i, Fintype (L i)]
    (fit : Widths.Fits q σ L) (d : ∀ i, L i → V)
    (hit : ∀ x y h i, B.point x y (z h) i ∈ Set.range (d i)) : B.Within z q σ := by
  refine ⟨fun i => univ.image (d i),fun i => card_image_le.trans ?_,fun x y h i => ?_⟩
  · rw [card_univ]; exact fit i
  · obtain ⟨a,ha⟩ := hit x y h i
    exact mem_image.mpr ⟨a,mem_univ _,ha⟩

/-- Restrict any multiplier to a function of its free letters. No padding
letter is needed when some alphabets are empty. -/
private theorem free_coeff {D : Finset I} {u : Table I V K} (hu : On D u)
    (S : I → Finset V) :
    ∃ f : Widths.Free (fun i => ↥(S i)) D → K, ∀ w : ∀ i, ↥(S i),
      f (fun i => w i) = u (fun i => (w i).val) := by
  let p (w : ∀ i, ↥(S i)) : Widths.Free (fun i => ↥(S i)) D := fun i => w i
  refine ⟨fun a => if h : ∃ w, p w = a then u (fun i => (h.choose i).val) else 0, fun w => ?_⟩
  have h : ∃ v, p v = p w := ⟨w,rfl⟩
  change (if h : ∃ v, p v = p w then u (fun i => (h.choose i).val) else 0) = _
  rw [dite_eq_left h]
  exact hu _ _ fun i hi => congrArg Subtype.val (congrFun h.choose_spec ⟨i,hi⟩)

variable [Fintype I] [DecidableEq I] {σ : I ≃ Fin n}

/-- The high positions in the orientation are precisely the high axes of the layout. -/
def Aligned (σ : I ≃ Fin n) : Prop :=
  ∀ i, 2 ≤ (σ i).val ↔ ∃ a, B.axis (.inr a) = i

private theorem fixed_high (align : B.Aligned σ) {D : Finset I} (two : D.card + 2 ≤ n)
    (h : D ≠ Widths.highs σ) : ∃ i, i ∉ D ∧ 2 ≤ (σ i).val := by
  by_contra! bad
  have sub : Widths.highs σ ⊆ D := fun i hi => by
    by_contra he
    exact (not_lt.mpr (mem_filter.mp hi).2) (bad i he)
  have card : m ≤ (Widths.highs σ).card := by
    rw [← Fintype.card_fin m, ← card_univ]
    refine card_le_card_of_injOn (fun a => B.axis (.inr a)) (fun a _ => ?_)
      (fun _ _ _ _ eq => Sum.inr.inj (B.axis.injective eq))
    exact mem_filter.mpr ⟨mem_univ _, (align _).mpr ⟨a,rfl⟩⟩
  have eq := Fintype.card_congr (B.axis.trans σ)
  rw [Fintype.card_sum,Fintype.card_bool,Fintype.card_fin,Fintype.card_fin] at eq
  exact h (eq_of_subset_of_card_le sub (by omega)).symm

/-- Split the actual image of `G.space`. The two enclosing spaces are
images of the independent free-tuple multiplication maps. In particular,
the remote space is fixed before any particular multipliers are chosen. -/
theorem restricted_split (hn : 3 ≤ n) (hq : 0 < q) (size : t ≤ q)
    (two : ∀ j, (G.D j).card + 2 ≤ n) (align : B.Aligned σ) (fit : B.Within z q σ) :
    ∃ P N : Submodule K (X → Y × H → K), B.restricted G z ≤ P ⊔ N ∧
      P ≤ B.pairFibres G ∧ finrank K P ≤ q * Widths.high q n ∧ finrank K N ≤ Widths.remote q n := by
  obtain ⟨S,small,hit⟩ := fit
  let L := fun i => ↥(S i)
  have fits : Widths.Fits q σ L := fun i => (Fintype.card_coe (S i)).le.trans (small i)
  let w (x : X) (y : Y) (h : H) : ∀ i, L i := fun i => ⟨_,hit x y h i⟩
  let R : ((∀ i, L i) → K) →ₗ[K] (X → Y × H → K) :=
    { toFun := fun f x p => f (w x p.1 p.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let g (j : Fin t) (v : ∀ i, L i) := G.g j (fun i => (v i).val)
  let loc (j : Fin t) := G.D j = Widths.highs σ
  let J := {j // loc j}
  let U := {j // ¬loc j}
  let P := Widths.generate (fun _ : J => Widths.highs σ) (fun j => g j.val)
  let N := Widths.generate (fun j : U => G.D j.val) (fun j => g j.val)
  have count (p : Fin t → Prop) [DecidablePred p] : Fintype.card {j // p j} ≤ q :=
    (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans
      ((Fintype.card_fin t).le.trans size)
  refine ⟨P.range.map R,N.range.map R,?_,?_,
    (finrank_map_le _ _).trans (Widths.pair_dimension hn hq fits _ (count loc)),
    (finrank_map_le _ _).trans (Widths.remote_dimension hn hq fits _ _ (count (fun j => ¬loc j))
      (fun j => two j.val) (fun j => B.fixed_high align (two j.val) j.property))⟩
  · rintro _ ⟨T,mem,rfl⟩
    obtain ⟨u,hu,rfl⟩ := (G.mem _).mp mem
    have hp (j : J) : On (Widths.highs σ) (u j.val) := j.property ▸ hu j.val
    choose a ha using fun j : J => free_coeff (hp j) S
    choose b hb using fun j : U => free_coeff (hu j.val) S
    let f : (Σ _ : J, Widths.Free L (Widths.highs σ)) → K := fun v => a v.1 v.2
    let k : (Σ j : U, Widths.Free L (G.D j.val)) → K := fun v => b v.1 v.2
    refine mem_sup.mpr ⟨_,⟨_,⟨f,rfl⟩,rfl⟩,_,⟨_,⟨k,rfl⟩,rfl⟩,?_⟩
    funext x p
    let v := w x p.1 p.2
    change (∑ j : J, g j.val v * a j (fun i => v i)) +
      (∑ j : U, g j.val v * b j (fun i => v i)) = _
    simp only [ha, hb, readBox, LinearMap.coe_mk, AddHom.coe_mk, fibre, Finset.sum_apply, Pi.mul_apply]
    exact Fintype.sum_subtype_add_sum_subtype loc (fun j => g j v * u j (fun i => (v i).val))
  · rintro _ ⟨_,⟨f,rfl⟩,rfl⟩ h
    by_cases hx : Nonempty (X × Y)
    · obtain ⟨x₀,y₀⟩ := hx
      let v : Widths.Free L (Widths.highs σ) := fun i => w x₀ y₀ h i
      have same (x : X) (y : Y) : (fun i : ↥(Widths.highs σ) => w x y h i) = v := by
        funext i
        apply Subtype.ext
        change B.point x y (z h) i = B.point x₀ y₀ (z h) i
        obtain ⟨a,ha⟩ := (align i).mp (mem_filter.mp i.property).2
        simp [← ha, point]
      have eq : (fun x y => R (P f) x (y,h)) = ∑ j : J, f ⟨j,v⟩ • B.fibre (G.g j) (z h) := by
        funext x y
        change (∑ j : J, g j.val (w x y h) * f ⟨j,fun i => w x y h i⟩) = _
        simp only [same,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
        exact sum_congr rfl fun _ _ => mul_comm _ _
      rw [eq]
      apply Submodule.sum_mem
      intro j _
      apply smul_mem
      have localFree (a) : a ∈ B.free (G.D j) := by
        simp only [free,show G.D j = Widths.highs σ from j.property,Widths.highs,mem_filter,
          mem_univ,true_and]
        exact (align _).mpr ⟨a,rfl⟩
      exact subset_span ⟨j.val,localFree,1,fun _ _ _ => rfl,z h,by rw [mul_one]⟩
    · have eq : (fun x y => R (P f) x (y,h)) = 0 := funext fun x => funext fun y =>
        (hx ⟨(x,y)⟩).elim
      rw [eq]; exact zero_mem _

/-- Collapse all coordinates to a single index for scalar compression. -/
def flattened : Submodule K (X × Y × H → K) :=
  (B.restricted G z).map (LinearEquiv.curry K K X (Y × H)).symm.toLinearMap

omit [Fintype I] [DecidableEq I] in
theorem mem_flattened {T : Table I V K} (mem : T ∈ G.space) :
    (fun p : X × Y × H => B.fibre T (z p.2.2) p.1 p.2.1) ∈ B.flattened G z :=
  ⟨_,⟨T,mem,rfl⟩,rfl⟩

variable [Fintype X] [Fintype Y] [Fintype H]

omit [Fintype I] [DecidableEq I] in
/-- The high tuples may come from several boxes or just the interior;
only the number of different letters on each high axis enters the bound. -/
theorem within_of_sides (align : B.Aligned σ)
    (hx : Fintype.card X ≤ Widths.low q n) (hy : Fintype.card Y ≤ Widths.low q n)
    (hz : ∀ a, (univ.image fun h => z h a).card ≤ Widths.cap q n (σ (B.axis (.inr a))).val) :
    B.Within z q σ := by
  let S (i : I) := match B.axis.symm i with
    | .inl false => univ.image B.row
    | .inl true => univ.image B.col
    | .inr a => (univ.image fun h => z h a).image (B.high a)
  have low (b : Bool) : Widths.cap q n (σ (B.axis (.inl b))).val = Widths.low q n := by
    apply ite_eq_left
    apply lt_of_not_ge
    intro h
    obtain ⟨a,eq⟩ := (align _).mp h
    cases B.axis.injective eq
  refine ⟨S,fun i => ?_,fun x y h i => ?_⟩
  · obtain ⟨b | a,rfl⟩ := B.axis.surjective i
    · rw [low]
      cases b <;> simp only [S,Equiv.symm_apply_apply]
      · exact card_image_le.trans ((card_univ : #(@univ X _) = _).le.trans hx)
      · exact card_image_le.trans ((card_univ : #(@univ Y _) = _).le.trans hy)
    · simp only [S,Equiv.symm_apply_apply]
      exact card_image_le.trans (hz a)
  · obtain ⟨b | a,rfl⟩ := B.axis.surjective i
    · cases b <;> simp [point,S]
    · simp only [point,S,Equiv.symm_apply_apply]
      exact mem_image.mpr ⟨_,mem_image.mpr ⟨h,mem_univ _,rfl⟩,rfl⟩

/-- With neither axis allowed the entire restricted image can be tested. -/
theorem restricted_dimension (hn : 3 ≤ n) (hq : 0 < q) (size : t ≤ q)
    (two : ∀ j, (G.D j).card + 2 ≤ n) (align : B.Aligned σ) (fit : B.Within z q σ) :
    finrank K (B.restricted G z) ≤ Widths.neither q n := by
  obtain ⟨P,N,sub,_,hp,hn'⟩ := B.restricted_split G z hn hq size two align fit
  have eq := finrank_sup_add_finrank_inf_eq P N
  exact (finrank_mono sub).trans (((Nat.le_add_right _ _).trans_eq eq).trans
    (Nat.add_le_add hp hn'))

/-- The `generic_linear` input for the no-allowed-axis case. -/
theorem neither_dimension (hn : 3 ≤ n) (hq : 0 < q) (size : t ≤ q)
    (two : ∀ j, (G.D j).card + 2 ≤ n) (align : B.Aligned σ) (fit : B.Within z q σ) :
    finrank K (B.flattened G z) ≤ Widths.neither q n :=
  (finrank_map_le _ _).trans (B.restricted_dimension G z hn hq size two align fit)

/-- The `generic_compression` input with only the row axis allowed.
The columns need not vanish on the pair and nonlocal parts separately:
adjoin the pair part back to the residual space and cancel its dimension. -/
theorem one_dimension (hn : 3 ≤ n) (hq : 0 < q) (size : t ≤ q)
    (two : ∀ j, (G.D j).card + 2 ≤ n) (align : B.Aligned σ) (fit : B.Within z q σ)
    {c : Fin r → Dual K (Y → K)} (detect : Detects (B.localPair G) (0 : Fin 0 → _) c) :
    finrank K (B.residual G z c) ≤ Widths.remote q n := by
  obtain ⟨P,N,sub,localP,_,hn'⟩ := B.restricted_split G z hn hq size two align fit
  let R := B.residual G z c
  have dis : P ⊓ R = ⊥ := eq_bot_iff.mpr
    ((inf_le_inf localP (show R ≤ columnKernel c from inf_le_right)).trans_eq (B.pair_killed G detect))
  have le : P ⊔ R ≤ P ⊔ N := sup_le le_sup_left (inf_le_left.trans sub)
  have bound := finrank_mono le
  have dim := finrank_sup_add_finrank_inf_eq P R
  rw [dis,finrank_bot,add_zero] at dim
  have tot := finrank_sup_add_finrank_inf_eq P N
  change finrank K R ≤ _
  omega

#check within_of_sides
#print axioms within_of_sides
#check mem_residual_cols
#print axioms mem_residual_cols
#check mem_residual
#print axioms mem_residual
#check mem_flattened
#print axioms mem_flattened
#check within_of_letters
#print axioms within_of_letters
#check restricted_dimension
#print axioms restricted_dimension
#check neither_dimension
#print axioms neither_dimension
#check one_dimension
#print axioms one_dimension
#check restricted_split
#print axioms restricted_split
#check pair_killed
#print axioms pair_killed
end SliceCore.Block.SlackInterior.Layout
