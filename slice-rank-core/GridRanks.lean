module

public import RankSum

@[expose] public section
noncomputable section
namespace SliceCore.Block.FullPair.GridRanks
open Classical Module Submodule

variable {F Z X Y U : Type} [Field F] [Fintype Z] [Fintype X] [Fintype Y]
  {a b c q : ℕ}

def rows (M : Z → X → Y → F) : Submodule F (Y → F) :=
  span F (Set.range fun p : Z × X => M p.1 p.2)

def joint (M : Z → X → Y → F) : ℕ :=
  max (finrank F (rows M)) (finrank F (rows fun z => flip (M z)))

/-- Coordinates in `J` start at one; the matrix indices start at zero. -/
def Supported (J : Finset (ℕ × ℕ)) (M : Z → Fin a → Fin b → F) : Prop :=
  ∀ z x y, M z x y ≠ 0 → (x.val + 1, y.val + 1) ∈ J

private theorem row_bound (M : Z → Fin a → Fin b → F) (j : ℕ)
    (S : Finset (Fin b)) (tail : ∀ z x y, j ≤ x.val → M z x y ≠ 0 → y ∈ S) :
    finrank F (rows M) ≤ j * Fintype.card Z + S.card := by
  let f : (Fin j × Z) ⊕ ↥S → Fin b → F := Sum.elim
    (fun p => if h : p.1.val < a then M p.2 ⟨p.1.val,h⟩ else 0)
    (fun y => Pi.single y.val 1)
  let W := span F (Set.range f)
  have sub : rows M ≤ W := by
    apply span_le.mpr
    rintro _ ⟨⟨z,x⟩,rfl⟩
    change M z x ∈ W
    by_cases hx : x.val < j
    · have e : f (.inl (⟨x.val,hx⟩,z)) = M z x := by simp [f,x.isLt]
      exact subset_span ⟨_,e⟩
    rw [← Finset.univ_sum_single (M z x)]
    apply W.sum_mem
    intro y _
    by_cases hy : M z x y = 0
    · simp [hy]
    have mem : Pi.single y (1 : F) ∈ W := subset_span
      ⟨Sum.inr ⟨y,tail z x y (by omega) hy⟩,rfl⟩
    have eq : M z x y • Pi.single y (1 : F) = (Pi.single y (M z x y) : Fin b → F) := by
      funext i
      by_cases hi : i = y <;> simp [hi]
    exact eq ▸ W.smul_mem (M z x y) mem
  exact (finrank_mono sub).trans ((finrank_range_le_card f).trans (by simp))

def Down (J : Finset (ℕ × ℕ)) : Prop :=
  ∀ ⦃x y x' y' : ℕ⦄, x' ≤ x → y' ≤ y → (x+1,y+1) ∈ J → (x'+1,y'+1) ∈ J

theorem joint_bound (J : Finset (ℕ × ℕ)) (down : Down J)
    (M : Z → Fin a → Fin b → F) (hs : Supported J M) (j : ℕ) :
    joint M ≤ j * Fintype.card Z + gridFiber J Prod.fst j + gridFiber J Prod.snd j := by
  apply max_le
  · let S := Finset.univ.filter fun y : Fin b => (j+1,y.val+1) ∈ J
    have sz : S.card ≤ gridFiber J Prod.fst j := by
      apply Finset.card_le_card_of_injOn (fun y => (j+1,y.val+1))
      · intro y hy
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).2,rfl⟩
      · intro y _ y' _ eq
        exact Fin.ext (Nat.succ.inj (congrArg Prod.snd eq))
    refine (row_bound M j S ?_).trans (by omega)
    intro z x y hx nz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,down hx le_rfl (hs z x y nz)⟩
  · let S := Finset.univ.filter fun x : Fin a => (x.val+1,j+1) ∈ J
    have sz : S.card ≤ gridFiber J Prod.snd j := by
      apply Finset.card_le_card_of_injOn (fun x => (x.val+1,j+1))
      · intro x hx
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2,rfl⟩
      · intro x _ x' _ eq
        exact Fin.ext (Nat.succ.inj (congrArg Prod.fst eq))
    refine (row_bound (fun z => flip (M z)) j S ?_).trans (by omega)
    intro z y x hy nz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,down le_rfl hy (hs z x y nz)⟩

abbrev Test (Z : Type) (c : ℕ) := Z × Fin c × Fin c

/-- A mixed generator fixes one low and at least one high axis. Its free high
index is `k` (either projection, or constant if neither is free). `u` reads
its multiplier at that index. -/
def Mixed (M : Z → X → Y → F) (R : Test Z c → U → F) : Prop :=
  ∃ (k : Fin c × Fin c → Fin c) (G : Fin c × Fin c → X → F)
    (u : Fin c → Y → U → F), ∀ t v,
    R t v = ∑ x, G t.2 x * ∑ y, M t.1 x y * u (k t.2) y v

/-- Restrictions of the tests to one generator, as functions of its multiplier.
AB gives zero; ABC, ABD and ABCD give scaled readings of a scalar multiplier;
CD gives one fixed functional per local test, scaled by the high matrix. -/
def Contribution (M : Z → X → Y → F) (R : Test Z c → U → F) : Prop :=
  R = 0 ∨ Mixed M R ∨ Mixed (fun z => flip (M z)) R ∨
  (∃ (k : Test Z c → Fin c) (u : Fin c → U → F) (s : Test Z c → F),
    ∀ t, R t = s t • u (k t)) ∨
  (∃ (u : Z → U → F) (s : Fin c × Fin c → F), ∀ t, R t = s t.2 • u t.1)

omit [Fintype Z] in
private theorem mixed_cost [Fintype U] (M : Z → X → Y → F) (R : Test Z c → U → F)
    (h : Mixed M R) : finrank F (span F (Set.range R)) ≤ c * finrank F (rows M) := by
  obtain ⟨k,G,u,h⟩ := h
  let L : (Fin c → rows M) →ₗ[F] (U → F) :=
    { toFun := fun f v => ∑ i, ∑ y, (f i).val y * u i y v
      map_add' := by intros; funext; simp [add_mul,Finset.sum_add_distrib]
      map_smul' := by intros; funext; simp [Finset.mul_sum,mul_assoc] }
  have sub : span F (Set.range R) ≤ L.range := by
    apply span_le.mpr
    rintro _ ⟨t,rfl⟩
    let m (x : X) : rows M := ⟨M t.1 x,subset_span ⟨(t.1,x),rfl⟩⟩
    refine ⟨∑ x, G t.2 x • Pi.single (k t.2) (m x), ?_⟩
    rw [map_sum]
    funext v
    rw [h,Finset.sum_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_smul, Pi.smul_apply,smul_eq_mul]
    congr 1
    change (∑ i, ∑ y, ((Pi.single (k t.2) (m x) : Fin c → rows M) i).val y * u i y v) = _
    rw [Finset.sum_eq_single (k t.2)]
    · simp [m]
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · simp
  exact (finrank_mono sub).trans (L.finrank_range_le.trans (by
    simp [finrank_pi_fintype]))

private theorem scaled_cost {I T : Type} [Fintype I] [Fintype U]
    (R : T → U → F) (u : I → U → F) (k : T → I) (s : T → F)
    (h : ∀ t, R t = s t • u (k t)) :
    finrank F (span F (Set.range R)) ≤ Fintype.card I := by
  refine (finrank_mono ?_).trans (finrank_range_le_card u)
  apply span_le.mpr
  rintro _ ⟨t,rfl⟩
  rw [h]
  exact smul_mem _ _ (subset_span ⟨_,rfl⟩)

theorem charge [Fintype U] (hc : q < c) (M : Z → X → Y → F)
    (small : Fintype.card Z ≤ q) (li : LinearIndependent F M)
    (R : Fin q → Test Z c → U → F) (cost : ∀ i, Contribution M (R i))
    (tests : LinearIndependent F (fun t i => R i t)) :
    c * Fintype.card Z ≤ q * joint M := by
  cases isEmpty_or_nonempty Z with
  | inl h => simp
  | inr h =>
    obtain ⟨z⟩ := h
    obtain ⟨x,hx⟩ := Function.ne_iff.mp (li.ne_zero z)
    have pos : 1 ≤ joint M := by
      have hn : Nontrivial (rows M) :=
        ⟨⟨⟨M z x,subset_span ⟨(z,x),rfl⟩⟩,0,fun e => hx (congrArg Subtype.val e)⟩⟩
      exact (finrank_pos_iff.mpr hn).trans_le (le_max_left _ _)
    let W i := span F (Set.range (R i))
    have dim (i) : finrank F (W i) ≤ c * joint M := by
      rcases cost i with e | h | h | ⟨k,u,s,h⟩ | ⟨u,s,h⟩
      · have bot : W i = ⊥ := by
          apply le_bot_iff.mp
          apply span_le.mpr
          rintro _ ⟨t,rfl⟩
          simp [e]
        rw [bot]
        simp
      · exact (mixed_cost M _ h).trans (Nat.mul_le_mul_left _ (le_max_left _ _))
      · exact (mixed_cost _ _ h).trans (Nat.mul_le_mul_left _ (le_max_right _ _))
      · exact (scaled_cost (R i) u k s h).trans (by
          rw [Fintype.card_fin]; exact Nat.le_mul_of_pos_right _ pos)
      · exact (scaled_cost (R i) u Prod.fst (fun t => s t.2) h).trans
          (small.trans (hc.le.trans (Nat.le_mul_of_pos_right _ pos)))
    let A (t : Test Z c) (i : Fin q) : W i := ⟨R i t,subset_span ⟨t,rfl⟩⟩
    have ind : LinearIndependent F A := by
      rw [Fintype.linearIndependent_iff] at tests ⊢
      intro f hf
      apply tests f
      funext i
      have eq := congrArg (fun a : ∀ i, W i => (a i).val) hf
      simpa only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,Submodule.coe_sum,
        Submodule.coe_smul_of_tower,Submodule.coe_zero,A] using eq
    have d := ind.fintype_card_le_finrank
    rw [finrank_pi_fintype] at d
    have bound := d.trans (Finset.sum_le_sum (s := Finset.univ) fun i _ => dim i)
    simp only [Test,Fintype.card_prod,Fintype.card_fin,Finset.sum_const,Finset.card_univ,
      smul_eq_mul] at bound
    apply Nat.le_of_mul_le_mul_left _ (show 0 < c by omega)
    convert bound using 1 <;> ring

theorem count_le (J : Finset (ℕ × ℕ)) (M : Z → Fin a → Fin b → F)
    (hs : Supported J M) (li : LinearIndependent F M) : Fintype.card Z ≤ J.card := by
  let S := Finset.univ.filter fun p : Fin a × Fin b => (p.1.val+1,p.2.val+1) ∈ J
  let f (z : Z) (p : ↥S) := M z p.val.1 p.val.2
  have ind : LinearIndependent F f := by
    rw [Fintype.linearIndependent_iff] at li ⊢
    intro d hd
    apply li d
    funext x y
    by_cases h : (x,y) ∈ S
    · simpa only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,f] using
        congrFun hd ⟨(x,y),h⟩
    · have zero (z) : M z x y = 0 := by
        by_contra nz
        exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs z x y nz⟩)
      simp [Finset.sum_apply,zero]
  have sz := ind.fintype_card_le_finrank
  rw [finrank_pi,Fintype.card_coe] at sz
  refine sz.trans (Finset.card_le_card_of_injOn (fun p => (p.1.val+1,p.2.val+1)) ?_ ?_)
  · exact fun _ hp => (Finset.mem_filter.mp hp).2
  · intro p _ r _ eq
    exact Prod.ext (Fin.ext (Nat.succ.inj (congrArg Prod.fst eq)))
      (Fin.ext (Nat.succ.inj (congrArg Prod.snd eq)))

variable {I : ℕ → Type} [∀ c, Fintype (I c)]

def Tested (q c : ℕ) (M : Z → Fin a → Fin b → F) : Prop :=
  LinearIndependent F M ∧ ∃ (d : ℕ) (R : Fin q → Test Z c → Fin d → F),
    (∀ i, Contribution M (R i)) ∧ LinearIndependent F (fun t i => R i t)

theorem tail (hq : 0 < q) (J : Finset (ℕ × ℕ)) (down : Down J) (size : J.card ≤ q)
    (M : ∀ c, I c → Fin a → Fin b → F)
    (hs : ∀ c, q < c → Supported J (M c)) (ht : ∀ c, q < c → Tested q c (M c))
    (n : ℕ) : ∑ c ∈ Finset.range n with q < c, joint (M c) ≤ 8 * q * q := by
  refine rank_tail_sum_of_grid hq J size _ (fun c => Fintype.card (I c)) ?_
    (fun c hc => joint_bound J down _ (hs c hc)) n
  intro c hc
  obtain ⟨li,d,R,cost,ind⟩ := ht c hc
  exact charge hc _ ((count_le J _ (hs c hc) li).trans size) li R cost ind

omit [Fintype X] [Fintype Y] in
/-- Local annihilators are determined by their nonpivot coordinates. If the
only possible nonzero ones are the designated `Z` coordinates, subtracting
the corresponding normal relations eliminates the entire annihilator. -/
theorem local_span (A : Submodule F (X → Y → F)) (N : Set (X × Y))
    (separates : ∀ f ∈ A, (∀ p ∈ N, f p.1 p.2 = 0) → f = 0)
    (p : Z → X × Y) (M : Z → X → Y → F) (mem : ∀ z, M z ∈ A)
    (normal : ∀ z v, v ∈ N → M z v.1 v.2 = if p z = v then 1 else 0)
    (inj : Function.Injective p) (T : X → Y → F) (ht : T ∈ A)
    (support : ∀ v ∈ N, T v.1 v.2 ≠ 0 → v ∈ Set.range p) :
    T ∈ span F (Set.range M) := by
  let s z := T (p z).1 (p z).2
  have eq : T - ∑ z, s z • M z = 0 := by
    refine separates _ (A.sub_mem ht (A.sum_mem fun z _ => A.smul_mem _ (mem z))) ?_
    intro v hv
    simp only [Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,normal _ v hv]
    by_cases h : v ∈ Set.range p
    · obtain ⟨z,rfl⟩ := h
      simp [inj.eq_iff,s]
    · have ne (z) : p z ≠ v := fun e => h ⟨z,e⟩
      simp [ne,not_ne_iff.mp (mt (support v hv) h)]
  rw [sub_eq_zero.mp eq]
  exact sum_mem fun z _ => smul_mem _ _ (subset_span ⟨z,rfl⟩)

#check local_span
#print axioms local_span
abbrev High (q n : ℕ) := ↥((Finset.range n).filter fun c => q < c)

/-- The AD | BC matrix after restriction to one high region. The exceptional
fibre may even be an arbitrary slice at a single D coordinate. -/
theorem cut_rank {D : Type} [Fintype D] (hq : 0 < q)
    (J : Finset (ℕ × ℕ)) (down : Down J) (size : J.card ≤ q)
    (M : ∀ c, I c → Fin a → Fin b → F)
    (hs : ∀ c, q < c → Supported J (M c)) (ht : ∀ c, q < c → Tested q c (M c))
    (n : ℕ) (T : Matrix (Fin a × D) (Fin b × High q n) F)
    (special : D → Prop) (one : ∀ d e, special d → special e → d = e)
    (localSpan : ∀ d, ¬ special d → ∀ c : High q n,
      (fun x y => T (x,d) (y,c)) ∈ span F (Set.range (M c.val))) :
    T.rank ≤ 8 * q * q + a := by
  let W (c : High q n) := rows (M c.val)
  have dim : finrank F (∀ c, W c) ≤ 8 * q * q := by
    rw [finrank_pi_fintype]
    have bound := tail hq J down size M hs ht n
    rw [← Finset.sum_attach] at bound
    refine le_trans ?_ bound
    exact Finset.sum_le_sum fun c _ => le_max_left _ _
  let L : (∀ c, W c) →ₗ[F] (Fin b × High q n → F) :=
    { toFun := fun f p => (f p.2).val p.1
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let E (x : Fin a) : Fin b × High q n → F :=
    if h : ∃ d, special d then T (x,h.choose) else 0
  let V := span F (Set.range E)
  have sub : span F (Set.range T.row) ≤ L.range ⊔ V := by
    apply span_le.mpr
    rintro _ ⟨⟨x,d⟩,rfl⟩
    by_cases hd : special d
    · apply le_sup_right (a := L.range) (b := V)
      have h : ∃ d, special d := ⟨d,hd⟩
      exact subset_span ⟨x,by simp [E,h,one _ _ h.choose_spec hd,Matrix.row]⟩
    · apply le_sup_left (a := L.range) (b := V)
      have mem (c : High q n) : (fun y => T (x,d) (y,c)) ∈ W c := by
        let P : (Fin a → Fin b → F) →ₗ[F] (Fin b → F) := LinearMap.proj x
        have incl : span F (Set.range (M c.val)) ≤ (W c).comap P := by
          apply span_le.mpr
          rintro _ ⟨z,rfl⟩
          exact subset_span (s := Set.range fun p : I c.val × Fin a => M c.val p.1 p.2)
            ⟨(z,x),rfl⟩
        exact incl (localSpan d hd c)
      exact ⟨fun c => ⟨_,mem c⟩,rfl⟩
  rw [Matrix.rank_eq_finrank_span_row]
  refine (finrank_mono sub).trans ?_
  have sup := L.range.finrank_sup_add_finrank_inf_eq V
  have dl := L.finrank_range_le.trans dim
  have dv : finrank F V ≤ a := (finrank_range_le_card E).trans (Fintype.card_fin _).le
  omega

#check cut_rank
#print axioms cut_rank
#check joint_bound
#print axioms joint_bound
#check charge
#print axioms charge
#check tail
#print axioms tail
end SliceCore.Block.FullPair.GridRanks
