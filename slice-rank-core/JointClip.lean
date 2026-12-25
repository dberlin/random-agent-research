module
public import JointProfile
import all JointProfile

@[expose] public section
noncomputable section
namespace SliceCore.Block.JointKernel
open Classical Module Submodule
variable {F X Y : Type} [Field F] {q s t : ℕ}

/-- No prefix loses information. Redundant readings can be replaced by
coordinate projections before discarding everything past the physical side. -/
def Refines (P : (X → F) →ₗ[F] (Fin q → F)) (U : (X → F) →ₗ[F] (Fin s → F)) : Prop :=
  ∀ v k, (∀ i : Fin s, i.val < k → U v i = 0) → ∀ i : Fin q, i.val < k → P v i = 0

variable [Fintype X]
private theorem build_prefix (B : Subfield F) (P : (X → F) →ₗ[F] (Fin q → F))
    (base : ∀ v, (∀ x, v x ∈ B) → ∀ i, P v i ∈ B) (n : ℕ) (size : n ≤ min q (Fintype.card X)) :
    ∃ U : (X → F) →ₗ[F] (Fin n → F),
      (∀ v, (∀ x, v x ∈ B) → ∀ i, U v i ∈ B) ∧
      finrank F (LinearMap.ker U) ≤ Fintype.card X - n ∧
      ∀ v k, (∀ i : Fin n, i.val < k → U v i = 0) → ∀ i : Fin q, i.val < k → i.val < n → P v i = 0 := by
  induction n with
  | zero =>
    refine ⟨0,fun _ _ i => Fin.elim0 i,?_,fun _ _ _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
    exact (Submodule.finrank_le _).trans (by simp)
  | succ n ih =>
    obtain ⟨U,bU,dU,hU⟩ := ih (by omega)
    let j : Fin q := ⟨n,by omega⟩
    have next : ∃ l : Dual F (X → F), (∀ v, (∀ x, v x ∈ B) → l v ∈ B) ∧
        (∀ v, U v = 0 → l v = 0 → P v j = 0) ∧
        (LinearMap.ker U = ⊥ ∨ ∃ v, U v = 0 ∧ l v ≠ 0) := by
      by_cases h : ∃ v, U v = 0 ∧ P v j ≠ 0
      · exact ⟨(LinearMap.proj j).comp P,fun v hv => base v hv j,fun _ _ z => z,.inr h⟩
      push Not at h
      by_cases bot : LinearMap.ker U = ⊥
      · exact ⟨0,fun _ _ => B.zero_mem,fun v hv _ => h v hv,.inl bot⟩
      obtain ⟨v,hv,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot bot
      obtain ⟨x,hx⟩ := Function.ne_iff.mp ne
      exact ⟨LinearMap.proj x,fun _ hy => hy x,fun w hw _ => h w hw,
        .inr ⟨v,LinearMap.mem_ker.mp hv,hx⟩⟩
    obtain ⟨l,bl,old,gain⟩ := next
    let A : (X → F) →ₗ[F] (Fin (n+1) → F) := LinearMap.pi
      (Fin.snoc (fun i => (LinearMap.proj i).comp U) l)
    have fst (v) (i : Fin n) : A v i.castSucc = U v i := by
      simp [A,Fin.snoc_castSucc]
    have lst (v) : A v (Fin.last n) = l v := by simp [A]
    refine ⟨A,?_,?_,?_⟩
    · intro v hv i
      cases i using Fin.lastCases with
      | last => rw [lst]; exact bl v hv
      | cast i => rw [fst]; exact bU v hv i
    · have sub : LinearMap.ker A ≤ LinearMap.ker U := by
        intro v hv
        apply LinearMap.mem_ker.mpr
        funext i
        rw [← fst, LinearMap.mem_ker.mp hv]; rfl
      rcases gain with bot | ⟨v,hv,ne⟩
      · rw [eq_bot_iff.mpr (sub.trans bot.le),finrank_bot]; omega
      have strict : LinearMap.ker A < LinearMap.ker U := by
        refine lt_of_le_not_ge sub fun rev => ne ?_
        rw [← lst,LinearMap.mem_ker.mp (rev (LinearMap.mem_ker.mpr hv))]; rfl
      have := finrank_lt_finrank_of_lt strict
      omega
    · intro v k van i hi bound
      have pre (a : Fin n) (ha : a.val < k) : U v a = 0 := by
        rw [← fst]; exact van a.castSucc ha
      by_cases small : i.val < n
      · exact hU v k pre i hi small
      have eq : i = j := Fin.ext (by change i.val = n; omega)
      rw [eq]
      apply old
      · exact funext fun a => pre a (by omega)
      rw [← lst]; exact van _ (by rw [Fin.val_last]; omega)

theorem clip_axis (B : Subfield F) (P : (X → F) →ₗ[F] (Fin q → F))
    (base : ∀ v, (∀ x, v x ∈ B) → ∀ i, P v i ∈ B) :
    ∃ U : (X → F) →ₗ[F] (Fin (min q (Fintype.card X)) → F),
      (∀ v, (∀ x, v x ∈ B) → ∀ i, U v i ∈ B) ∧ Refines P U := by
  obtain ⟨U,bU,dU,hU⟩ := build_prefix B P base _ le_rfl
  refine ⟨U,bU,fun v k van i hi => ?_⟩
  by_cases small : i.val < min q (Fintype.card X)
  · exact hU v k van i hi small
  have bot : LinearMap.ker U = ⊥ := finrank_eq_zero.mp (by omega)
  have mem : v ∈ LinearMap.ker U := LinearMap.mem_ker.mpr (funext fun j => van j (by omega))
  rw [bot,mem_bot] at mem
  rw [mem,map_zero]; rfl

variable [Fintype Y] {a b : ℕ}

/-- Read only the initial cross on a possibly nonsquare rectangle. -/
def clipped (s t : ℕ) (U : (X → F) →ₗ[F] (Fin a → F)) (V : (Y → F) →ₗ[F] (Fin b → F)) :=
  (readings (initial a s) (initial b t)).comp (compressPair U V)

private theorem rank_le_of_zero {V W : Type} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (D : Submodule F (X → Y → F))
    (L : (X → Y → F) →ₗ[F] V) (R : (X → Y → F) →ₗ[F] W)
    (h : ∀ M, R M = 0 → L M = 0) : finrank F (D.map L) ≤ finrank F (D.map R) := by
  have sub : LinearMap.ker (R.domRestrict D) ≤ LinearMap.ker (L.domRestrict D) :=
    fun M hm => LinearMap.mem_ker.mpr (h M.val (LinearMap.mem_ker.mp hm))
  have r := (R.domRestrict D).finrank_range_add_finrank_ker
  have l := (L.domRestrict D).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at r l
  have := finrank_mono sub
  omega

omit [Fintype Y] in
private theorem clip_zero (P : (X → F) →ₗ[F] (Fin q → F)) (Q : (Y → F) →ₗ[F] (Fin q → F))
    (U : (X → F) →ₗ[F] (Fin a → F)) (V : (Y → F) →ₗ[F] (Fin b → F))
    (hu : Refines P U) (hv : Refines Q V) (M : X → Y → F)
    (zero : clipped s t U V M = 0) : sample (cross q s t) (compressPair P Q M) = 0 := by
  have small (i : Fin a) (j : Fin b) (hit : i.val < s ∨ j.val < t) :
      compressPair U V M i j = 0 := by
    rcases hit with h | h
    · have eq : rowOutput (initial a s ⟨i.val,h⟩) (compressPair U V M) = 0 :=
        congrFun (congrArg Prod.fst zero) _
      simp only [initial,dite_eq_left i.isLt] at eq
      exact congrFun eq j
    · have eq : colOutput (initial b t ⟨j.val,h⟩) (compressPair U V M) = 0 :=
        congrFun (congrArg Prod.snd zero) _
      simp only [initial,dite_eq_left j.isLt] at eq
      exact congrFun eq i
  have middle (i : Fin a) (j : Fin q) (hit : i.val < s ∨ j.val < t) :
      compressPair U Q M i j = 0 := by
    rcases hit with h | h
    · exact hv (rowOutput ((LinearMap.proj i).comp U) M) q
        (fun k _ => small i k (.inl h)) j j.isLt
    · exact hv (rowOutput ((LinearMap.proj i).comp U) M) t
        (fun k hk => small i k (.inr hk)) j h
  funext p
  obtain ⟨⟨i,j⟩,hp⟩ := p
  change colOutput (LinearMap.proj j) (compressPair P Q M) i = 0
  rw [colOutput_compressPair]
  have step (w : Fin a) (hit : w.val < s ∨ j.val < t) :
      U (colOutput ((LinearMap.proj j).comp Q) M) w = 0 := by
    rw [← colOutput_compressPair]
    exact middle w j hit
  rcases (Finset.mem_filter.mp hp).2 with h | h
  · exact hu _ s (fun w hw => step w (.inl hw)) i h
  · exact hu _ q (fun w _ => step w (.inr h)) i i.isLt

/-- Both widths are capped independently. One pair works for every space
and all natural budgets, even beyond either physical axis length. -/
theorem clipped_profile {J : Type} [Finite J] (B : Subfield F) [Infinite B]
    (W : J → Submodule F (X → Y → F)) (dim : ∀ j, finrank F (W j) ≤ q) :
    ∃ (U : (X → F) →ₗ[F] (Fin (min q (Fintype.card X)) → F))
      (V : (Y → F) →ₗ[F] (Fin (min q (Fintype.card Y)) → F)),
      (∀ u : X → F, (∀ x, u x ∈ B) → ∀ i, U u i ∈ B) ∧
      (∀ v : Y → F, (∀ y, v y ∈ B) → ∀ i, V v i ∈ B) ∧
      ∀ j s t, IsGreatest {n | ∃ (r : Fin s → Dual F (X → F)) (c : Fin t → Dual F (Y → F)),
        n = finrank F ((W j).map (readings r c))}
        (finrank F ((W j).map (clipped s t U V))) := by
  let I := J × Fin (q+1) × Fin (q+1)
  obtain ⟨P,Q,hP,hQ,maximal⟩ := common_sample_rank B (fun p : I => W p.1)
    (fun p => cross q p.2.1.val p.2.2.val)
  obtain ⟨U,bu,hu⟩ := clip_axis B P hP
  obtain ⟨V,bv,hv⟩ := clip_axis B Q hQ
  refine ⟨U,V,bu,bv,fun j s t => ?_⟩
  have upper (r : Fin s → Dual F (X → F)) (c : Fin t → Dual F (Y → F)) :
      finrank F ((W j).map (readings r c)) ≤ finrank F ((W j).map (clipped s t U V)) := by
    obtain ⟨A,D,h⟩ := rank_witness (W j) (dim j) r c
    have max' := maximal (j,⟨min s q,by omega⟩,⟨min t q,by omega⟩) A D
    have eq : cross q (min s q) (min t q) = cross q s t := by
      ext ⟨i,k⟩
      simp only [cross,Finset.mem_filter,Finset.mem_univ,true_and]
      omega
    dsimp only at max'
    rw [eq] at max'
    exact h.trans (max'.trans (rank_le_of_zero _ _ _ (clip_zero P Q U V hu hv)))
  let r := fun i => (initial _ s i).comp U
  let c := fun i => (initial _ t i).comp V
  refine ⟨⟨r,c,le_antisymm ?_ (upper r c)⟩,?_⟩
  · apply rank_le_of_zero
    intro M h
    apply Prod.ext
    · funext i
      change rowOutput (initial _ s i) (compressPair U V M) = 0
      rw [rowOutput_compressPair]
      exact (congrArg V (congrFun (congrArg Prod.fst h) i)).trans (map_zero V)
    · funext i
      change colOutput (initial _ t i) (compressPair U V M) = 0
      rw [colOutput_compressPair]
      exact (congrArg U (congrFun (congrArg Prod.snd h) i)).trans (map_zero U)
  · rintro _ ⟨u,v,rfl⟩
    exact upper u v

#check clipped_profile
#print axioms clipped_profile
#check clip_axis
#print axioms clip_axis
end SliceCore.Block.JointKernel
