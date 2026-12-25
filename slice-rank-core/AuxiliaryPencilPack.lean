module
public import AuxiliaryPencilFrame
@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList.AuxPencil
open Classical Finset
variable {I K L R Z F D B E N : Type} [Fintype I] [Fintype K] [Field F]
    {X : I → Type} {A C T : Finset I} {c : K → Cut I}
    {G : Layer X A T Z} {i j : I} {p : Z → D} {q : Z → B}
local notation "Pt" => Tuple X

structure Side (G : Layer X A T Z) (i j : I) (p : Z → D) (q : Z → B) where
  first : i ∈ T \ A
  second : j ∈ T \ A
  ne : j ≠ i
  dp : ∀ x y, x i = y i → p (G.get x) = p (G.get y)
  dq : ∀ x y, x j = y j → q (G.get x) = q (G.get y)
  rep : B → Z
  right : ∀ b, q (rep b) = b
  agree : ∀ z x k, k ≠ i → G.put z x k = G.put (rep (q z)) x k

variable (P : Frame X A C c L R F) (S : Side G i j p q)
    [Fintype L] [Fintype E] (e : E ↪ N × R) (d : E → L → D → F)

def Side.cut (S : Side G i j p q) (h : C ⊆ A) : Cut I :=
  ⟨insert i C,insert_nonempty _ _,j,fun hj => (mem_insert.mp hj).elim S.ne
    (fun u => (mem_sdiff.mp S.second).2 (h u))⟩

omit [Fintype I] in
theorem Side.early (S : Side G i j p q) (h : C ⊆ A) : (S.cut h).fixed ⊆ T :=
  insert_subset (mem_sdiff.mp S.first).1 (h.trans G.sub)

include S in
omit [Field F] in
theorem Side.free_read (h : C ⊆ A) (u : Pt → F) (du : Dep (S.cut h).rest u) (z : Z) :
    Dep (univ \ C) (fun x => u (G.put z x)) := by
  intro x y hx
  apply du
  intro k hk
  have hs := (mem_sdiff.mp hk).2
  change k ∉ insert i C at hs
  exact G.localPut z x y k (hx k (mem_sdiff.mpr ⟨mem_univ _,fun m => hs (mem_insert_of_mem m)⟩))

def pack (n : N) : Pt → F := fun x =>
  ∑ t, if (e t).1 = n then ∑ l, d t l (p (G.get x)) * P.v l (e t).2 x else 0

include S in
theorem pack_fixed (n : N) : Dep (S.cut P.sub).fixed (pack (G := G) (p := p) P e d n) := by
  intro x y h
  have eq := S.dp x y (h i (mem_insert_self _ _))
  unfold pack
  rw [eq]
  refine sum_congr rfl fun t _ => ?_
  split
  · exact sum_congr rfl fun l _ => congrArg (_ * ·) (P.dv l _ x y
      (fun k hk => h k (mem_insert_of_mem hk)))
  · rfl

include S in
theorem pack_value (n : N) (u : Pt → F) (hu : Dep (S.cut P.sub).rest u) (l : L) (z : Z) :
    project P G (fun x => pack (G := G) (p := p) P e d n x * u x) l z =
      ∑ t, if (e t).1 = n then d t l (p z) * u (G.put z (P.s (e t).2)) else 0 := by
  let term (t : E) (k : L) (x : Pt) := P.v k (e t).2 x * u (G.put z x)
  rw [project_apply]
  have expand : (fun x => pack (G := G) (p := p) P e d n (G.put z x) * u (G.put z x)) =
      ∑ t, if (e t).1 = n then ∑ k, d t k (p z) • term t k else 0 := by
    funext x
    simp only [pack,G.cell,sum_mul,Finset.sum_apply,ite_apply,Pi.zero_apply,ite_mul,zero_mul]
    refine sum_congr rfl fun t _ => ?_
    split
    · refine sum_congr rfl fun k _ => ?_
      rw [P.dv k _ _ x (fun a ha => G.old z x a (P.sub ha)),mul_assoc]; rfl
    · rfl
  rw [expand,map_sum]
  refine sum_congr rfl fun t _ => ?_
  split
  · simp [map_sum,term,P.read _ _ _ _ (Side.free_read S P.sub u hu z),mul_ite]
  · exact map_zero _

include S in
theorem pack_kill [Fintype B] (χ : (L → Z → F) →ₗ[F] F)
    (zero : ∀ t b, χ (spread p q (d t) b) = 0)
    (n : N) (u : Pt → F) (hu : Dep (S.cut P.sub).rest u) :
    χ (project P G (fun x => pack (G := G) (p := p) P e d n x * u x)) = 0 := by
  have expand : project P G (fun x => pack (G := G) (p := p) P e d n x * u x) =
      ∑ t, if (e t).1 = n then ∑ b, u (G.put (S.rep b) (P.s (e t).2)) • spread p q (d t) b else 0 := by
    funext l z
    rw [pack_value P S e d n u hu]
    simp only [Finset.sum_apply,ite_apply,Pi.zero_apply,Pi.smul_apply,smul_eq_mul,spread,mul_ite,mul_zero,
      Fintype.sum_ite_eq]
    refine sum_congr rfl fun t _ => ?_
    split
    · rw [mul_comm]
      exact congrArg (· * _) (hu _ _ fun k hk => S.agree z _ k
        (fun eq => (mem_sdiff.mp hk).2 (mem_insert.mpr (.inl eq))))
    · rfl
  rw [expand,map_sum]
  apply sum_eq_zero
  intro t _; split <;> simp [map_sum,zero]

include S in
theorem pack_mem (t : E) (b : B) :
    ∃ u : Pt → F, Dep (S.cut P.sub).rest u ∧
      Dep T (fun x => pack (G := G) (p := p) P e d (e t).1 x * u x) ∧
      project P G (fun x => pack (G := G) (p := p) P e d (e t).1 x * u x) = spread p q (d t) b := by
  let u (x : Pt) := if q (G.get x) = b then P.w (e t).2 x else 0
  have dep (U : Finset I) (hj : j ∈ U) (hc : A \ C ⊆ U) : Dep U u := by
    intro x y h
    simp only [u,S.dq x y (h j hj),P.dw _ x y (fun k hk => h k (hc hk))]
  have du : Dep (S.cut P.sub).rest u := by
    apply dep
    · exact mem_sdiff.mpr ⟨mem_univ _,fun hj => (mem_insert.mp hj).elim S.ne
        (fun h => (mem_sdiff.mp S.second).2 (P.sub h))⟩
    · intro k hk
      exact mem_sdiff.mpr ⟨mem_univ _,fun he => (mem_insert.mp he).elim
        (fun eq => (mem_sdiff.mp S.first).2 (eq ▸ (mem_sdiff.mp hk).1)) (mem_sdiff.mp hk).2⟩
  refine ⟨u,du,fun x y h => congrArg₂ (· * ·) (pack_fixed P S e d _ x y
      (fun k hk => h k (S.early P.sub hk))) (dep T (mem_sdiff.mp S.second).1
      (sdiff_subset.trans G.sub) x y h),?_⟩
  funext l z
  rw [pack_value P S e d _ u du,sum_eq_single t]
  · have eq := P.dw (e t).2 _ (P.s (e t).2) (fun k hk => G.old z _ k (mem_sdiff.mp hk).1)
    simp [u,G.cell,eq,P.dual,spread,mul_ite]
  · intro t' _ ne
    have eq := P.dw (e t).2 _ (P.s (e t').2) (fun k hk => G.old z _ k (mem_sdiff.mp hk).1)
    split
    · rename_i same
      have diff : (e t).2 ≠ (e t').2 := fun h => ne (e.injective (Prod.ext same h.symm))
      simp [u,G.cell,eq,P.dual,diff]
    · rfl
  · simp

#check pack_kill
#print axioms pack_kill
#check pack_mem
#print axioms pack_mem
end SliceCore.Block.Joint.TwoList.AuxPencil
