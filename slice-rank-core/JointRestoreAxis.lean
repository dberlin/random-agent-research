module

public import JointCommon
public import JointRectangle
public import AxisSketch

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint
open Classical Module Finset

variable {m n q t : ℕ} {K J : Type} [Field K]

/-- Common linear readings injective on every member of a finite list of
small subspaces. The one-column case of the rectangular profile suffices. -/
private theorem common_readings [Finite J] (B : Subfield K) [Infinite B]
    (W : J → Submodule K (Fin n → K)) (dim : ∀ j, finrank K (W j) ≤ q) :
    ∃ R : (Fin n → K) →ₗ[K] (Fin q → K),
      (∀ u : Fin n → K, (∀ x, u x ∈ B) → ∀ i, R u i ∈ B) ∧
      ∀ j, Set.InjOn R (W j) := by
  let E : (Fin n → K) →ₗ[K] (Fin n → Unit → K) := LinearMap.pi fun i =>
    LinearMap.pi fun _ => LinearMap.proj i
  let U j := (W j).map E
  have test (j) : ∃ (r : Fin 0 → Dual K (Fin n → K)) (c : Fin 1 → Dual K (Unit → K)),
      JointKernel.Detects (U j) r c := by
    refine ⟨0,fun _ => LinearMap.proj (),fun A _ _ hc => ?_⟩
    funext x y
    exact congrFun (hc 0) x
  obtain ⟨R,Q,hR,_,sep⟩ := JointKernel.common_rectangle B U _ _
    (fun j => (Submodule.finrank_map_le _ _).trans (dim j)) test
  refine ⟨R,hR,fun j u hu v hv eq => ?_⟩
  have same : E u = E v := by
    apply (sep j).1 (Submodule.mem_map_of_mem hu) (Submodule.mem_map_of_mem hv)
    funext i
    apply congrArg Q
    funext y
    exact congrFun eq i
  exact funext fun x => congrFun (congrFun same x) ()

-- Match the classical difference used in `System.depends` and `Sketch.split`.
local instance : DecidableEq (Fin m) := fun _ _ => Classical.propDecidable _

private abbrev Sys (m n : ℕ) (K : Type) [Field K] (t : ℕ) :=
  System (univ : Finset (Fin m)) (Fin n) K t

def singletonVector (G : System (univ : Finset (Fin m)) (Fin n) K t)
    (a : Fin m) (j : Fin t) (v : Fin n) :=
  if univ \ G.D j = {a} then G.g j (fun _ => v) else 0

private def singles (G : Sys m n K t) (a : Fin m) :=
  Submodule.span K (Set.range (singletonVector G a))

private theorem singles_dim (G : Sys m n K t) (a : Fin m) : finrank K (singles G a) ≤ t := by
  refine (finrank_span_le_card _).trans ?_
  rw [Set.toFinset_card]
  exact (Fintype.card_range_le _).trans (Fintype.card_fin t).le

private theorem single_at (G : Sys m n K t) (a : Fin m) (j : Fin t)
    (h : univ \ G.D j = {a}) (x : Positions m n) : singletonVector G a j (x a) = G.g j x := by
  rw [singletonVector,ite_eq_left h]
  apply G.depends j
  intro b hb
  rw [h,mem_singleton] at hb
  rw [hb]

/-- All fibers may choose their coefficients independently, but the resulting
multipliers must still be independent of the singleton axis. -/
private theorem fiber_mem (G : Sys m n K t) (a : Fin m) (T : Table (Fin m) (Fin n) K)
    (h : ∀ x, (fun v => T (Function.update x a v)) ∈ singles G a) : T ∈ G.space := by
  by_cases hn : Nonempty (Fin n)
  · let o := Classical.choice hn
    choose c eq using fun x => (Submodule.mem_span_range_iff_exists_fun K).mp (h x)
    let u (j : Fin t) (x : Positions m n) :=
      if univ \ G.D j = {a} then c (Function.update x a o) j else 0
    refine (G.mem T).mpr ⟨u,fun j x y agree => ?_,?_⟩
    · by_cases hj : univ \ G.D j = {a}
      · have e : Function.update x a o = Function.update y a o := by
          funext b
          by_cases hb : b = a
          · subst b; simp
          have mem : b ∈ G.D j := by
            by_contra no
            have : b ∈ univ \ G.D j := mem_sdiff.mpr ⟨mem_univ _,no⟩
            rw [hj,mem_singleton] at this
            contradiction
          simp [hb,agree b mem]
        simp only [u,e]
      · simp [u,hj]
    · funext x
      have e := congrFun (eq (Function.update x a o)) (x a)
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.update_idem,Function.update_eq_self] at e
      rw [← e,Finset.sum_apply]
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : univ \ G.D j = {a}
      · rw [single_at G a j hj,Pi.mul_apply,show u j x = c (Function.update x a o) j from ite_eq_left hj,
          mul_comm]
      · simp [u,singletonVector,hj]
  · rw [show T = 0 from funext fun x => (hn ⟨x a⟩).elim]
    exact G.space.zero_mem

private def along (a : Fin m) (L : Module.End K (Fin n → K)) (D : Finset (Fin m)) :
    Module.End K (Table (Fin m) (Fin n) K) :=
  if a ∈ D then LinearMap.pi fun x => (LinearMap.proj (x a)).comp
    (L.comp (LinearMap.funLeft K K (Function.update x a))) else LinearMap.id

private theorem along_eq (a : Fin m) (L : Module.End K (Fin n → K)) {D : Finset (Fin m)}
    (ha : a ∈ D) (T : Table (Fin m) (Fin n) K) (x : Positions m n) :
    along a L D T x = L (fun v => T (Function.update x a v)) (x a) := by
  rw [along,ite_eq_left ha]; rfl

private def oneAxis (a : Fin m) (L : Module.End K (Fin n → K)) :
    Sketch (univ : Finset (Fin m)) (Fin n) K where
  act := along a L
  localize := by
    intro D _ f hf x y h
    by_cases ha : a ∈ D
    · rw [along_eq a L ha,along_eq a L ha,h a ha]
      apply congrArg (fun u => L u (y a))
      funext v
      apply hf
      intro b hb
      by_cases e : b = a
      · subst b; simp
      simp [e,h b hb]
    · simpa [along,ha] using hf x y h
  split := by
    intro D _ f g hf hg
    funext x
    rw [along_eq a L (mem_univ _), Pi.mul_apply]
    by_cases ha : a ∈ D
    · have eq : (fun v => (f*g) (Function.update x a v)) =
          f x • (fun v => g (Function.update x a v)) := by
        funext v
        rw [Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
        exact congrArg (· * _) (hf _ _ fun b hb => Function.update_of_ne
          (show b ≠ a from fun h => (mem_sdiff.mp hb).2 (h.symm ▸ ha)) _ _)
      rw [eq,map_smul,Pi.smul_apply,smul_eq_mul,along_eq a L ha]
      simp [along,ha]
    · have eq : (fun v => (f*g) (Function.update x a v)) =
          g x • (fun v => f (Function.update x a v)) := by
        funext v
        rw [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,mul_comm (g x)]
        exact congrArg (_ * ·) (hg _ _ fun b hb => Function.update_of_ne
          (show b ≠ a from fun h => ha (h ▸ hb)) _ _)
      rw [eq,map_smul,Pi.smul_apply,smul_eq_mul,along_eq a L (mem_sdiff.mpr ⟨mem_univ _,ha⟩)]
      simp [along,ha,mul_comm]

private theorem along_error (G : Sys m n K t) (a : Fin m) (L : Module.End K (Fin n → K))
    (err : ∀ u, u - L u ∈ singles G a) (T : Table (Fin m) (Fin n) K) :
    T - (oneAxis a L).act univ T ∈ G.space := by
  apply fiber_mem G a
  intro x
  convert err (fun v => T (Function.update x a v)) using 1
  funext v
  change T _ - along a L univ T _ = _
  rw [along_eq a L (mem_univ _)]
  simp only [Function.update_idem,Function.update_self,Pi.sub_apply]

private theorem along_sub (G H : Sys m n K t) (sub : H.space ≤ G.space)
    (a : Fin m) (L : Module.End K (Fin n → K)) (err : ∀ u, u - L u ∈ singles G a) :
    ((oneAxis a L).image H).space ≤ G.space := by
  intro T hT
  obtain ⟨u,hu,rfl⟩ := (((oneAxis a L).image H).mem T).mp hT
  apply G.space.sum_mem
  intro j _
  have h := sub (H.term j (u j) (hu j))
  change (oneAxis a L).act (univ \ H.D j) (H.g j) * u j ∈ G.space
  by_cases ha : a ∈ H.D j
  · simpa [oneAxis,along,ha] using h
  have e := along_error G a L err (H.g j * u j)
  rw [(oneAxis a L).split (H.sub j) (H.depends j) (hu j)] at e
  have eq : (oneAxis a L).act (H.D j) (u j) = u j := by simp [oneAxis,along,ha]
  rw [eq] at e
  exact (G.space.sub_mem_iff_right h).mp e

def pureTable (u : Fin m → Fin n → K) : Table (Fin m) (Fin n) K :=
  fun x => ∏ a, u a (x a)

private theorem along_pure (a : Fin m) (L : Module.End K (Fin n → K))
    (u : Fin m → Fin n → K) :
    (oneAxis a L).act univ (pureTable u) = pureTable (Function.update u a (L (u a))) := by
  funext x
  let c := ∏ b ∈ univ.erase a, u b (x b)
  have eq : (fun v => pureTable u (Function.update x a v)) = c • u a := by
    funext v
    unfold pureTable
    rw [← prod_erase_mul _ _ (mem_univ a),Function.update_self,Pi.smul_apply,smul_eq_mul]
    exact congrArg (· * u a v) (prod_congr rfl fun b hb => by rw [Function.update_of_ne
      (mem_erase.mp hb).1])
  change along a L univ (pureTable u) x = ∏ b, Function.update u a (L (u a)) b (x b)
  rw [along_eq a L (mem_univ _),eq,map_smul,Pi.smul_apply,smul_eq_mul,
    ← prod_erase_mul _ _ (mem_univ a),Function.update_self]
  exact congrArg (· * L (u a) (x a)) (prod_congr rfl fun b hb => by rw [Function.update_of_ne
    (mem_erase.mp hb).1])

private theorem combine_axes (G : Sys m n K t) (L : Fin m → Module.End K (Fin n → K))
    (err : ∀ a u, u - L a u ∈ singles G a) (kill : ∀ a u, u ∈ singles G a → L a u = 0)
    (S : Finset (Fin m)) :
    ∃ P : Sketch (univ : Finset (Fin m)) (Fin n) K,
      (∀ T, T - P.act univ T ∈ G.space) ∧ (P.image G).space ≤ G.space ∧
      (∀ u, P.act univ (pureTable u) = pureTable (fun a => if a ∈ S then L a (u a) else u a)) ∧
      ∀ j a, univ \ G.D j = {a} → (P.image G).g j = if a ∈ S then 0 else G.g j := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨Sketch.ident,?_,le_rfl,?_,?_⟩
    · intro T; simp [Sketch.ident]
    · intro u; simp [Sketch.ident]
    · intro j a _; simp [Sketch.image,Sketch.ident]
  | @insert a S ha ih =>
    obtain ⟨P,old,sub,pure,single⟩ := ih
    let Q := oneAxis a (L a)
    refine ⟨P.chain Q,fun T => ?_,along_sub G (P.image G) sub a _ (err a),fun u => ?_,?_⟩
    · exact sub_add_sub_cancel T (P.act univ T) (Q.act univ (P.act univ T)) ▸
        G.space.add_mem (old T) (along_error G a _ (err a) (P.act univ T))
    · change Q.act univ (P.act univ (pureTable u)) = _
      rw [pure,along_pure]
      apply congrArg pureTable
      funext b
      by_cases h : b = a
      · subst b; simp [ha]
      · simp [h]
    · intro j b hb
      change along a (L a) (univ \ G.D j) ((P.image G).g j) = _
      rw [single j b hb,hb]
      by_cases h : b = a
      · subst b
        rw [ite_eq_right ha,ite_eq_left (mem_insert_self _ _)]
        funext x
        rw [along_eq a _ (mem_singleton_self _)]
        have eq : (fun v => G.g j (Function.update x a v)) = singletonVector G a j := by
          funext v
          simpa only [Function.update_self] using (single_at G a j hb (Function.update x a v)).symm
        rw [eq,kill a _ (Submodule.subset_span (Set.mem_range_self _))]
        rfl
      · simp [along,h,Ne.symm h]

private theorem clean_system (hm : 2 ≤ m) (G : Sys m n K t)
    (zero : ∀ j, ¬ ((G.D j).card + 2 ≤ m) → G.g j = 0) :
    ∃ H : Sys m n K t, (∀ j, (H.D j).card + 2 ≤ m) ∧ H.space = G.space := by
  let H : Sys m n K t := {
    D := fun j => if (G.D j).card + 2 ≤ m then G.D j else ∅
    sub := fun _ => subset_univ _
    g := G.g
    depends := by
      intro j
      split
      · exact G.depends j
      · rename_i h
        rw [zero j h]
        exact fun _ _ _ => rfl }
  refine ⟨H,fun j => ?_,le_antisymm ?_ ?_⟩
  · simp only [H]
    split <;> simp_all only [card_empty,zero_add]
  · intro T hT
    obtain ⟨u,hu,rfl⟩ := (H.mem T).mp hT
    apply G.space.sum_mem
    intro j _
    change G.g j * u j ∈ G.space
    by_cases hj : (G.D j).card + 2 ≤ m
    · exact G.term j _ (by simpa [H,hj] using hu j)
    · simp [zero j hj]
  · intro T hT
    obtain ⟨u,hu,rfl⟩ := (G.mem T).mp hT
    apply H.space.sum_mem
    intro j _
    by_cases hj : (G.D j).card + 2 ≤ m
    · exact H.term j _ (by simpa [H,hj] using hu j)
    · simp [zero j hj]

private theorem constant_zero (G : Sys m n K t) (T : Table (Fin m) (Fin n) K)
    (bad : T ∉ G.space) (j : Fin t) (hj : univ \ G.D j = ∅) : G.g j = 0 := by
  funext x
  by_contra ne
  apply bad
  have dep : On (G.D j) T := by
    intro y z h
    apply congrArg T
    funext a
    apply h
    by_contra no
    have mem : a ∈ univ \ G.D j := mem_sdiff.mpr ⟨mem_univ _,no⟩
    rw [hj] at mem
    exact notMem_empty _ mem
  have rep := G.term j (fun z => T z / G.g j x) fun y z h => congrArg (· / G.g j x) (dep y z h)
  convert rep using 1
  funext y
  rw [Pi.mul_apply,G.depends j y x (by simp [hj]),mul_div_cancel₀ _ ne]

/-- Read each singleton span using the same `q` rows. Each system reconstructs
its own singleton part linearly. The residual lives on the original alphabet;
zero generators pad the system without increasing its size. -/
theorem quotient_axes [Finite J] {r : J → ℕ} (B : Subfield K) [Infinite B]
    (hm : 2 ≤ m) (G : ∀ j, System (univ : Finset (Fin m)) (Fin n) K (r j))
    (size : ∀ j, r j < q) (T : J → Table (Fin m) (Fin n) K) (bad : ∀ j, T j ∉ (G j).space) :
    ∃ (R : (Fin n → K) →ₗ[K] (Fin q → K))
      (L : J → Fin m → (Fin q → K) →ₗ[K] (Fin n → K))
      (P : J → Sketch (univ : Finset (Fin m)) (Fin n) K)
      (H : ∀ j, System (univ : Finset (Fin m)) (Fin n) K (r j)),
      (∀ u : Fin n → K, (∀ x, u x ∈ B) → ∀ i, R u i ∈ B) ∧
      (∀ j u, (P j).act univ (pureTable u) =
        pureTable (fun a => u a - L j a (R (u a)))) ∧
      (∀ j i, ((H j).D i).card + 2 ≤ m) ∧
      (∀ j, (P j).act univ (T j) ∉ (H j).space) ∧
      ∀ j v, v ∈ (G j).space → (P j).act univ v ∈ (H j).space := by
  let W (p : J × Fin m) := singles (G p.1) p.2
  obtain ⟨R,base,inj⟩ := common_readings B W (fun p => (singles_dim _ _).trans (size p.1).le)
  have split (p : J × Fin m) : ∃ L : (Fin q → K) →ₗ[K] (Fin n → K),
      (∀ v, L v ∈ W p) ∧ ∀ u ∈ W p, L (R u) = u := by
    have mono : Function.Injective (R.domRestrict (W p)) := fun u v h =>
      Subtype.ext (inj p u.property v.property h)
    obtain ⟨d,e⟩ := (R.domRestrict (W p)).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr mono)
    refine ⟨(W p).subtype.comp d,fun v => (d v).property,fun u hu => ?_⟩
    exact congrArg Subtype.val (DFunLike.congr_fun e (⟨u,hu⟩ : W p))
  choose L mem recover using split
  let A (j : J) (a : Fin m) : Module.End K (Fin n → K) := LinearMap.id - (L (j,a)).comp R
  have err (j a u) : u - A j a u ∈ singles (G j) a := by
    rw [show u - A j a u = L (j,a) (R u) from sub_sub_cancel _ _]
    exact mem (j,a) _
  have kill (j a u) (h : u ∈ singles (G j) a) : A j a u = 0 := sub_eq_zero.mpr (recover _ u h).symm
  choose P old sub pure single using fun j => combine_axes (G j) (A j) (err j) (kill j) univ
  have zero (j i) (h : ¬ ((((P j).image (G j)).D i).card + 2 ≤ m)) :
      ((P j).image (G j)).g i = 0 := by
    change ¬ (((G j).D i).card + 2 ≤ m) at h
    have card : (univ \ (G j).D i).card ≤ 1 := by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]; omega
    rcases Nat.eq_zero_or_pos (univ \ (G j).D i).card with c|c
    · have z := constant_zero _ _ (bad j) i (card_eq_zero.mp c)
      simp [Sketch.image,z]
    · obtain ⟨a,ha⟩ := card_eq_one.mp (le_antisymm card c)
      rw [single j i a ha,ite_eq_left (mem_univ _)]
  choose H fixed eq using fun j => clean_system hm _ (zero j)
  refine ⟨R,fun j a => L (j,a),P,H,base,?_,fixed,?_,?_⟩
  · intro j u
    simpa only [mem_univ,ite_true,A,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply]
      using pure j u
  · intro j h
    rw [eq] at h
    exact bad j (((G j).space.sub_mem_iff_left (sub j h)).mp (old j _))
  · intro j v hv
    rw [eq]
    exact (P j).map_mem _ hv

#check pureTable
#print axioms pureTable
#check quotient_axes
#print axioms quotient_axes
end SliceCore.Block.Joint
