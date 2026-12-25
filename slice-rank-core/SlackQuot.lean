module

public import JointRestoreAxis
import all JointRestoreAxis

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint
open Classical Module Finset

variable {m n q t : ℕ} {K J : Type} [Field K]

-- Use the same difference and update as `System.depends` and `singletonVector`.
local instance : DecidableEq (Fin m) := fun _ _ => Classical.propDecidable _

def singleSpan (G : System (univ : Finset (Fin m)) (Fin n) K t) (a : Fin m) :=
  Submodule.span K (Set.range (singletonVector G a))

def pairVector (G : System (univ : Finset (Fin m)) (Fin n) K t)
    (a b : Fin m) (j : Fin t) (x y : Fin n) :=
  if univ \ G.D j = {a,b} then G.g j (Function.update (fun _ => x) b y) else 0

def pairSpan (G : System (univ : Finset (Fin m)) (Fin n) K t) (a b : Fin m) :=
  Submodule.span K (Set.range (pairVector G a b))

theorem pairVector_at (G : System (univ : Finset (Fin m)) (Fin n) K t)
    (a b : Fin m) (hab : a ≠ b) (j : Fin t) (h : univ \ G.D j = {a,b})
    (x : Positions m n) : pairVector G a b j (x a) (x b) = G.g j x := by
  rw [pairVector,ite_eq_left h]
  apply G.depends j
  intro c hc
  rw [h,mem_insert,mem_singleton] at hc
  rcases hc with rfl|rfl
  · exact Function.update_of_ne hab _ _
  · exact Function.update_self _ _ _

open JointKernel

/-- Acting on a pair in the reverse order still gives the same compression:
the two coordinate functionals commute. -/
private theorem step_pair (L : Fin m → Module.End K (Fin n → K))
    (S : Finset (Fin m)) (c : Fin m) (hc : c ∉ S)
    (a b : Fin m) (hab : a ≠ b) (M : Fin n → Fin n → K) :
    along c (L c) {a,b} (fun x => compressPair
      (if a ∈ S then L a else LinearMap.id) (if b ∈ S then L b else LinearMap.id)
      M (x a) (x b)) =
    fun x => compressPair
      (if a ∈ insert c S then L a else LinearMap.id)
      (if b ∈ insert c S then L b else LinearMap.id) M (x a) (x b) := by
  funext x
  by_cases ha : a = c
  · subst c
    rw [along_eq _ _ (mem_insert_self _ _)]
    simp only [mem_insert, hc, hab.symm, false_or, true_or, ite_true, ite_false,
      Function.update_self, Function.update_of_ne hab.symm]
    exact congrFun (rowOutput_compressPair LinearMap.id
      (if b ∈ S then L b else LinearMap.id) ((LinearMap.proj (x a)).comp (L a)) M) (x b)
  by_cases hb : b = c
  · subst c
    rw [along_eq _ _ (mem_insert_of_mem (mem_singleton_self _))]
    simp only [mem_insert, hc, hab, false_or, true_or, ite_true, ite_false,
      Function.update_self, Function.update_of_ne hab]
    rfl
  simp [along, ha, hb, Ne.symm ha, Ne.symm hb]

/-- Keep the two-axis actions throughout the construction, including when
one of the two axes has not yet been processed. -/
private theorem combine_pairs (G : Sys m n K t) (L : Fin m → Module.End K (Fin n → K))
    (err : ∀ a u, u - L a u ∈ singles G a) (kill : ∀ a u, u ∈ singles G a → L a u = 0)
    (S : Finset (Fin m)) :
    ∃ P : Sketch (univ : Finset (Fin m)) (Fin n) K,
      (∀ T, T - P.act univ T ∈ G.space) ∧ (P.image G).space ≤ G.space ∧
      (∀ u, P.act univ (pureTable u) = pureTable (fun a => if a ∈ S then L a (u a) else u a)) ∧
      (∀ j a, univ \ G.D j = {a} → (P.image G).g j = if a ∈ S then 0 else G.g j) ∧
      ∀ a b, a ≠ b → ∀ M : Fin n → Fin n → K,
        P.act {a,b} (fun x => M (x a) (x b)) =
        fun x => compressPair (if a ∈ S then L a else LinearMap.id)
          (if b ∈ S then L b else LinearMap.id) M (x a) (x b) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨Sketch.ident,?_,le_rfl,?_,?_,?_⟩
    · intro T; simp [Sketch.ident]
    · intro u; simp [Sketch.ident]
    · intro j a _; simp [Sketch.image,Sketch.ident]
    · intro a b _ M
      simp only [notMem_empty, ite_false]
      rfl
  | @insert a S ha ih =>
    obtain ⟨P,old,sub,pure,single,pair⟩ := ih
    let Q := oneAxis a (L a)
    refine ⟨P.chain Q,fun T => ?_,along_sub G (P.image G) sub a _ (err a),fun u => ?_,?_,?_⟩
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
    · intro b c h M
      change along a (L a) {b,c} (P.act {b,c} _) = _
      rw [pair b c h M]
      exact step_pair L S a ha b c h M

private theorem image_pairSpan (G : Sys m n K t)
    (P : Sketch (univ : Finset (Fin m)) (Fin n) K)
    (a b : Fin m) (hab : a ≠ b) (L R : Module.End K (Fin n → K))
    (pair : ∀ M : Fin n → Fin n → K, P.act {a,b} (fun x => M (x a) (x b)) =
      fun x => compressPair L R M (x a) (x b)) :
    pairSpan (P.image G) a b = (pairSpan G a b).map (compressPair L R) := by
  have vec : pairVector (P.image G) a b = compressPair L R ∘ pairVector G a b := by
    funext i
    by_cases h : univ \ G.D i = {a,b}
    · have repr : G.g i = fun x => pairVector G a b i (x a) (x b) :=
        funext fun x => (pairVector_at G a b hab i h x).symm
      have eq : (P.image G).g i =
          fun x => compressPair L R (pairVector G a b i) (x a) (x b) := by
        change P.act (univ \ G.D i) (G.g i) = _
        rw [h,repr,pair]
      funext x y
      rw [pairVector,ite_eq_left (show univ \ (P.image G).D i = {a,b} from h),eq]
      simp only [Function.update_of_ne hab,Function.update_self,Function.comp_apply]
    · have z : pairVector G a b i = 0 := by funext x y; simp [pairVector,h]
      rw [Function.comp_apply,z,map_zero]
      funext x y
      simp [pairVector,Sketch.image,h]
  rw [pairSpan,pairSpan,vec,Set.range_comp,Submodule.map_span]

/-- Changing the allowed multipliers only for zero generators does not
change the generated space or any of the pair spaces. -/
private theorem clean_pairs (hm : 2 ≤ m) (G : Sys m n K t)
    (zero : ∀ j, ¬ ((G.D j).card + 2 ≤ m) → G.g j = 0) :
    ∃ H : Sys m n K t, (∀ j, (H.D j).card + 2 ≤ m) ∧ H.space = G.space ∧
      ∀ a b, pairSpan H a b = pairSpan G a b := by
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
  refine ⟨H,fun j => ?_,le_antisymm ?_ ?_,fun a b => ?_⟩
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
    · simp [H,zero j hj]
  · have eq : pairVector H a b = pairVector G a b := by
      funext j x y
      by_cases hj : (G.D j).card + 2 ≤ m
      · simp [pairVector,H,hj]
      · simp [pairVector,H,zero j hj]
    rw [pairSpan,pairSpan,eq]

/-- Common singleton readings with their exact quotient kernels and the
induced two-axis quotient on every supplied pair span. -/
theorem quotient_axes_pairs [Finite J] {r : J → ℕ} (B : Subfield K) [Infinite B]
    (hm : 3 ≤ m) (G : ∀ j, System (univ : Finset (Fin m)) (Fin n) K (r j))
    (size : ∀ j, r j < q) (T : J → Table (Fin m) (Fin n) K) (bad : ∀ j, T j ∉ (G j).space) :
    ∃ (R : (Fin n → K) →ₗ[K] (Fin q → K))
      (L : J → Fin m → (Fin q → K) →ₗ[K] (Fin n → K))
      (P : J → Sketch (univ : Finset (Fin m)) (Fin n) K)
      (H : ∀ j, System (univ : Finset (Fin m)) (Fin n) K (r j))
      (A : J → Fin m → Module.End K (Fin n → K)),
      (∀ u : Fin n → K, (∀ x, u x ∈ B) → ∀ i, R u i ∈ B) ∧
      (∀ j u, (P j).act univ (pureTable u) =
        pureTable (fun a => u a - L j a (R (u a)))) ∧
      (∀ j i, ((H j).D i).card + 2 ≤ m) ∧
      (∀ j, (P j).act univ (T j) ∉ (H j).space) ∧
      (∀ j v, v ∈ (G j).space → (P j).act univ v ∈ (H j).space) ∧
      (∀ j a, A j a = LinearMap.id - (L j a).comp R) ∧
      (∀ j a, LinearMap.ker (A j a) = singleSpan (G j) a) ∧
      (∀ j a, singleSpan (G j) a = ⊥ → A j a = LinearMap.id) ∧
      ∀ j a b, a ≠ b → pairSpan (H j) a b =
        (pairSpan (G j) a b).map (compressPair (A j a) (A j b)) := by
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
  choose P old sub pure single pair using fun j => combine_pairs (G j) (A j) (err j) (kill j) univ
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
  choose H fixed eq spans using fun j => clean_pairs (by omega : 2 ≤ m) _ (zero j)
  refine ⟨R,fun j a => L (j,a),P,H,A,base,?_,fixed,?_,?_,fun _ _ => rfl,?_,?_,?_⟩
  · intro j u
    simpa only [mem_univ,ite_true,A,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply]
      using pure j u
  · intro j h
    rw [eq] at h
    exact bad j (((G j).space.sub_mem_iff_left (sub j h)).mp (old j _))
  · intro j v hv
    rw [eq]
    exact (P j).map_mem _ hv
  · intro j a
    ext u
    rw [LinearMap.mem_ker]
    refine ⟨fun h => ?_,kill j a u⟩
    have hu := err j a u
    rw [h,sub_zero] at hu
    exact hu
  · intro j a bot
    apply LinearMap.ext
    intro u
    have hu : u - A j a u ∈ singleSpan (G j) a := err j a u
    rw [bot, Submodule.mem_bot, sub_eq_zero] at hu
    exact hu.symm
  · intro j a b h
    rw [spans]
    apply image_pairSpan _ _ a b h
    simpa only [mem_univ,ite_true] using pair j a b h

#check pairVector_at
#print axioms pairVector_at
#check quotient_axes_pairs
#print axioms quotient_axes_pairs
#check singletonVector
#print axioms singletonVector
#check singleSpan
#print axioms singleSpan
#check pairVector
#print axioms pairVector
#check pairSpan
#print axioms pairSpan
end SliceCore.Block.Joint
