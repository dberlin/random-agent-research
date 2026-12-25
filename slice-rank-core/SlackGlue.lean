module

public import SlackPatch
public import SlackQuot

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular.Slack
open Classical Finset Joint JointKernel

variable {n m N t : ℕ} {K : Type} [Field K]

def axisMap (x : Parameters n N → K) (p : Fin n) : Module.End K (Fin N → K) where
  toFun v i := ∑ k, x (p,i,k) * v k
  map_add' _ _ := by funext i; simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' _ _ := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum, mul_left_comm]

theorem axisMap_single (x : Parameters n N → K) (p : Fin n) (i k : Fin N) :
    axisMap x p (Pi.single k 1) i = x (p,i,k) := by
  simp [axisMap,Pi.single_apply]

private theorem change_pure (x : Parameters n N → K) (u : Fin n → Fin N → K) (y : Positions n N) :
    axisChange x (pureTable u) y = ∏ i, axisMap x i (u i) (y i) := by
  change _ = ∏ i, ∑ k, x (i,y i,k) * u i k
  rw [Fintype.prod_sum]
  simp only [prod_mul_distrib]
  rfl

private theorem axis_onto (x : Parameters n N → K) (inj : Function.Injective (axisChange x))
    (p : Fin n) : Function.Surjective (axisMap x p) := by
  apply LinearMap.injective_iff_surjective.mp
  apply LinearMap.ker_eq_bot.mp
  refine eq_bot_iff.mpr fun v hv => ?_
  let u (i : Fin n) := if i = p then v else (1 : Fin N → K)
  have zero : pureTable u = 0 := by
    apply inj
    rw [map_zero]
    funext y
    rw [change_pure]
    apply prod_eq_zero (mem_univ p)
    simp [u,LinearMap.mem_ker.mp hv]
  change v = 0
  funext k
  simpa [pureTable,u,ite_apply] using congrFun zero (fun _ => k)

private def rest (p r : Fin n) (u : Fin n → Fin N → K) (y : Positions n N) :=
  ∏ i ∈ (univ.erase p).erase r, u i (y i)

private theorem split_prod (p r : Fin n) (ne : p ≠ r) (u : Fin n → Fin N → K)
    (v : Fin n → Fin N → K) (eq : ∀ i, i ≠ p → i ≠ r → v i = u i) (y : Positions n N) :
    (∏ i, v i (y i)) = v r (y r) * v p (y p) * rest p r u y := by
  rw [← mul_prod_erase _ _ (mem_univ p), ← mul_prod_erase _ _ (mem_erase.mpr
    ⟨ne.symm,mem_univ r⟩), ← mul_assoc, mul_comm (v p (y p))]
  refine congrArg (_ * ·) (prod_congr rfl fun i hi => ?_)
  simp only [mem_erase,mem_univ,and_true] at hi
  rw [eq i hi.2 hi.1]

/-- Expand only the second axis into columns. The two distinguished factors
in each transformed column are precisely the row and column actions. -/
private theorem change_pair (x : Parameters n N → K) (p r : Fin n) (ne : p ≠ r)
    (M : Fin N → Fin N → K) (u : Fin n → Fin N → K) (y : Positions n N) :
    axisChange x (fun z => M (z p) (z r) * rest p r u z) y =
      compressPair (axisMap x p) (axisMap x r) M (y p) (y r) *
        rest p r (fun i => axisMap x i (u i)) y := by
  let v (j : Fin N) (i : Fin n) : Fin N → K :=
    if i = p then fun k => M k j else if i = r then Pi.single j 1 else u i
  have eq (j i) (hp : i ≠ p) (hr : i ≠ r) : v j i = u i := by simp [v,hp,hr]
  have cols : (fun z : Positions n N => M (z p) (z r) * rest p r u z) =
      ∑ j, pureTable (v j) := by
    funext z
    simp only [Finset.sum_apply,pureTable,split_prod p r ne u (v _) (eq _) z]
    simp [v,ne.symm,Pi.single_apply,ite_mul]
  rw [cols,map_sum,Finset.sum_apply]
  change _ = (∑ j, x (r,y r,j) * axisMap x p (fun k => M k j) (y p)) * _
  rw [sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [change_pure,split_prod p r ne (fun i => axisMap x i (u i))
    (fun i => axisMap x i (v j i)) (fun i hp hr => by rw [eq j i hp hr])]
  simp only [v,ne.symm,ite_false,ite_true,axisMap_single]

section PairSpace
local instance : DecidableEq (Fin n) := fun _ _ => Classical.propDecidable _

private theorem pair_mem (G : System (univ : Finset (Fin n)) (Fin N) K t)
    (p r : Fin n) (ne : p ≠ r) (M : Fin N → Fin N → K) (mem : M ∈ pairSpan G p r)
    (W : Table (Fin n) (Fin N) K)
    (dep : ∀ y z, (∀ i, i ≠ p → i ≠ r → y i = z i) → W y = W z) :
    (fun z => M (z p) (z r) * W z) ∈ G.space := by
  let E : (Fin N → Fin N → K) →ₗ[K] Table (Fin n) (Fin N) K := {
    toFun A z := A (z p) (z r) * W z
    map_add' _ _ := by funext z; simp only [Pi.add_apply,add_mul]
    map_smul' _ _ := by funext z; simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,RingHom.id_apply] }
  suffices pairSpan G p r ≤ G.space.comap E from this mem
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  change E (pairVector G p r j) ∈ G.space
  by_cases h : univ \ G.D j = {p,r}
  · have e : E (pairVector G p r j) = G.g j * W := by
      funext z
      exact congrArg (· * W z) (pairVector_at G p r ne j h z)
    rw [e]
    apply G.term
    intro y z hz
    refine dep y z fun i hp hr => hz i (by_contra fun hi => ?_)
    have hi' := mem_sdiff.mpr ⟨mem_univ i,hi⟩
    rw [h] at hi'
    simp [hp,hr] at hi'
  · have e : pairVector G p r j = 0 := by funext i k; simp [pairVector,h]
    rw [e,map_zero]
    exact G.space.zero_mem
end PairSpace

/-- Lift one compressed pair multiplied by the delta of an arbitrary
complementary tuple, without constructing a transformed system. -/
private theorem kill_pair (G : System (univ : Finset (Fin n)) (Fin N) K t)
    (x : Parameters n N → K) (inj : Function.Injective (axisChange x))
    (f : Table (Fin n) (Fin N) K) (kill : ∀ U ∈ G.space, (∑ y, f y * axisChange x U y) = 0)
    (p r : Fin n) (ne : p ≠ r) (M : Fin N → Fin N → K) (mem : M ∈ pairSpan G p r)
    (z : Positions n N) :
    (∑ y : Positions n N, if ∀ i, i ≠ p → i ≠ r → y i = z i then
      f y * compressPair (axisMap x p) (axisMap x r) M (y p) (y r) else 0) = 0 := by
  choose u hu using fun i => axis_onto x inj i (Pi.single (z i) 1)
  have dep (y y' : Positions n N) (h : ∀ i, i ≠ p → i ≠ r → y i = y' i) :
      rest p r u y = rest p r u y' := by
    refine prod_congr rfl fun i hi => ?_
    simp only [mem_erase,mem_univ,and_true] at hi
    rw [h i hi.2 hi.1]
  refine Eq.trans (sum_congr rfl ?_) (kill _ (pair_mem G p r ne M mem (rest p r u) dep))
  intro y _
  rw [change_pair x p r ne]
  simp only [hu,rest]
  split
  · rename_i h
    have hit : (∏ i ∈ (univ.erase p).erase r, (Pi.single (z i) 1 : Fin N → K) (y i)) = 1 := by
      refine prod_eq_one fun i hi => ?_
      simp only [mem_erase,mem_univ,and_true] at hi
      rw [h i hi.2 hi.1,Pi.single_eq_same]
    rw [hit,mul_one]
  · rename_i h
    push Not at h
    obtain ⟨i,hp,hr,hi⟩ := h
    rw [prod_eq_zero (mem_erase.mpr ⟨hr,mem_erase.mpr ⟨hp,mem_univ i⟩⟩)
      (Pi.single_eq_of_ne hi _),mul_zero,mul_zero]

private def key (L : ℕ) (y : Positions n N) (i : Fin n) : Option (Fin N) :=
  if positionIndex i (y i) ≤ L then none else some (y i)

private theorem slot_pair (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n)) :
    Patch.axes σ = {σ.symm ⟨0,by omega⟩, σ.symm ⟨1,by omega⟩} := by
  ext i
  simp only [Patch.mem_axes,mem_insert,mem_singleton,Equiv.eq_symm_apply,Fin.ext_iff]
  omega

/-- A nonzero summand has exactly two low coordinates. Among points in
support, its key therefore fixes precisely the complementary tuple. -/
private theorem key_iff (hn : 3 ≤ n) (L : ℕ) (w : ℕ → ℕ) (σ : Equiv.Perm (Fin n))
    (z : Positions n N) (box : Patch.Box positionIndex L w σ z)
    (high : ∀ i, 2 ≤ (σ i).val → ¬ positionIndex i (z i) ≤ L)
    (y : Positions n N) (supp : ∃ τ, Patch.Box positionIndex L w τ y) :
    key L y = key L z ↔ ∀ i, i ≠ σ.symm ⟨0,by omega⟩ → i ≠ σ.symm ⟨1,by omega⟩ → y i = z i := by
  have out (i) : 2 ≤ (σ i).val ↔ i ≠ σ.symm ⟨0,by omega⟩ ∧ i ≠ σ.symm ⟨1,by omega⟩ := by
    rw [← not_lt,← Patch.mem_axes,slot_pair hn]; simp
  constructor
  · intro e i hp hr
    have h := congrFun e i
    simp only [key,ite_eq_right (high i ((out i).mpr ⟨hp,hr⟩))] at h
    split at h <;> simp_all only [reduceCtorEq,Option.some.injEq]
  intro h
  obtain ⟨τ,b⟩ := supp
  have agree (i) (hi : 2 ≤ (σ i).val) : y i = z i := h i ((out i).mp hi).1 ((out i).mp hi).2
  have sub : Patch.axes τ ⊆ Patch.axes σ := by
    intro i hi
    by_contra hh
    have he := Nat.le_of_not_lt (mt Patch.mem_axes.mpr hh)
    apply high i he
    rw [← agree i he]
    simpa [Patch.mem_axes.mp hi] using b i
  have size (ρ : Equiv.Perm (Fin n)) : #(Patch.axes ρ) = 2 := by
    rw [slot_pair hn]; simp
  have same := eq_of_subset_of_card_le sub (by rw [size,size])
  funext i
  by_cases hi : (σ i).val < 2
  · have hj := Patch.mem_axes.mp (show i ∈ Patch.axes τ by rw [same]; exact Patch.mem_axes.mpr hi)
    have ly : positionIndex i (y i) ≤ L := by simpa [hj] using b i
    have lz : positionIndex i (z i) ≤ L := by simpa [hi] using box i
    simp [key,ly,lz]
  · simp only [key,agree i (Nat.le_of_not_lt hi)]

/-- Patch the low rectangles by grouping points with the same high coordinates.
The pair spans already select generators with exactly two fixed axes, so no
restriction on the other generators is used in this step. -/
theorem glue_pairs [Nonempty (Fin N)] (hn : 3 ≤ n) (_hn' : n = m+2)
    (G : System (univ : Finset (Fin n)) (Fin N) K t) (_two : ∀ j, (G.D j).card + 2 ≤ n)
    (L : ℕ) (w : ℕ → ℕ) (x : Parameters n N → K) (T f : Table (Fin n) (Fin N) K)
    (inj : Function.Injective (axisChange x))
    (kill : ∀ U ∈ G.space, (∑ y, f y * axisChange x U y) = 0)
    (support : ∀ y, f y ≠ 0 → ∃ σ, Patch.Box positionIndex L w σ y)
    (edge : ∀ σ y, Patch.Box positionIndex L w σ y →
      (∃ i, 2 ≤ (σ i).val ∧ positionIndex i (y i) ≤ L) → axisChange x T y = 0)
    (interior : ∀ (σ : Equiv.Perm (Fin n)) (z : Positions n N),
      (∀ i, 2 ≤ (σ i).val → positionIndex i (z i) ≤ w (σ i).val) →
      let p := σ.symm ⟨0,by omega⟩
      let r := σ.symm ⟨1,by omega⟩
      ∃ M ∈ pairSpan G p r, ∀ y : Positions n N, (∀ i, 2 ≤ (σ i).val → y i = z i) →
        positionIndex p (y p) ≤ L → positionIndex r (y r) ≤ L →
        axisChange x T y = compressPair (axisMap x p) (axisMap x r) M (y p) (y r)) :
    (∑ y, f y * axisChange x T y) = 0 := by
  let part (c : Fin n → Option (Fin N)) (y : Positions n N) :=
    if key L y = c then f y * axisChange x T y else 0
  suffices h : ∀ c, (∑ y, part c y) = 0 by
    calc
      _ = ∑ y, ∑ c, part c y := by simp [part]
      _ = 0 := by rw [sum_comm]; simp [h]
  intro c
  by_cases hit : ∃ z, part c z ≠ 0
  · obtain ⟨z,hz⟩ := hit
    have e : key L z = c := by by_contra h; exact hz (ite_eq_right h)
    subst c
    have nz : f z * axisChange x T z ≠ 0 := by simpa [part] using hz
    obtain ⟨σ,box⟩ := support z (left_ne_zero_of_mul nz)
    have high (i) (hi : 2 ≤ (σ i).val) (lo : positionIndex i (z i) ≤ L) : False :=
      right_ne_zero_of_mul nz (edge σ z box ⟨i,hi,lo⟩)
    let p := σ.symm ⟨0,by omega⟩
    let r := σ.symm ⟨1,by omega⟩
    have ne : p ≠ r := by simp [p,r]
    obtain ⟨M,mem,rep⟩ := interior σ z (fun i hi => by simpa [hi.not_gt] using box i)
    refine Eq.trans (sum_congr rfl ?_) (kill_pair G x inj f kill p r ne M mem z)
    intro y _
    by_cases zero : f y = 0
    · simp [part,zero]
    have iff := key_iff hn L w σ z box high y (support y zero)
    unfold part
    by_cases same : key L y = key L z
    · rw [ite_eq_left same,ite_eq_left (iff.mp same)]
      have low (i) (hi : (σ i).val < 2) : positionIndex i (y i) ≤ L := by
        have h := congrFun same i
        have lz : positionIndex i (z i) ≤ L := by simpa [hi] using box i
        by_contra hy
        simp [key,lz,hy] at h
      refine congrArg (f y * ·) (rep y (fun i hi => ?_) (low p (by simp [p])) (low r (by simp [r])))
      have h : i ∉ Patch.axes σ := mt Patch.mem_axes.mp hi.not_gt
      rw [slot_pair hn] at h
      simp only [mem_insert,mem_singleton,not_or] at h
      exact iff.mp same i h.1 h.2
    · rw [ite_eq_right same,ite_eq_right (mt iff.mpr same)]
  · exact sum_eq_zero fun y _ => by_contra fun h => hit ⟨y,h⟩

#check axisMap
#print axioms axisMap
#check axisMap_single
#print axioms axisMap_single
#check glue_pairs
#print axioms glue_pairs
end SliceCore.Block.Rectangular.Slack
