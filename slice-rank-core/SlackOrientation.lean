module

public import SlackGlue
public import SlackEndSlots
public import SlackRead
public import JointCommon

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular.Slack
open Classical Finset Joint JointKernel

variable {n m N q t : ℕ} {K : Type} [Field K]

/-- The inverse sorting permutation puts the two low axes first. -/
def orient (hnm : n = m+2) (σ : Equiv.Perm (Fin n)) : (Bool ⊕ Fin m) ≃ Fin n :=
  let d : Bool ⊕ Fin m → Fin n := Sum.elim
    (fun b => if b then ⟨1,by omega⟩ else ⟨0,by omega⟩)
    (fun i => ⟨i.val+2,by omega⟩)
  (Equiv.ofBijective d (by
    constructor
    · rintro (b|i) (c|j) h
      · cases b <;> cases c <;> simp_all [d]
      · cases b <;> simp [d,Fin.ext_iff] at h
      · cases c <;> simp [d,Fin.ext_iff] at h
      · exact congrArg Sum.inr (Fin.ext (Nat.add_right_cancel (congrArg Fin.val h)))
    · intro i
      by_cases h : i.val = 0
      · exact ⟨.inl false,Fin.ext h.symm⟩
      by_cases h' : i.val = 1
      · exact ⟨.inl true,Fin.ext h'.symm⟩
      exact ⟨.inr ⟨i.val-2,by omega⟩,Fin.ext (Nat.sub_add_cancel (by omega))⟩)).trans σ.symm

section Slots
variable (hnm : n = m+2) (σ : Equiv.Perm (Fin n))

theorem orient_false : orient hnm σ (.inl false) = σ.symm ⟨0,by omega⟩ := rfl

theorem orient_true : orient hnm σ (.inl true) = σ.symm ⟨1,by omega⟩ := rfl

theorem orient_high (i : Fin m) : orient hnm σ (.inr i) = σ.symm ⟨i.val+2,by omega⟩ := rfl

theorem orient_slot (i : Fin m) : (σ (orient hnm σ (.inr i))).val = i.val + 2 := by
  rw [orient_high,Equiv.apply_symm_apply]

theorem orient_aligned (j : Fin n) : 2 ≤ (σ j).val ↔ ∃ i, orient hnm σ (.inr i) = j := by
  constructor
  · intro hj
    refine ⟨⟨(σ j).val-2,by omega⟩,σ.injective (Fin.ext ?_)⟩
    rw [orient_slot]
    exact Nat.sub_add_cancel hj
  · rintro ⟨i,rfl⟩
    rw [orient_slot]; omega
end Slots

def initScan (l : ℕ) (h : l ≤ N) (x : Parameters n N → K) (p : Fin n) : Scan N K (Fin l) :=
  (LinearMap.funLeft K K (Fin.castLE h)).comp (axisMap x p)

/-- The boundary vanishes and every retained two-dimensional slice is
represented by the local pair space in the chosen order. -/
def Oriented (hnm : n = m+2) (wide : ∀ i : Fin n, width q (n^n) i.val ≤ N)
    (G : System (univ : Finset (Fin n)) (Fin N) K t) (x : Parameters n N → K)
    (T : Table (Fin n) (Fin N) K) (a : (Bool ⊕ Fin m) ≃ Fin n) : Prop :=
  let L := width q (n^n) 1
  let p := a (.inl false)
  let r := a (.inl true)
  let P := initScan L (wide ⟨1,by omega⟩) x p
  let Q := initScan L (wide ⟨1,by omega⟩) x r
  let S := fun i : Fin m => initScan (width q (n^n) (i.val+2)) (wide ⟨i.val+2,by omega⟩) x (a (.inr i))
  let F := readout a P Q S T
  (∀ h : ∀ i : Fin m, Hi q n i, (∃ i, (h i).val < L) → ∀ u v, F u v h = 0) ∧
    ∀ h, (fun u v => F u v h) ∈ (pairSpan G p r).map (compressPair P Q)

variable (G : System (univ : Finset (Fin n)) (Fin N) K t) (x : Parameters n N → K)
  (T : Table (Fin n) (Fin N) K) (a : (Bool ⊕ Fin m) ≃ Fin n)

section Swap
local instance : DecidableEq (Fin n) := fun _ _ => Classical.propDecidable _

private theorem pair_swap {p r : Fin n} (ne : p ≠ r) {M : Fin N → Fin N → K}
    (mem : M ∈ pairSpan G r p) : (fun u v => M v u) ∈ pairSpan G p r := by
  induction mem using Submodule.span_induction with
  | mem M mem =>
    obtain ⟨j,rfl⟩ := mem
    refine Submodule.subset_span ⟨j,?_⟩
    funext u v
    by_cases h : univ \ G.D j = {p,r}
    · have h' : univ \ G.D j = {r,p} := h.trans (pair_comm _ _)
      let z := Function.update (fun _ : Fin n => u) r v
      have eq := (pairVector_at G p r ne j h z).trans (pairVector_at G r p ne.symm j h' z).symm
      simpa only [z,Function.update_self,Function.update_of_ne ne] using eq
    · have h' : univ \ G.D j ≠ {r,p} := by rw [pair_comm]; exact h
      simp [pairVector,h,h']
  | zero => exact Submodule.zero_mem _
  | add A B _ _ hA hB => exact Submodule.add_mem _ hA hB
  | smul c A _ hA => exact Submodule.smul_mem _ c hA
end Swap

private theorem swap_read {l : ℕ} (P Q : Scan N K (Fin l)) (S : ∀ i : Fin m, Scan N K (Hi q n i))
    (u v : Fin l) (h : ∀ i : Fin m, Hi q n i) :
    readout a P Q S T u v h = readout
      ((Equiv.sumCongr (Equiv.swap false true) (Equiv.refl _)).trans a) Q P S T v u h := by
  simp only [readout,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Equiv.trans_apply,Equiv.sumCongr_apply,
    Sum.map_inl,Sum.map_inr,Equiv.swap_apply_left,Equiv.swap_apply_right,Equiv.refl_apply]
  exact sum_congr rfl fun _ _ => congrArg (_ * ·) (congrArg (· * _) (mul_comm _ _))

/-- The low axes can be interchanged when just the second is allowed.
The high tuple and the margin condition are unchanged. -/
theorem Oriented.unswap {hnm : n = m+2} {wide : ∀ i : Fin n, width q (n^n) i.val ≤ N}
    {G : System (univ : Finset (Fin n)) (Fin N) K t} {x : Parameters n N → K}
    {T : Table (Fin n) (Fin N) K} {a : (Bool ⊕ Fin m) ≃ Fin n}
    (h : Oriented hnm wide G x T ((Equiv.sumCongr (Equiv.swap false true) (Equiv.refl _)).trans a)) :
    Oriented hnm wide G x T a := by
  let L := width q (n^n) 1
  let P := initScan L (wide ⟨1,by omega⟩) x (a (.inl false))
  let Q := initScan L (wide ⟨1,by omega⟩) x (a (.inl true))
  let S := fun i : Fin m => initScan (width q (n^n) (i.val+2)) (wide ⟨i.val+2,by omega⟩) x (a (.inr i))
  have ne : a (.inl false) ≠ a (.inl true) := a.injective.ne (by simp)
  refine ⟨fun z hz u v => (swap_read T a P Q S u v z).trans (h.1 z hz v u),fun z => ?_⟩
  obtain ⟨M,hM,eq⟩ := h.2 z
  refine ⟨_,pair_swap G ne hM,?_⟩
  funext u v
  exact (congrFun (colOutput_compressPair Q P (LinearMap.proj u) M) v).symm.trans
    ((congrFun (congrFun eq v) u).trans (swap_read T a P Q S u v z).symm)

private theorem init_entry {l : ℕ} (le : l ≤ N) (p : Fin n) (k : Fin N) (u : Fin l) :
    initScan l le x p (Pi.single k 1) u = x (p,Fin.castLE le u,k) :=
  axisMap_single x p _ _

private theorem read_at {l : ℕ} {w : Fin m → ℕ} (le : l ≤ N) (hi : ∀ i, w i ≤ N)
    (y : Positions n N) (u v : Fin l) (h : ∀ i, Fin (w i))
    (hu : Fin.castLE le u = y (a (.inl false))) (hv : Fin.castLE le v = y (a (.inl true)))
    (hh : ∀ i, Fin.castLE (hi i) (h i) = y (a (.inr i))) :
    readout a (initScan l le x (a (.inl false))) (initScan l le x (a (.inl true)))
      (fun i => initScan (w i) (hi i) x (a (.inr i))) T u v h = axisChange x T y := by
  simp only [readout,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,init_entry,hu,hv,hh,axisChange,LinearMap.coe_mk,
    AddHom.coe_mk]
  refine sum_congr rfl fun z _ => ?_
  rw [mul_comm (T z),← Equiv.prod_comp a (fun i => x (i,y i,z i)),Fintype.prod_sum_type,
    Fintype.prod_bool,mul_comm (x (a (.inl true),_,_))]

/-- Glue all the sorted boxes using only the oriented readout conditions. -/
theorem glue_oriented [Nonempty (Fin N)] (hn : 3 ≤ n) (hnm : n = m+2) (hq : 0 < q)
    (wide : ∀ i : Fin n, width q (n^n) i.val ≤ N)
    (G : System (univ : Finset (Fin n)) (Fin N) K t) (two : ∀ j, (G.D j).card + 2 ≤ n)
    (x : Parameters n N → K) (T f : Table (Fin n) (Fin N) K)
    (inj : Function.Injective (axisChange x))
    (kill : ∀ U ∈ G.space, (∑ y, f y * axisChange x U y) = 0)
    (support : ∀ y, f y ≠ 0 → FitsWidths positionIndex q (n^n) y)
    (reads : ∀ σ, Oriented hnm wide G x T (orient hnm σ)) :
    (∑ y, f y * axisChange x T y) = 0 := by
  let L := width q (n^n) 1
  let w := width q (n^n)
  have le : L ≤ N := wide ⟨1,by omega⟩
  have hi (i : Fin m) : w (i.val+2) ≤ N := wide ⟨i.val+2,by omega⟩
  have tuple (σ : Equiv.Perm (Fin n)) (z : Positions n N)
      (hz : ∀ i, 2 ≤ (σ i).val → positionIndex i (z i) ≤ w (σ i).val) :
      ∃ h : ∀ i : Fin m, Hi q n i, ∀ i, Fin.castLE (hi i) (h i) = z (orient hnm σ (.inr i)) := by
    have bound (i : Fin m) : (z (orient hnm σ (.inr i))).val < w (i.val+2) := by
      have b := hz _ ((orient_aligned hnm σ _).mpr ⟨i,rfl⟩)
      rw [orient_slot] at b
      exact b
    exact ⟨fun i => ⟨_,bound i⟩,fun _ => rfl⟩
  refine glue_pairs hn hnm G two L w x T f inj kill ?_ ?_ ?_
  · intro y hy
    let v := fun i => positionIndex i (y i)
    let σ := (Tuple.sort v).symm
    refine ⟨σ,fun i => ?_⟩
    have b := (order_count_iff v (σ i) _).mp (support y hy (σ i))
    rw [show Tuple.sort v (σ i) = i from (Tuple.sort v).apply_symm_apply i] at b
    split
    · rename_i h
      exact b.trans (monotone_width hq (pow_pos (by omega) _) (by omega : (σ i).val ≤ 1))
    · exact b
  · rintro σ y box ⟨j,hj,low⟩
    obtain ⟨h,hh⟩ := tuple σ y (fun i hi => by simpa [hi.not_gt] using box i)
    obtain ⟨i,rfl⟩ := (orient_aligned hnm σ j).mp hj
    have small : (h i).val < L := by
      rw [← hh i] at low
      exact low
    have left : (y (orient hnm σ (.inl false))).val < L := by
      simpa [positionIndex,orient_false] using box (orient hnm σ (.inl false))
    have right : (y (orient hnm σ (.inl true))).val < L := by
      simpa [positionIndex,orient_true] using box (orient hnm σ (.inl true))
    exact (read_at x T (orient hnm σ) le hi y ⟨_,left⟩ ⟨_,right⟩ h rfl rfl hh).symm.trans
      ((reads σ).1 h ⟨i,small⟩ _ _)
  · intro σ z hz
    obtain ⟨h,hh⟩ := tuple σ z hz
    obtain ⟨M,hM,eq⟩ := (reads σ).2 h
    refine ⟨M,hM,fun y agree left right => ?_⟩
    let u : Fin L := ⟨_,left⟩
    let v : Fin L := ⟨_,right⟩
    have val := read_at x T (orient hnm σ) le hi y u v h rfl rfl
      (fun i => (hh i).trans (agree _ ((orient_aligned hnm σ _).mpr ⟨i,rfl⟩)).symm)
    exact val.symm.trans (congrFun (congrFun eq u) v).symm

#check orient
#print axioms orient
#check orient_slot
#print axioms orient_slot
#check orient_aligned
#print axioms orient_aligned
#check initScan
#print axioms initScan
#check Oriented
#print axioms Oriented
#check Oriented.unswap
#print axioms Oriented.unswap
#check glue_oriented
#print axioms glue_oriented
end SliceCore.Block.Rectangular.Slack
