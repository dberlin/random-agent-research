module

public import CurvedProbe
public import BandDetectCommon
public import SlotRead
public import SlotPresent
public import SlotTransport
public import SeparateBlocks
public import JointRestore
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section
noncomputable section
namespace SliceCore.Block
open Classical Module
variable {I V F J : Type} [Field F] [Fintype J] {A : Finset I} {t : ℕ}

/-- The finite bound of Theorem 21, before multiplying by the family size. -/
def curvedCost (q : ℕ) : ℝ :=
  Nat.choose (2*q+1) 3 + 12/35 * √(4/27) * (q : ℝ)^3 * √q

namespace TensorBasis
variable {m n p : ℕ}

def sharpRegion (m n p q : ℕ) : Finset (Grid m n p) := Finset.univ.filter fun i =>
  probeEnvelope 4 q (i.1.val+1) (i.2.1.val+1) (i.2.2.val+1)

theorem sharpRegion_card (m n p q : ℕ) :
    ((sharpRegion m n p q).card : ℝ) ≤ curvedCost q := by
  let index (i : Grid m n p) := (i.1.val+1,i.2.1.val+1,i.2.2.val+1)
  have inj : Function.Injective index := by
    rintro ⟨i,j,k⟩ ⟨u,v,w⟩ h
    simpa [index, Fin.val_inj] using h
  rw [← Finset.card_image_of_injective _ inj]
  refine (probe_count 4 q _ ?_).trans_eq (by unfold curvedCost; norm_num)
  intro x y z h
  obtain ⟨i,hi,e⟩ := Finset.mem_image.mp h
  simp only [index,Prod.mk.injEq] at e
  obtain ⟨rfl,rfl,rfl⟩ := e
  exact ⟨Nat.succ_pos _,Nat.succ_pos _,Nat.succ_pos _,(Finset.mem_filter.mp hi).2⟩

/-- One product basis over the specified subfield works for all failures.
The augmentation and the basis change take place before singleton elimination. -/
theorem common_region (B : Subfield F) [Infinite B]
    (s : J → Fin t → Slot m n p F) (T : J → Grid m n p → F)
    (bad : ∀ j, T j ∉ generated (s j)) :
    ∃ x : Params m n p → F, (∀ a, x a ∈ B) ∧ ∀ j, ∀ V ∈ generated (s j),
      ∃ i ∈ sharpRegion m n p (t+1), change x (T j) i ≠ change x V i := by
  let : Infinite F := Infinite.of_injective (fun x : B => (x : F)) Subtype.val_injective
  let U j := generated (s j) ⊔ Submodule.span F {T j}
  obtain ⟨x,base,inj,all⟩ := Corner.Cross.common_best_spaces B U
  refine ⟨x,base,fun j V hV => ?_⟩
  obtain ⟨r,eq⟩ := transport_slots x inj (s j)
  obtain ⟨H⟩ := present_slots r (change x (T j))
  have best := (all j).1
  simp only [U,Submodule.map_sup,Submodule.map_span,Set.image_singleton,eq] at best
  have fail : change x (T j) ∉ generated r := by
    rw [← eq]
    rintro ⟨v,hv,h⟩
    exact bad j (inj h ▸ hv)
  obtain ⟨i,⟨hi,_⟩,ne⟩ := Corner.Cross.detect H best fail rfl _ (eq ▸ Submodule.mem_map_of_mem hV)
  exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,ne⟩

end TensorBasis
open TensorBasis
variable [Fintype V] [Nonempty V]

theorem curved_probe (three : A.card = 3) (t : ℕ) (B : Subfield F) [Infinite B] :
    Probes A V B t ⌊curvedCost (t+1)⌋₊ := by
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := Finset.card_eq_three.mp three
  intro J _ G T dep bad
  let m := Fintype.card V
  let e : Fin m ≃ V := (Fintype.equivFin V).symm
  let base : I → V := fun _ => Classical.arbitrary V
  let R := readThree (F := F) e a b c base
  choose s eq using fun j => read_slots e a b c base hab hac hbc (G j) ⟨T j,dep j,bad j⟩
  have fail (j) : R (T j) ∉ generated (s j) := by
    rw [← eq]
    rintro ⟨u,hu,h⟩
    exact bad j (readThree_inj e a b c base hab hac hbc ((G j).on_space hu) (dep j) h ▸ hu)
  obtain ⟨x,hx,detect⟩ := common_region B s (fun j => R (T j)) fail
  let D := sharpRegion m m m (t+1)
  let P := (LinearMap.funLeft F F (Subtype.val : ↥D → Grid m m m)).comp ((change x).comp R)
  refine ⟨↥D,inferInstance,P,?_,?_,fun U hu i => change_mem x B hx (R U) (fun _ => hu _) i⟩
  · rw [Fintype.card_coe]
    exact Nat.le_floor (sharpRegion_card m m m (t+1))
  · rintro j ⟨v,hv,h⟩
    obtain ⟨i,hi,ne⟩ := detect j (R v) (by rw [← eq]; exact ⟨v,hv,rfl⟩)
    exact ne (congrFun h.symm ⟨i,hi⟩)

/-- General product compression as a probe with one scalar per supported entry. -/
theorem product_probe [Fintype I] (A : Finset I) (t : ℕ) (B : Subfield F) [Infinite B] :
    Probes A V B t ((t+1) ^ (degree A.card * A.card)) := by
  intro J _ G T dep bad
  obtain ⟨P,S,size,small,keep,inside⟩ := simultaneous_over A t B G T dep bad
  let D := (i : ↥A) → ↥(S i.val)
  let extend (y : D) (i : I) : V := if h : i ∈ A then (y ⟨i,h⟩).val else Classical.arbitrary V
  let L := (LinearMap.funLeft F F extend).comp (P.act A)
  refine ⟨D,inferInstance,L,?_,?_,fun U hu y => inside U hu (extend y)⟩
  · unfold D
    rw [Fintype.card_pi,pow_mul]
    calc
      _ ≤ ∏ _ : ↥A, (t+1) ^ degree A.card := Finset.prod_le_prod fun i _ => by
        simpa only [Fintype.card_coe] using size i i.property
      _ = _ := by simp
  · rintro j ⟨v,hv,h⟩
    have active := (G j).on_space hv
    have he : P.act A v = P.act A (T j) := by
      funext u
      by_cases fit : ∀ i ∈ A, u i ∈ S i
      · let y : D := fun i => ⟨u i,fit i i.property⟩
        have same : ∀ i ∈ A, u i = extend y i := fun i hi => by simp [extend,hi,y]
        exact (P.localize (Finset.Subset.refl A) active u _ same).trans ((congrFun h y).trans
          (P.localize (Finset.Subset.refl A) (dep j) u _ same).symm)
      · have zero (f) (onF : On A f) : P.act A f u = 0 :=
          Classical.byContradiction fun ne => fit (small (Finset.Subset.refl A) onF u ne)
        rw [zero v active,zero _ (dep j)]
    exact keep j (he ▸ P.map_mem (G j) hv)

def basicCost (q r : ℕ) : ℕ :=
  if r = 3 then min (q ^ (degree r * r)) (min ⌊curvedCost q⌋₊ ⌊bandCost q⌋₊)
  else q ^ (degree r * r)

/-- One budget for deletion, descent and extension: choose the smaller
available probe before multiplying by the number of tensors. -/
def cost (q r : ℕ) : ℕ :=
  if 2 ≤ r then min (basicCost q r) (Joint.restoredCost q r) else basicCost q r

theorem cost_le_basic (q r : ℕ) : cost q r ≤ basicCost q r := by
  unfold cost
  split
  · exact min_le_left _ _
  · exact le_rfl

/-- Theorem 23 in integer exponents, with the full family multiplier. -/
theorem family_cost_square (s q r : ℕ) (hq : 0 < q) (hr : 2 ≤ r) :
    (s * cost q r)^2 ≤ (s * r.factorial)^2 * (8 * (r^r)^2 * q)^Joint.twicePower r := by
  have le : cost q r ≤ Joint.restoredCost q r := by
    rw [cost, ite_eq_left hr]
    exact min_le_right _ _
  rw [mul_pow, mul_pow, mul_assoc]
  exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left le 2).trans (Joint.restoredCost_sharp hq hr))

#check family_cost_square
#print axioms family_cost_square

theorem cost_three (q : ℕ) : (cost q 3 : ℝ) ≤ curvedCost q := by
  have h : 0 ≤ curvedCost q := by unfold curvedCost; positivity
  have le : basicCost q 3 ≤ ⌊curvedCost q⌋₊ := by
    rw [basicCost,ite_eq_left rfl]
    exact (min_le_right _ _).trans (min_le_left _ _)
  exact (Nat.cast_le.mpr ((cost_le_basic q 3).trans le)).trans (Nat.floor_le h)

/-- The simultaneous box and extension budget of Theorem 18. -/
theorem cost_band (q : ℕ) : (cost q 3 : ℝ) ≤ bandCost q := by
  have le : basicCost q 3 ≤ ⌊bandCost q⌋₊ := by
    rw [basicCost,ite_eq_left rfl]
    exact (min_le_right _ _).trans (min_le_right _ _)
  exact (Nat.cast_le.mpr ((cost_le_basic q 3).trans le)).trans
    (Nat.floor_le (by unfold bandCost; positivity))

#check cost_band
#print axioms cost_band

/-- In particular the same cost meets the integer estimate in Theorem 13. -/
theorem cost_three_strip (q : ℕ) (hq : 0 < q) :
    cost q 3 ≤ 3 * q^3 * Nat.sqrt (2*q) := by
  have pairs : (2*q).choose 2 ≤ 2*q^2 := by
    have h := Nat.choose_succ_right_eq (2*q) 1
    rw [Nat.choose_one_right] at h
    nlinarith [Nat.mul_le_mul_left (2*q) (Nat.sub_le (2*q) 1)]
  have triples : (2*q+1).choose 3 ≤ 2*q^3 := by
    have h := Nat.add_one_mul_choose_eq (2*q) 2
    nlinarith [Nat.mul_le_mul (show 2*q+1 ≤ 3*q by omega) pairs]
  let b := Nat.sqrt (2*q)
  have pos : 1 ≤ b := Nat.sqrt_pos.mpr (by omega)
  have bp : (1 : ℝ) ≤ b := by exact_mod_cast pos
  have sq : √(q : ℝ) ≤ 2 * b := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have h : 2*q < (b+1)^2 := by rw [pow_two]; exact Nat.lt_succ_sqrt (2*q)
    have le : q ≤ (2*b)^2 := by nlinarith [Nat.pow_le_pow_left (show b+1 ≤ 2*b by omega) 2]
    exact_mod_cast le
  have k : √((4:ℝ)/27) ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have first : ((2*q+1).choose 3 : ℝ) ≤ 2 * (q:ℝ)^3 * b :=
    (show ((2*q+1).choose 3 : ℝ) ≤ 2 * (q:ℝ)^3 by exact_mod_cast triples).trans
      (le_mul_of_one_le_right (by positivity) bp)
  have second : 12/35 * √((4:ℝ)/27) * (q:ℝ)^3 * √q ≤ (q:ℝ)^3 * b := by
    calc
      _ ≤ 12/35 * 1 * (q:ℝ)^3 * (2*b) := by gcongr
      _ ≤ _ := by nlinarith [show (0:ℝ) ≤ (q:ℝ)^3 * b by positivity]
  have h := cost_three q
  unfold curvedCost at h
  have claim : (cost q 3 : ℝ) ≤ 3 * (q:ℝ)^3 * b := by linarith
  exact_mod_cast claim

#check cost_three_strip
#print axioms cost_three_strip
theorem common_probe [Fintype I] (A : Finset I) (t : ℕ) (B : Subfield F) [Infinite B] :
    Probes A V B t (cost (t+1) A.card) := by
  have base : Probes A V B t (basicCost (t+1) A.card) := by
    unfold basicCost
    split
    · rename_i three
      rcases le_total ((t+1) ^ (degree A.card * A.card))
          (min ⌊curvedCost (t+1)⌋₊ ⌊bandCost (t+1)⌋₊) with h | h
      · rw [min_eq_left h]; exact product_probe A t B
      rw [min_eq_right h]
      rcases le_total ⌊curvedCost (t+1)⌋₊ ⌊bandCost (t+1)⌋₊ with hc | hc
      · rw [min_eq_left hc]; exact curved_probe three t B
      · rw [min_eq_right hc]; exact band_probe three t B
    · exact product_probe A t B
  intro J _ G T dep bad
  unfold cost
  split
  · rename_i hm
    rcases le_total (basicCost (t+1) A.card) (Joint.restoredCost (t+1) A.card) with h | h
    · rw [min_eq_left h]; exact base G T dep bad
    · rw [min_eq_right h]; exact Joint.restored_probe A hm t B G T dep bad
  · exact base G T dep bad

#check common_region
#print axioms common_region
#check curved_probe
#print axioms curved_probe
#check product_probe
#print axioms product_probe
#check cost_three
#print axioms cost_three
#check common_probe
#print axioms common_probe
end SliceCore.Block
