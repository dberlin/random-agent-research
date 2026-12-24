module
public import WeightedPrefix
public import WeightedGap
public import SliceGap
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted
open Finset
open scoped Classical

variable {n a c h : ℕ} {J : Fin n → Type} [∀ i, Fintype (J i)]
  {f : Promise (Cube (Fin n))} {g : ∀ i, Promise (Cube (J i))} {b : Bool}

def Opposite (f : Promise (Cube (Fin n))) (a c : ℕ) (b : Bool) : Prop :=
  a < c ∧ c ≤ n ∧ (∀ s, (sites s).card = a → f s = some b) ∧
    (∀ s, (sites s).card = c → f s = some (!b))

def layerPairs (f : Promise (Cube (Fin n))) : Finset (ℕ × ℕ × Bool) :=
  (range (n+1) ×ˢ (range (n+1) ×ˢ univ)).filter fun z => Opposite f z.1 z.2.1 z.2.2

@[simp] theorem mem_pairs : (a,c,b) ∈ layerPairs f ↔ Opposite f a c b := by
  refine ⟨fun e => (mem_filter.mp e).2, fun e => mem_filter.mpr ⟨?_,e⟩⟩
  exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (e.1.le.trans e.2.1)),
    mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le e.2.1),mem_univ _⟩⟩

def pairDegree (f : Promise (Cube (Fin n))) (g : ∀ i, Promise (Cube (J i))) : ℕ :=
  (layerPairs f).sup fun z => degree (blocks J) (composition (twoLayers n z.1 z.2.1 z.2.2) g)

theorem pairDegree_le (f : Promise (Cube (Fin n))) (g : ∀ i, Promise (Cube (J i))) :
    pairDegree f g ≤ degree (blocks J) (composition f g) := by
  apply Finset.sup_le
  rintro ⟨a,c,b⟩ hz
  obtain ⟨_,_,lo,hi⟩ := mem_pairs.mp hz
  apply degree_mono
  intro x w hw
  unfold composition at hw ⊢
  split at hw
  · rename_i e
    rw [dite_eq_left e]
    change twoLayers n a c b e.choose = some w at hw
    unfold twoLayers at hw
    split at hw
    · rename_i low; exact (lo _ low).trans hw
    · split at hw
      · rename_i high; exact (hi _ high).trans hw
      · contradiction
  · contradiction

/-- The surviving weights in their original order; there is no index if `h ≥ n`. -/
def suffix (w : Fin n → ℕ) (h : ℕ) (j : Fin (n-h)) : ℝ :=
  w ⟨h+j.val, by omega⟩

def deletionCost (w : Fin n → ℕ) (a c h : ℕ) : ℝ :=
  gauge (suffix w h) (min c (n-a) - h) / ((c-a-h : ℕ) : ℝ)

def layerCost (w : Fin n → ℕ) (a c : ℕ) : ℝ :=
  if h : a < c then (range (c-a)).inf' ⟨0,mem_range.mpr (by omega)⟩ (deletionCost w a c)
  else 0

/-- The finite maximum, with value zero when there is no opposite pair. -/
def formula (f : Promise (Cube (Fin n))) (w : Fin n → ℕ) : ℝ :=
  (insert 0 ((layerPairs f).image fun z => layerCost w z.1 z.2.1)).max' (insert_nonempty _ _)

theorem threshold {α : Type} [LinearOrder α] (w : Fin n → α) (order : Antitone w) (B : α) :
    ∃ h ≤ n, (∀ i : Fin n, i.val < h → B < w i) ∧ (∀ i : Fin n, h ≤ i.val → w i ≤ B) := by
  have existsCut : ∃ k : ℕ, ∀ i : Fin n, k ≤ i.val → w i ≤ B :=
    ⟨n,fun i e => (i.isLt.not_ge e).elim⟩
  refine ⟨Nat.find existsCut,Nat.find_min' existsCut (fun i e => (i.isLt.not_ge e).elim),
    fun i hi => ?_,Nat.find_spec existsCut⟩
  exact lt_of_not_ge fun bad => Nat.find_min existsCut hi (fun j hj => (order (show i ≤ j from hj)).trans bad)

def lowerPrice : ℝ := ((3^12*32768 : ℕ) : ℝ) + 12 * incidencePrice

private theorem lowerPrice_nonneg : 0 ≤ lowerPrice := by
  unfold lowerPrice incidencePrice; positivity

/-- A single cut, computed from the largest two-layer degree, works simultaneously
for all projected counts. No conditions are imposed on other layers. -/
theorem common_deletion (f : Promise (Cube (Fin n))) (g : ∀ i, Promise (Cube (J i)))
    (pos : ∀ i, 0 < bdeg (g i)) (order : Antitone (fun i => bdeg (g i))) :
    ∃ h ≤ n, (∀ j, suffix (fun i => bdeg (g i)) h j ≤ ((3^12*32768 : ℕ) : ℝ) * pairDegree f g) ∧
      ∀ a c b, Opposite f a c b → h < c-a ∧ ∀ x y : ℕ,
        x ≤ a → a ≤ x+h → y ≤ c → c ≤ y+h → y ≤ n-h →
        gauge (suffix (fun i => bdeg (g i)) h) (min y (n-h-x)) ≤
          ((y-x : ℕ) : ℝ) * (lowerPrice * pairDegree f g) := by
  let D := pairDegree f g
  let K : ℕ := 3^12*32768
  obtain ⟨r,hr,heavy,light⟩ := threshold _ order (K*D)
  have e : n = r+(n-r) := by omega
  let v := fun j => g (offset e j)
  have cap (j : Fin (n-r)) : (bdeg (v j) : ℝ) ≤ (K : ℝ) * D := by
    rw [← Nat.cast_mul]
    exact Nat.cast_le.mpr (light (offset e j) (Nat.le_add_right _ _))
  refine ⟨r,hr,cap,?_⟩
  intro a c b pair
  let F := twoLayers n a c b
  have hd : degree (blocks J) (composition F g) ≤ D :=
    Finset.le_sup (f:=fun z : ℕ × ℕ × Bool => degree (blocks J)
      (composition (twoLayers n z.1 z.2.1 z.2.2) g)) (mem_pairs.mpr pair)
  have L (s) (hs : (sites s).card = a) : F s = some b := ite_eq_left hs
  have H (s) (hs : (sites s).card = c) : F s = some (!b) := by
    exact (ite_eq_right (show (sites s).card ≠ a by rw [hs]; exact pair.1.ne')).trans (ite_eq_left hs)
  have erase (x y : ℕ) := erasePrefix (x₀:=x) (y₀:=y) e pair.1 pair.2.1 pos L H heavy hd
  have gap := (erase a (c-r) le_rfl (by omega) (by omega) (by omega)).1
  refine ⟨gap,?_⟩
  intro x y lx ux ly uy yn
  obtain ⟨F',A,C,small⟩ := (erase x y lx ux ly uy).2
  have dec : Antitone (fun j => bdeg (v j)) := by
    intro i j ij; apply order; exact Nat.add_le_add_left ij r
  have bound := gap_bound (g:=v) (a:=x) (by omega) yn (fun j => pos (offset e j)) dec A C _ cap
  refine bound.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have small' : (degree (blocks (fun j => J (offset e j))) (composition F' v) : ℝ) ≤ 3 * (D : ℝ) := by
    exact_mod_cast small
  have nn : 0 ≤ 4 * incidencePrice := by unfold incidencePrice; positivity
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left small' nn)).trans_eq ?_
  change (K : ℝ) * D + 4 * incidencePrice * (3 * D) = ((K : ℝ) + 12 * incidencePrice) * D
  ring

/-- The full max–min expression is controlled by just the worst two-layer restriction. -/
theorem formula_le_pair (f : Promise (Cube (Fin n))) (g : ∀ i, Promise (Cube (J i)))
    (pos : ∀ i, 0 < bdeg (g i)) (order : Antitone (fun i => bdeg (g i))) :
    formula f (fun i => bdeg (g i)) ≤ lowerPrice * pairDegree f g := by
  obtain ⟨r,hr,_,all⟩ := common_deletion f g pos order
  apply max'_le
  intro z hz
  rcases mem_insert.mp hz with rfl | member
  · exact mul_nonneg lowerPrice_nonneg (Nat.cast_nonneg _)
  obtain ⟨⟨a,c,b⟩,hp,rfl⟩ := mem_image.mp member
  have pair := mem_pairs.mp hp
  obtain ⟨gap,proj⟩ := all a c b pair
  have cn := pair.2.1
  have base := proj a (c-r) le_rfl (by omega) (by omega) (by omega) (by omega)
  change layerCost _ a c ≤ _
  rw [layerCost, dite_eq_left pair.1]
  apply (inf'_le _ (mem_range.mpr gap)).trans
  unfold deletionCost
  rw [div_le_iff₀ (Nat.cast_pos.mpr (show 0 < c-a-r by omega)), mul_comm (lowerPrice * _)]
  rwa [show min (c-r) (n-r-a) = min c (n-a) - r by omega, show c-r-a = c-a-r by omega] at base

/-- The lower half of Theorem 1′ for ordinary and wildcard composition. -/
theorem formula_lower (f : Promise (Cube (Fin n))) (g : ∀ i, Promise (Cube (J i)))
    (both : ∀ i, Unbounded.Nonconstant (g i)) (order : Antitone (fun i => bdeg (g i))) :
    formula f (fun i => bdeg (g i)) ≤ lowerPrice * degree (blocks J) (composition f g) ∧
    formula f (fun i => bdeg (g i)) ≤ lowerPrice * degree (blocks J) (wildcard f g) := by
  have pair := formula_le_pair f g (fun i => Unbounded.bdeg_pos (both i)) order
  have ordinary := pair.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (pairDegree_le f g)) lowerPrice_nonneg)
  exact ⟨ordinary, ordinary.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (degree_mono (blocks J) (composition_le_wildcard f g))) lowerPrice_nonneg)⟩

#check pairDegree_le
#print axioms pairDegree_le
#check common_deletion
#print axioms common_deletion
#check formula_le_pair
#print axioms formula_le_pair
#check formula_lower
#print axioms formula_lower
end PartialComposition.Weighted
