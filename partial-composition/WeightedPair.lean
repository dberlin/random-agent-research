module

public import WeightedGroups
public import WeightedHead
public import WeightedTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted
open Finset

variable {N t r p l : ℕ}

def layerMass (n : ℕ) (f : Finset (Fin l) → ℝ) : ℝ :=
  ∑ S ∈ univ.powersetCard n, f S ^ 2

def gain (w : Fin l → ℝ) (p : ℕ) (f : Finset (Fin l) → ℝ) : ℝ :=
  Real.sqrt (layerMass p (upIncidence w f) / layerMass (p-1) f)

/-- A single nonzero input on the lower layer gives both estimates: use
whichever of the central subcube and product inputs has larger gain. -/
theorem adjacent_witness (w : Fin l → ℝ) (pos : ∀ i, 0 < w i) (order : Antitone w)
    (hp : 0 < p) (room : 2*p ≤ l+1) :
    ∃ f, 0 < layerMass (p-1) f ∧
      (∑ j : Fin l with j.val < p, w j) ≤ 2 * gain w p f ∧
      (p : ℝ) * (∑ j : Fin l with p ≤ j.val+1, w j ^ 2) ≤ gain w p f ^ 2 := by
  obtain ⟨x,hx,bx⟩ := head_witness hp (by omega : 2*p-1 ≤ l) w (fun i => (pos i).le)
  let y := layerProduct w
  obtain ⟨hy,by'⟩ := tail_incidence_witness w order pos hp (by omega : p ≤ l)
  have sq (f : Finset (Fin l) → ℝ) (hf : 0 < layerMass (p-1) f) :
      gain w p f ^ 2 = layerMass p (upIncidence w f) / layerMass (p-1) f :=
    Real.sq_sqrt (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) hf.le)
  have first : (∑ j : Fin l with j.val < p, w j) ≤ 2 * gain w p x := by
    have h : (∑ j : Fin l with j.val < p, w j) ^ 2 / 4 ≤ gain w p x ^ 2 := by
      rw [sq x hx]; exact bx
    have hg : 0 ≤ gain w p x := Real.sqrt_nonneg _
    apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) hg)
    nlinarith only [h]
  have second : (p : ℝ) * (∑ j : Fin l with p ≤ j.val+1, w j ^ 2) ≤ gain w p y ^ 2 := by
    rw [sq y hy, le_div_iff₀ (show 0 < layerMass (p-1) y from hy)]
    rw [show (univ.filter fun j : Fin l => p ≤ j.val+1) =
      univ.filter (fun j : Fin l => p-1 ≤ j.val) by
        ext j
        simp only [mem_filter, mem_univ, true_and]
        omega]
    exact by'
  rcases le_total (gain w p x) (gain w p y) with h | h
  · exact ⟨y,hy,first.trans (mul_le_mul_of_nonneg_left h (by norm_num)),second⟩
  · exact ⟨x,hx,first,second.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2)⟩

/-- Quantitative grouping estimate for the projected opposite pair. Here
`G.endpoint` selects the least expensive member of each consecutive group. -/
theorem Groups.grouped_witness (G : Groups N t r p l) (v : Fin N → ℝ)
    (pos : ∀ i, 0 < v i) (order : Antitone v) :
    ∃ f : Finset (Fin l) → ℝ, 0 < layerMass (p-1) f ∧
      gauge v r ≤ (t : ℝ) * (v ⟨0,G.nonempty⟩ + 4 * gain (v ∘ G.endpoint) p f) := by
  let w := v ∘ G.endpoint
  obtain ⟨f,hf,head,tail⟩ := adjacent_witness w (fun i => pos _) (order.comp_monotone G.ordered)
    G.level G.room
  refine ⟨f,hf,?_⟩
  let A := gain w p f
  let S := ∑ j : Fin l with p ≤ j.val+1, w j ^ 2
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hr : (r : ℝ) ≤ 2 * (p : ℝ) * t := by
    have a : 1*t ≤ p*t := Nat.mul_le_mul_right t G.level
    rw [one_mul] at a
    have h : r ≤ 2*p*t := by rw [Nat.mul_assoc, two_mul]; have := G.high; omega
    exact_mod_cast h
  have root : Real.sqrt ((r : ℝ) * ∑ i : Fin N with r ≤ i.val, v i ^ 2) ≤ 2 * t * A := by
    refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (mul_nonneg (by norm_num) ht) (Real.sqrt_nonneg _),?_⟩
    calc
      _ ≤ 2 * (p : ℝ) * t * (2 * t * S) := mul_le_mul hr
        (G.trailing v (fun i => (pos i).le) order) (sum_nonneg fun _ _ => sq_nonneg _)
        (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) ht)
      _ = (2 * (t : ℝ)) ^ 2 * (p * S) := by ring
      _ ≤ (2 * (t : ℝ)) ^ 2 * A ^ 2 := mul_le_mul_of_nonneg_left tail (sq_nonneg _)
      _ = _ := (mul_pow _ _ _).symm
  have lead := (G.leading v (fun i => (pos i).le) order).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right head _) ht)
  exact (add_le_add lead root).trans_eq (by unfold A w; ring)

/-- Choose the groups from the original gap, without assuming divisibility. -/
theorem pair_witness (k t N : ℕ) (ht : 0 < t) (half : 2*k+t ≤ N)
    (v : Fin N → ℝ) (pos : ∀ i, 0 < v i) (order : Antitone v) :
    ∃ (p l u : ℕ) (G : Groups N t (k+t) p l) (f : Finset (Fin l) → ℝ),
      u < t ∧ l*t+u ≤ N ∧ k = (p-1)*t+u ∧ k+t = p*t+u ∧ 0 < layerMass (p-1) f ∧
      gauge v (k+t) ≤ (t : ℝ) * (v ⟨0,G.nonempty⟩ + 4 * gain (v ∘ G.endpoint) p f) := by
  obtain ⟨p,l,u,G,small,fit,low,high⟩ := group_counts k t N ht half
  obtain ⟨f,hf,h⟩ := G.grouped_witness v pos order
  exact ⟨p,l,u,G,f,small,fit,low,high,hf,h⟩

#check adjacent_witness
#print axioms adjacent_witness
#check Groups.grouped_witness
#print axioms Groups.grouped_witness
#check pair_witness
#print axioms pair_witness
end PartialComposition.Weighted
