module

public import ExteriorConeFactors
public import ExteriorConePackedSum
public import ExteriorConeProductError

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Contraction
open Finset Set

/-- At fixed T-power the field and moment have factors 2⁴⁵ each. Keep
signed products through addition; only input replacement costs add here. -/
structure Chunk where
  data : ℕ → Block
  error : ℚ

namespace Chunk

def product (o : ℕ) (f : Field) (g : Moment) : Chunk where
  data i := f.data i * g.data
  error := f.error*(g.norm o + g.error o) + f.norm*g.error o

instance : Zero Chunk := ⟨⟨fun _ => 0, 0⟩⟩
instance : Add Chunk := ⟨fun b c => ⟨fun i => b.data i + c.data i, b.error + c.error⟩⟩

def total (b : ℕ → Chunk) : ℕ → Chunk
  | 0 => 0
  | n+1 => total b n + b n

noncomputable section

def value (p : ℕ → Plane) (u : ℂ) (X z : ℝ) :=
  ∑ i ∈ range 14, cheb X i * (spatial (p i) u 26 z / 2^90)

lemma value_diff (p : ℕ → Plane) (u : ℂ) (X : ℝ) : Differentiable ℝ (value p u X) :=
  Differentiable.fun_sum fun i _ => ((spatial_differentiable (p i) u 26).div_const _).const_mul _

structure Correct (b : Chunk) (o : ℕ) (u : ℂ) (X a x : ℝ) (f : ℝ → ℝ) : Prop where
  diff : DifferentiableAt ℝ f a
  witness : ∃ p : ℕ → Plane, (∀ i < 14, Supports (b.data i) (p i)) ∧
    |atOrder o a x f - atOrder o a x (value p u X)| ≤ (b.error:ℝ)

variable {b c : Chunk} {o : ℕ} {u : ℂ} {X a x : ℝ} {f g : ℝ → ℝ}

lemma product_correct {F : Field} {G : Moment} {r : ℝ}
    (hf : F.Correct u X r) (hg : G.Correct u g) (hd : DifferentiableAt ℝ g a)
    (o : ℕ) (ha : a ∈ Icc (-2.25:ℝ) 3.25) (hx : x ∈ Icc (-2.25:ℝ) 3.25) (hne : x ≠ a) :
    (product o F G).Correct o u X a x (fun z => r*g z) := by
  obtain ⟨p,t,hp,hn,he⟩ := hf.witness
  obtain ⟨q,hq,hb,hg'⟩ := hg.witness
  refine ⟨hd.const_mul _, fun i => p i*q, fun i hi =>
    ⟨(hp i hi).1.mul hq, product_box (hp i hi).2.1 hb⟩, ?_⟩
  let r' := (∑ i ∈ range 14, t i * cheb X i)/2^45
  let g' := fun z => spatial q u 15 z / 2^45
  have eq : value (fun i => p i*q) u X = fun z => r'*g' z := by
    funext z
    simp only [value, r', g', sum_div, sum_mul]
    refine sum_congr rfl fun i hi => ?_
    have h := hp i (mem_range.mp hi)
    rw [spatial_mul h.2.1 hb (F := t i) h.2.2]
    ring
  have hg'd : DifferentiableAt ℝ g' a := ((spatial_differentiable q u 15).div_const _ a)
  obtain ⟨hgn,hge⟩ := hg' o a x ha hx hne
  have h := atOrder_product_error (f' := r') (g' := g') o hne hd hg'd he hn hge hgn
  rw [atOrder_sub o hne (hd.const_mul r) (hg'd.const_mul r')] at h
  rw [eq,product]
  push_cast
  exact h

lemma Correct.zero (o : ℕ) (u : ℂ) (X a x : ℝ) :
    Correct 0 o u X a x (fun _ => 0) := by
  refine ⟨differentiableAt_const _, fun _ => 0, fun _ _ => Supports.zero, ?_⟩
  have he : value (fun _ => 0) u X = fun _ => 0 := by funext; simp [value,spatial_zero]
  rw [he, sub_self, abs_zero]
  change (0:ℝ) ≤ ((0:ℚ):ℝ)
  norm_num

lemma Correct.add (h : b.Correct o u X a x f) (k : c.Correct o u X a x g) (hne : x ≠ a) :
    (b+c).Correct o u X a x (fun z => f z+g z) := by
  obtain ⟨p,hp,ep⟩ := h.witness
  obtain ⟨q,hq,eq⟩ := k.witness
  refine ⟨h.diff.add k.diff, fun i => p i + q i, fun i hi => (hp i hi).add (hq i hi), ?_⟩
  have ev : value (fun i => p i + q i) u X = fun z => value p u X z + value q u X z := by
    funext; simp only [value, spatial_add, add_div, mul_add, sum_add_distrib]
  rw [ev, atOrder_add o hne h.diff k.diff,
    atOrder_add o hne (value_diff p u X a) (value_diff q u X a), add_sub_add_comm]
  change _ ≤ ((b.error+c.error:ℚ):ℝ)
  rw [Rat.cast_add]
  exact (abs_add_le _ _).trans (add_le_add ep eq)

lemma total_correct {B : ℕ → Chunk} {F : ℕ → ℝ → ℝ} {n : ℕ}
    (hne : x ≠ a) (h : ∀ i < n, (B i).Correct o u X a x (F i)) :
    (total B n).Correct o u X a x (fun z => ∑ i ∈ range n, F i z) := by
  induction n with
  | zero => simpa only [range_zero, sum_empty, total] using Correct.zero o u X a x
  | succ n ih =>
    simp only [total, sum_range_succ]
    exact (ih fun i hi => h i (by omega)).add (h n (by omega)) hne

end
end Chunk
end SphericalCovering.AngularLoss.Exterior.C16.Cone.Contraction
