module

public import LinearTurn
public import SharpSum

@[expose] public section
namespace GeodesicConsensus.Reference
open Finset Equiv Real
open scoped Real Classical
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {S : Word I} {r : ℕ}

private def vertexPrice (S : Word I) (f : Word I → Bool) (y : Word I) (b : Bool) : ℝ :=
  let q := Fintype.card (Sites y b)
  let k := (unused S y b).card
  linearPrice q k (q-k) (layerMean (ones y) (credit f b))

private lemma vertex_bound (f : Word I → Bool) (t : Turn S)
    (labels : ∀ y, t.red y = univ.filter fun a => neighbour f t.b y a.val = true) :
    layerMean (ones S) t.charge ≤ vertexPrice S f t.Y t.b := by
  refine (linear_turn f t labels).trans_eq ?_
  have h := unused_sites S t.Y t.b
  obtain ⟨a,d⟩ := site_counts (splitWord S t.Y t.b)
  have k : (unused S t.Y t.b).card = if t.b then t.k else t.q-t.k := by
    rw [← h]; unfold Turn.k Turn.q
    generalize t.b = b at a d ⊢
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
  change _ = linearPrice t.q (unused S t.Y t.b).card (t.q-(unused S t.Y t.b).card)
    (layerMean (ones t.Y) (credit f t.b))
  rw [k]; split
  · rfl
  · have le : t.k ≤ t.q := Nat.le_of_lt t.right
    rw [Nat.sub_sub_self le]; unfold linearPrice
    rw [mul_comm ((t.q-t.k:ℕ):ℝ),add_comm (1/((t.q-t.k:ℕ):ℝ))]

private lemma physical_mean {f : Word I → Bool} {b : Bool} {i : I} {l : List I}
    (band : Band f r 1) (wt : ones S = r+b.toNat) (full : Full (i::l)) (zig : Zig S b (i::l)) :
    layerMean (ones S) (fun s => (deficit f s : ℝ)) ≤ 2 + tour (vertexPrice S f) S b (i::l) := by
  have rem : Remaining S S (i::l) := fun a => iff_of_true (full.2 a) rfl
  obtain ⟨t,_,labels,fees,go⟩ := replay f rem full.1 zig
  have bill (s : Word I) (hs : s ∈ layer I (ones S)) :
      (deficit f s : ℝ) ≤ 2 + ∑ k, (t k).charge s := by
    rw [add_comm,← sub_le_iff_le_add]
    apply Switch.bill t hs
    intro p start ok
    obtain ⟨q,nd,remaining,z,eq⟩ := go s p start ok
    rw [start] at remaining z eq
    have all : Full ((p 0).symm i :: q) := ⟨nd,fun a => (remaining a).mpr rfl⟩
    have loss := band.two_loss ((mem_layer.mp hs).trans wt) all z
    rw [← eq,sub_le_iff_le_add,add_comm]
    exact_mod_cast loss
  have pos : (0:ℝ) < (layer I (ones S)).card := by
    exact_mod_cast card_pos.mpr (show (layer I (ones S)).Nonempty from ⟨S,mem_layer.mpr rfl⟩)
  rw [← fees]
  refine (div_le_div_of_nonneg_right (sum_le_sum bill) pos.le).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,add_div,mul_comm _ (2:ℝ),mul_div_cancel_right₀ _ pos.ne',
    sum_comm,Finset.sum_div]
  exact add_le_add le_rfl (sum_le_sum fun k _ => vertex_bound f (t k).toTurn (labels k))

/-- Theorem 3, odd dimension. No averaging over the choice of starting layer. -/
theorem two_mean {f : Word I → Bool} (band : Band f r 1) (size : Fintype.card I = 2*r+1)
    (b : Bool) : layerMean (r+b.toNat) (fun s => (deficit f s : ℝ)) ≤
      2 + (√π * √((r:ℝ)+1) + 8*(1 + log r)) := by
  obtain ⟨S,hS⟩ := layer_nonempty (J := I) (w := r+b.toNat) (by cases b <;> simp <;> omega)
  have wt := mem_layer.mp hS
  obtain ⟨i,l,full,zig,_,prices⟩ := two_order size wt
  let p := fun c : Bool => fun k : ℕ => linearPrice (r+1) k (r+1-k)
    (layerMean (r+c.toNat) (credit f c))
  have bound := physical_mean band wt full zig
  rw [wt,prices _ p (by intro y c w; unfold vertexPrice p; rw [active size w,w])] at bound
  let A := √(((r+1:ℕ):ℝ)/π)
  have factor : A*π = √π * √((r:ℝ)+1) := by
    unfold A
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity),sq_sqrt (by positivity)]
    push_cast; field_simp
  refine bound.trans (add_le_add le_rfl ?_)
  calc
    _ = ∑ j ∈ range r, (A * (√(((j+1:ℕ):ℝ)*(r-j:ℕ)))⁻¹ +
        2 * (2*(1/((j+1:ℕ):ℝ) + 1/((r-j:ℕ):ℝ)))) := by
      refine sum_congr rfl fun j _ => ?_
      have h := credit_pair size f b
      simp only [p,linearPrice,Nat.add_sub_add_right,A]
      rw [eq_sub_iff_add_eq.mpr h]
      ring
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,← mul_sum,← factor]
      refine add_le_add (mul_le_mul_of_nonneg_left (Split.sharp_sum r) (sqrt_nonneg _)) ?_
      linarith only [Split.rounding_sum r]

end
end GeodesicConsensus.Reference
