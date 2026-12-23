import PacketGap
import PacketTransversal
import QuotientBits
import OverlapExit
import FlatGluing

namespace AffineCoverRank.Flats
open Finset Real
noncomputable section
variable {n w : ℕ} {ι : Type*} [Fintype ι]

/-- Theorem 5′. Subspaces of the quotient are represented by their preimages
above `H`. The maximum is zero for a trivial quotient; a positive maximum has
an explicit attaining subspace. The last inequality is cross-multiplied. -/
theorem residual_overlap (f : Cube n → ℝ) (hf : f ≠ 0) (H : Space n)
    (a : ι → Fin w → Cube n) (b : ι → Cube w) (φ : ι → Cube w → Bool)
    (V : ι → Cube n → ℝ)
    (test : ∀ i x, V i x = if φ i (fun j => dot (a i j) x + b i j) then 1 else 0)
    (p : ι → ℝ) {γ M : ℝ} (hg : 0 < γ) (hm : 1 ≤ M)
    (hp : ∀ i, 0 ≤ p i) (mass : ∑ i, p i = 1)
    (gap : ∀ x, γ ≤ ∑ i, p i * V i x)
    (sparse : ∀ i, 0 < p i → (sp (f * V i) : ℝ) ≤ M) :
    let W := fun i => Submodule.span (ZMod 2) (Set.range (a i))
    let q : ℝ := ((wsupp f).image (tr (inc (perp H)))).card
    let K : ℝ := sp f
    ∃ c : ℝ, 0 ≤ c ∧
      (∀ L : Space n, H ≤ L → meanIntersection H W p L ≤ c * quotientDim H L) ∧
      (c = 0 ∨ ∃ L : Space n, H < L ∧ meanIntersection H W p L = c * quotientDim H L) ∧
      γ ≤ M / q + c * logb 2 q ∧
      (c * logb 2 K ≤ γ / 2 → logb 2 K ≤ logb 2 M + dim H + 1 + logb 2 (1 / γ)) ∧
      (2 ^ (dim H + 1) * M / γ < K → ∃ L : Space n, H < L ∧
        γ * quotientDim H L < 2 * logb 2 K * meanIntersection H W p L) := by
  intro W q K
  obtain ⟨c,hc,cap,sharp⟩ := residual_maximum H W p
  obtain ⟨T,sub,count,sep,rep,size⟩ := packet_transversal (wsupp f) H
  have qeq : (T.card : ℝ) = q := by unfold q; exact_mod_cast count
  have packs : K ≤ 2 ^ dim H * q := by
    rw [← qeq]; unfold K sp; exact_mod_cast size
  have qpos : 0 < q := by
    have ne : (wsupp f).Nonempty := card_pos.mp (Nat.pos_of_ne_zero fun e => hf (zero_of_sp e))
    exact Nat.cast_pos.mpr (card_pos.mpr (ne.image _))
  have qle : q ≤ K := by rw [← qeq]; exact Nat.cast_le.mpr (card_le_card sub)
  have boolean (i x) : V i x = 0 ∨ V i x = 1 := by rw [test]; split <;> simp
  have depends (i x y) (h : x+y ∈ perp (W i)) : V i x = V i y := by
    have e : (fun j => dot (a i j) x + b i j) = fun j => dot (a i j) y + b i j := by
      funext j
      have zero := mem_perp.mp h (a i j) (Submodule.subset_span (Set.mem_range_self j))
      rw [dot_comm,dot_add_right] at zero
      have eq : ∀ r s : ZMod 2, r+s = 0 → r = s := by decide
      rw [eq _ _ zero]
    rw [test,test,e]
  have lower := packet_gap f H T sub rep W V p hp mass boolean depends gap sparse
  have upper := quotient_bits T H W p hp hc sep cap
  have bound : γ ≤ M / q + c * logb 2 q := by
    rw [qeq] at lower upper
    apply le_of_mul_le_mul_right _ qpos
    rw [add_mul,div_mul_cancel₀ _ qpos.ne']
    linarith only [lower,upper]
  exact ⟨c,hc,cap,sharp,bound,overlap_exit H W p qpos qle hm hg hc packs bound sharp⟩

end
end AffineCoverRank.Flats
