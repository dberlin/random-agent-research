import SparsePacking
import SparseScale
import EntropyProfile

namespace LocalAcceptance.Sparse
open Finset Real RestrictionEnvelope
open GrowingBudget (segments cap D Lists Profile Law Packing Eligible CutLaw)
open GrowingBudget.Entropy (q completions)
open scoped Classical
noncomputable section
variable {m r w : ℕ} {G : Program m} {P : Lists m r w} {k : ℝ}
  {s : GrowingBudget.Scale} {E : Finset (Word m)} {f : Fin r → Segment G}

/-- A packed layer supplies actual variations of the very same anchor,
including the white avoidance witness for every coordinate of its mask. -/
theorem packed_anchor {μ : Law P} {R : Finset (Fin r)} (W : Packing μ R s E)
    (hv : valid G (List.ofFn f)) (paths : realizes f P) (σ : Scale)
    (ha : σ.a = W.a) (hu : σ.u = W.c) (hd : σ.v = W.d) :
    ∃ x ∈ P.domain, x ∉ E ∧ rich σ G (colorings G (List.ofFn f)) ((word m).symm x) μ.live := by
  have hpos : 0 < W.anchors := by
    have h := W.margins.pos
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn,zero_mul,zero_mul] at h
    exact (lt_irrefl _) h
  obtain ⟨x,hx⟩ := card_pos.mp (hpos.trans_le W.many)
  obtain ⟨hx,i,hi,hc⟩ := mem_filter.mp hx
  have hmem := μ.marked (W.eligible hx)
  refine ⟨x,hmem,disjoint_left.mp W.outside hx,rich_of_variations hv paths hmem
    (W.size i).1 ((W.size i).2.trans ha.symm) R ?_ (W.members i) (hd.trans_le hc) ?_⟩
  · intro l hl
    apply disjoint_left.mpr
    intro j hj hm
    obtain ⟨y,hy,hs,hne⟩ := μ.varies (W.posterior i x hi j hm)
    exact P.white_avoids hmem (μ.marked hy) hs hne hl hj
  · intro y hy
    exact ⟨μ.marked (W.eligible (W.sub i hy)),(W.same i x hi y hy).2,(W.red i y hy).trans_eq hu.symm⟩

/-- Fix one deletion mask by averaging over the pruned tree. The law's
exceptional set may be any set for this particular live layer. -/
theorem profile_anchor (W : Profile P s E k) (hk : 1 ≤ k)
    (hv : valid G (List.ofFn f)) (paths : realizes f P) (σ : Scale)
    (ha : σ.a = W.a) (hu : σ.u = W.c) (hd : σ.v = W.d) :
    ∃ x ∈ P.domain, x ∉ E ∧ rich σ G (colorings G (List.ofFn f)) ((word m).symm x) W.μ.live := by
  have hp : 1 ≤ D k := by
    have : 0 < k+1 := by linarith
    unfold D; exact Nat.one_le_of_lt (by positivity)
  obtain ⟨R,hr,h⟩ := W.μ.common_mask hp W.full W.root W.G W.nonempty W.sub W.regular
  have bound : W.μ.X.card * W.μ.live.card ≤ 2 * (r+1)^D k * (W.μ.useful R (cap k)).card := by
    rw [mul_assoc]
    exact W.dense.trans (Nat.mul_le_mul_left _ h)
  have ey := W.eligible_bound R bound
  have sy : W.Y R ⊆ W.good := filter_subset _ _
  let U : Eligible W.μ R s E := {
    a := W.a, b := W.b, c := W.c, d := W.d, anchors := W.anchors
    γ := GrowingBudget.Profile.γ k, pos := exp_pos _, live := W.live, Y := W.Y R
    eligible := sy.trans W.marked, outside := W.outside.mono_left sy
    many := fun _ hx => W.fair_size.trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (mem_filter.mp hx).2) (exp_pos _).le)
    red := fun x hx => W.red R hr x (sy hx)
    t := W.t, tpos := W.tpos
    slack := (W.entropy R hr).trans (mul_le_mul_of_nonneg_right
      (sub_le_sub (Nat.cast_le.mpr ey) le_rfl) W.tpos.le)
    margins := W.margins, lower := W.lower, order := W.order, upper := W.upper, ratio := W.ratio }
  exact packed_anchor U.packing hv paths σ ha hu hd

def sizesMatch (k : ℝ) (M : ℕ) (σ : Scale) :=
  let a := ⌊(M:ℝ)/(16*q k^2)⌋₊
  σ.a = a ∧ σ.u = a + ⌊(D k:ℝ)*(8*GrowingBudget.unitCost k M)⌋₊ ∧ σ.v = completions a

theorem regular_anchor {P : Lists m (segments k) w} {f : Fin (segments k) → Segment G}
    (hk : 1 ≤ k) (hs : s.H = cap k) (hm : (2:ℝ)^(32*cap k) ≤ s.p*m)
    (p : GrowingBudget.Partition (segments k)) (hf : p.Full (GrowingBudget.depth k))
    (hr : p.leaves = univ) (W : CutLaw (K := k) P s E p.nodes)
    (T : Finset (Law.Pair m)) (hne : T.Nonempty) (hsub : T ⊆ W.μ.X ×ˢ W.μ.live)
    (hd : W.μ.X.card * W.μ.live.card ≤ 2*T.card)
    (hreg : ∀ a ∈ T, W.μ.Regular a p (GrowingBudget.depth k) (D k))
    (hv : valid G (List.ofFn f)) (paths : realizes f P) (σ : Scale)
    (matchSize : sizesMatch k W.μ.live.card σ) :
    ∃ x ∈ P.domain, x ∉ E ∧ rich σ G (colorings G (List.ofFn f)) ((word m).symm x) W.μ.live := by
  obtain ⟨S,U,hμ,ha,_,hc,hu,_⟩ := W.profile hk hs hm p hf hr p.root_mem T hne hsub hd hreg
  rw [← hμ]
  apply profile_anchor U hk hv paths
  · rw [ha,S.a_eq]; exact matchSize.1
  · rw [hc,S.c_eq,S.a_eq]; exact matchSize.2.1
  · rw [hu,S.a_eq]; exact matchSize.2.2

#print axioms packed_anchor
#print axioms profile_anchor
#print axioms regular_anchor
end
end LocalAcceptance.Sparse
