import SparseOwners
import SparseLayers
import RegularPairs
import UsableArithmetic

namespace LocalAcceptance.Sparse
open Finset Filter Real RestrictionEnvelope
open GrowingBudget (segments cap Lists)
open scoped Classical
noncomputable section
variable {m w K B L d C : ℕ} {G : Program m} {k : ℝ}

/-- The numerical range in which a layer will actually be used. -/
def middle (k : ℝ) (B L M : ℕ) :=
  B*L ≤ M ∧ M ≤ 2*ceiling k B*L ∧ GrowingBudget.Entropy.q k^32 ≤ 2*(M:ℝ)

theorem in_middle (s : GrowingBudget.Scale) (M : ℕ)
    (hlo : (amplification k B:ℝ)*L ≤ s.p*m) (hhi : s.p*m ≤ (2:ℝ)^rounds k * (amplification k B*L))
    (hL : 0 < L) (hl : s.p*m/2 ≤ M) (hu : (M:ℝ) ≤ 2*s.p*m) : middle k B L M := by
  obtain ⟨hsize,hb,_⟩ := large_enough s hlo hL
  refine ⟨?_,?_,?_⟩
  · exact_mod_cast (show (B:ℝ)*L ≤ M by linarith only [hb,hl])
  · unfold ceiling
    exact_mod_cast (show (M:ℝ) ≤ 2*((2:ℝ)^rounds k * amplification k B)*L by linarith only [hhi,hu])
  · rw [GrowingBudget.Entropy.q_pow]; linarith only [hsize,hl]

/-- If the expected number of successful anchors were too small, take
*exactly those anchors* as the exceptional set for each live set. The
same restricted law still produces another anchor outside that set. -/
theorem positive_mass (hk : 1 ≤ k) (hK : (K:ℝ) ≤ k) (hm : 0 < m) (hL : 0 < L)
    (room : ceiling k B*L ≤ m) (P : Lists m (segments k) (width K m (segments k)))
    (hne : P.domain.Nonempty) (hdef : log ((2:ℝ)^m / P.domain.card) ≤ (4*(segments k:ℝ)+1)*L)
    {f : Fin (segments k) → Segment G} (hv : valid G (List.ofFn f)) (paths : realizes f P)
    (σ : ℕ → Scale) (good : ∀ M, middle k B L M →
      usable (σ M) m d L (ceiling k B) C (invRate k) P.domain.card M (colorings G (List.ofFn f)).card ∧
      sizesMatch k M (σ M)) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ (P.domain.card:ℝ) < invRate k * sample θ univ.toList
      (fun F => ((counted P f d L (ceiling k B) C (invRate k) σ F).card:ℝ)) := by
  obtain ⟨p,hf,hroot,_,_,hp⟩ := GrowingBudget.Partition.balanced k
  rw [ceiling,mul_assoc] at room
  obtain ⟨s,hs,hlo,hhi,hc⟩ := sparse_scale hk hm P hne p.nodes hp
    (Nat.mul_pos (amplification_pos k B) hL) room
  obtain ⟨size,_,loss⟩ := large_enough s hlo hL
  refine ⟨s.p,s.pos.le,s.le_one,?_⟩
  by_contra! he
  let E := counted P f d L (ceiling k B) C (invRate k) σ
  obtain ⟨F,W,hF⟩ := indexed_cut hk hm P hne p.nodes s hc size (cut_width s hk hK size)
    (hdef.trans loss) E he
  obtain ⟨T,ht,hsub,hdense,hreg⟩ := W.regular_pairs hk hm hf hroot
  have mid := in_middle s W.μ.live.card hlo hhi hL W.lo W.hi
  obtain ⟨hu,hsz⟩ := good W.μ.live.card mid
  obtain ⟨x,hx,hout,hrich⟩ := regular_anchor hk hs size p hf hroot W T ht hsub hdense hreg hv paths
    (σ W.μ.live.card) hsz
  apply hout
  change x ∈ counted P f d L (ceiling k B) C (invRate k) σ F
  rw [← hF,counted,ite_eq_left hu]
  exact mem_filter.mpr ⟨hx,hrich⟩

/-- The scale chosen for a cardinality is independent of the live set,
the exterior word, the coloring, and the anchor. -/
theorem of_arithmetic (hk : 1 ≤ k) (hK : (K:ℝ) ≤ k) (hm : max (K+2) 2 ≤ m)
    (hL : Nat.clog 2 G.size + Nat.clog 2 m ≤ L) (room : ceiling k B*L ≤ m)
    (arith : ∀ M n colors : ℕ,
      2^m ≤ (G.size*G.size*(width K m (segments k)+1))^(segments k)*n*2^L →
      colors ≤ 2^segments k → middle k B L M →
      ∃ s, usable s m d L (ceiling k B) C (invRate k) n M colors ∧ sizesMatch k M s) :
    SparseEstimate G K (segments k) (invRate k) L (ceiling k B) d C := by
  intro p hp hv Y hne hy hsize
  obtain ⟨f,rfl,hf⟩ := index_schedule hp
  obtain ⟨P,dom,paths⟩ := actual_lists hf hy
  have hc : P.domain.card = Y.card := by rw [dom,card_image_of_injective _ (word m).injective]
  have hP : P.domain.Nonempty := by rw [dom]; exact hne.image _
  have hL' : 0 < L := by
    have := Nat.clog_pos (by decide : 1 < 2) (show 1 < m by omega)
    omega
  have hdef : log ((2:ℝ)^m/P.domain.card) ≤ (4*(segments k:ℝ)+1)*L := by
    rw [hc]; exact schedule_loss (by omega : K+2 ≤ m) hL (card_pos.mpr hne) hsize
  have hcolors : (colorings G (List.ofFn f)).card ≤ 2^segments k := by
    simpa using coloring_count (G := G) (List.ofFn f)
  have chooseLayer (M : ℕ) : ∃ s, middle k B L M →
      usable s m d L (ceiling k B) C (invRate k) P.domain.card M (colorings G (List.ofFn f)).card ∧
      sizesMatch k M s := by
    by_cases h : middle k B L M
    · rw [hc]
      obtain ⟨s,hs⟩ := arith M _ _ hsize hcolors h
      exact ⟨s,fun _ => hs⟩
    · exact ⟨⟨M,0,0,0,0,0,0,0⟩,fun hm => (h hm).elim⟩
  choose σ good using chooseLayer
  obtain ⟨θ,hθ,hθ',h⟩ := positive_mass hk hK (by omega : 0 < m) hL' room P hP hdef hv paths σ good
  rw [sample_pairs dom,hc] at h
  exact ⟨θ,σ,hθ,hθ',h⟩

/-- Uniform sparse variation estimate. All constants, including the
Bernoulli mass loss and the number of segments, precede the program. -/
theorem sparse_estimates (K : ℕ) :
    ∃ H D J C : ℕ, 0 < H ∧ 2*H ≤ J ∧ 7 ≤ D ∧ 4096 ≤ C ∧ 16*C ≤ D ∧
      ∃ r q : ℕ, 0 < r ∧ 0 < q ∧ ∀ᶠ m : ℕ in atTop, ∀ (G : Program m) (L : ℕ),
        G.deadline ≤ K*m → Nat.clog 2 G.size + Nat.clog 2 m ≤ L → J*L ≤ m →
        SparseEstimate G K r q L H (m/D) C := by
  let k := (K:ℝ)+1
  have hk : 1 ≤ k := by unfold k; linarith [Nat.cast_nonneg (α := ℝ) K]
  obtain ⟨D,C,B,T,hD,hC,hDC,arith⟩ := usable_arithmetic K
  let H := ceiling k B
  let J := (T+2)*H
  have hh : 0 < H := Nat.mul_pos (by positivity) (amplification_pos k B)
  have hj : 2*H ≤ J := Nat.mul_le_mul_right _ (by omega : 2 ≤ T+2)
  refine ⟨H,D,J,C,hh,hj,hD,hC,hDC,segments k,invRate k,by unfold segments; positivity,
    by unfold invRate; positivity,?_⟩
  filter_upwards [eventually_ge_atTop (max (K+2) 2)] with m hm G L _ hL hroom
  have room : H*L ≤ m := (Nat.mul_le_mul_right L (show H ≤ J by omega)).trans hroom
  have room' : T*(H*L) ≤ m := by
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right L (Nat.mul_le_mul_right H (Nat.le_add_right T 2))).trans hroom
  apply of_arithmetic hk (show (K:ℝ) ≤ k by unfold k; linarith) hm hL room
  intro M n colors hn hc mid
  exact arith m L M n colors G.size H hm hL hn hc mid.1 mid.2.1 room' mid.2.2

#print axioms positive_mass
#print axioms of_arithmetic
#print axioms sparse_estimates
end
end LocalAcceptance.Sparse
