module

public import PacketReplay

@[expose] public section
namespace GeodesicConsensus
open Finset Equiv
open scoped Classical
noncomputable section

namespace Segment
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Best number of changes on the way from the start to the current word,
with no site used twice. Thus the past is summarized by the two words. -/
def credit (f : Word I → Bool) (S x : Word I) : ℕ :=
  ((range (W f S + 1)).filter fun k => Segment f S S x k).sup id

lemma attained (f : Word I → Bool) (S x : Word I) : Segment f S S x (credit f S x) := by
  let T := (range (W f S + 1)).filter fun k => Segment f S S x k
  have ne : T.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),free (by intros; rfl)⟩⟩
  obtain ⟨k,hk,eq⟩ := exists_mem_eq_sup T ne id
  change Segment f S S x (T.sup id)
  rw [eq]; exact (mem_filter.mp hk).2

theorem credit_le (f : Word I → Bool) (S x : Word I) : credit f S x ≤ W f S :=
  (attained f S x).finish

theorem earn {f : Word I → Bool} {S x y : Word I} {m : ℕ} (h : Segment f S x y m) :
    credit f S x + m ≤ credit f S y := by
  have p := (attained f S x).trans h
  exact le_sup (f := id) (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le p.finish),p⟩)

end Segment

namespace Reference.Switch.Packet
variable {I B E K : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
  [Fintype K] [DecidableEq K] {S : Word I} {n a H : ℕ}

/-- Actual physical word at a packet boundary, including the frozen buffers. -/
def assemble (w : (I ⊕ B) ⊕ E ≃ K) (v : Word E) (b : Word B) (x : Word I) : Word K :=
  Sum.elim (Sum.elim x b) v ∘ w.symm

/-- The packet bill with no routing or continuation hypothesis. The two
boundary credits use the original physical start throughout. -/
theorem credit_transfer (F : Word K → Bool) (w : (I ⊕ B) ⊕ E ≃ K)
    (u v : Word E) (b : Word B) (s : Word I) (weight : ones s = ones S)
    {size : Fintype.card B = 2*a} {width : 2 ≤ H} {room : 2*H ≤ a} {j : ℕ}
    (P : Packet S (physical (fun z => F (Sum.elim z v ∘ w.symm)) size width room j) n)
    (chain : P.Chain) :
    let T := assemble w u b s
    let D := physical (fun z => F (Sum.elim z v ∘ w.symm)) size width room j
    conditional S (fun σ => (Segment.credit F T (assemble w v b (P.first ∘ σ)) : ℝ)) s + (n+2 : ℕ) ≤
      ((n+2 : ℕ) : ℝ) * (conditional S P.launch s +
        ∑ k ∈ range (n+1), conditional S ((P.turn k).settingPrice D) s) +
      conditional S (fun σ => (Segment.credit F T (assemble w v (antipode b) (P.last ∘ σ)) : ℝ)) s := by
  intro T D
  let before := fun σ : Perm I => (Segment.credit F T (assemble w v b (P.first ∘ σ)) : ℝ)
  let after := fun σ : Perm I => (Segment.credit F T (assemble w v (antipode b) (P.last ∘ σ)) : ℝ)
  let c : ℝ := (n+2 : ℕ)
  have shift : conditional S before s + c = conditional S (fun σ => before σ + c) s := by
    obtain ⟨τ,rfl⟩ := permuted_word weight.symm
    rw [conditional,conditional]
    simp only [mul_add,sum_add_distrib,← sum_mul,given_mass,one_mul]
  rw [shift]
  apply P.transfer s _ after c (by unfold c; positivity)
  · intro p good works
    have h := Segment.ambient F w u v (success chain good works b)
    dsimp only [before,after,c,T,assemble]
    exact_mod_cast h.earn
  · intro p good
    have h := Segment.ambient F w u v (failure_route chain good b)
    have e := h.earn
    rw [Nat.add_zero] at e
    rw [add_comm c]
    exact add_le_add (Nat.cast_le.mpr e) le_rfl

end Reference.Switch.Packet
end
end GeodesicConsensus
