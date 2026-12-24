module

public import FreeRate

@[expose] public section
namespace GeodesicConsensus.Growing
open Finset Real Reference
open scoped Classical
noncomputable section

variable {I E K : Type} [Fintype I] [Fintype E] [Fintype K] {u T H : ℕ}

/-- Place the active coordinates and the reserved coordinates in the cube. -/
def pack (e : I ⊕ E ≃ K) (b : Word E) (x : Word I) := Sum.elim x b ∘ e.symm

lemma weight (e : I ⊕ E ≃ K) (b : Word E) (x : Word I) :
    ones (pack e b x) = ones x + ones b := by
  unfold ones
  refine (Equiv.sum_comp e.symm (fun i => (Sum.elim x b i).toNat)).trans ?_
  rw [Fintype.sum_sum_type]; rfl

omit [Fintype E] in
/-- The initial exterior is zero, but any fixed setting can be used during
all inner flips. No comparison between different optimal orders is needed. -/
theorem inside [DecidableEq I] [DecidableEq K] (F : Word K → Bool)
    (e : I ⊕ E ≃ K) (b : Word E) (x : Word I) :
    W (F ∘ pack e b) x ≤ W F (pack e (fun _ => false) x) := by
  let z : Word E := fun _ => false
  have start : Segment F (pack e z x) (pack e z x) (pack e b x) 0 :=
    Segment.free (fun _ _ => rfl)
  unfold W
  refine Finset.sup_le fun q hq => ?_
  have inner : Segment (F ∘ pack e b) x x (walk x q) (changes (F ∘ pack e b) x q) :=
    ⟨q,(mem_orders.mp hq).1,fun _ _ => rfl,rfl,le_rfl⟩
  have paid := (start.trans (Segment.ambient F e z b inner)).finish
  rw [zero_add] at paid
  exact paid

/-- The exterior is as close to balanced as its parity permits. Widen the
inner band to distance 2H so the same argument also covers H = 1. -/
theorem inner_band (F : Word K → Bool) (hf : Consensus F T)
    (dim : Fintype.card K = 2*T+H) (e : I ⊕ E ≃ K) (size : Fintype.card I = 2*u)
    (b : Word E) (bal : ones b = Fintype.card E / 2) (pos : 1 ≤ H) (room : H ≤ u+1) :
    Band (F ∘ pack e b) (u+1-H) (2*H-2) := by
  have total := Fintype.card_congr e
  rw [Fintype.card_sum,size,dim] at total
  constructor
  · intro x hx
    apply hf _ false
    have eq (v : Word K) : dissent v false = ones v := by
      simp [dissent,ones_card,Fintype.card_subtype]
    rw [eq,weight,bal]; omega
  · intro x hx
    apply hf _ true
    have eq (v : Word K) : dissent v true = ones (antipode v) := by
      simp [dissent,ones_card,Fintype.card_subtype,antipode]
    rw [eq]
    have t := ones_opposite (pack e b x)
    rw [weight,bal,dim] at t; omega

/-- A uniform permutation takes each fixed inner start to the uniform
physical layer. Average over inner starts only after using this identity. -/
theorem transfer [DecidableEq K] (e : I ⊕ E ≃ K) (hu : u ≤ Fintype.card I)
    (g : Word K → ℝ) {C : ℝ}
    (each : ∀ a : I ⊕ E ≃ K, layerMean u (fun x => g (pack a (fun _ => false) x)) ≤ C) :
    layerMean u g ≤ C := by
  let z : Word E := fun _ => false
  have hz : ones z = 0 := by simp [ones,z]
  have card : (0:ℝ) < (layer I u).card := Nat.cast_pos.mpr (card_pos.mpr (layer_nonempty hu))
  have mass : (0:ℝ) < Fintype.card (Equiv.Perm K) := by positivity
  apply (mul_le_mul_iff_right₀ mass).mp
  calc
    _ = layerMean (J := I) u (fun x => orbitSum g (pack e z x)) := by
      unfold layerMean
      rw [eq_div_iff card.ne',mul_comm _ ((layer I u).card : ℝ),← nsmul_eq_mul,← sum_const]
      refine sum_congr rfl fun x hx => (orbit_identity g (x := pack e z x) (w := u) ?_).symm
      rw [weight,hz,add_zero,mem_layer.mp hx]
    _ = ∑ σ : Equiv.Perm K, layerMean u (fun x => g (pack (e.trans σ.symm) z x)) := by
      unfold layerMean orbitSum; rw [sum_comm,sum_div]; rfl
    _ ≤ ∑ _σ : Equiv.Perm K, C := sum_le_sum fun σ _ => each (e.trans σ.symm)
    _ = _ := by simp

end
end GeodesicConsensus.Growing
