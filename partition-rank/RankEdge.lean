module

public import RankParam

@[expose] public section
noncomputable section
namespace PartitionRank.Center
open Classical Finset Probe Contract MvPolynomial Coins GraphWitness

universe w u
variable {X : Type u} {σ F : Type*} [Field F] [Fintype X] [Fintype σ] {k : ℕ}

def loss (k b : ℕ) :=
  (3 * (4096*(b+k+1)*(k+1))) * 2^k + (k+1)*(2^k-1)

def Failure (T : (Slot (Fin k) → X) → MvPolynomial σ F) (b r : ℕ)
    (c : X → Bool) : Prop :=
  ∃ (K : Type w) (_ : Field K) (_ : Infinite K) (ψ : MvPolynomial σ F →+* K),
    Fits (ψ ∘ T) (sides {x | c x = false} {x | c x = true}) r ∧
    ¬ Cost (selector none (some none) (ψ ∘ T)) (2 * (loss k b * r))

/-- First minor detection followed by affine probes, pivot completion and
mixed recovery. `ψ` may be chosen after seeing the entire random cut. -/
theorem one_edge (o : X) (T : (Slot (Fin k) → X) → MvPolynomial σ F)
    (b r : ℕ) (hd : ∀ x, (T x).totalDegree ≤ b) (hr : Fintype.card σ + 1 ≤ r) :
    Rare (Failure.{w} T b r) (Real.exp (-(r:ℝ))) := by
  let N := (k+1)*r
  have hn : Fintype.card (Params k (Fin r) σ) + 1 ≤ N := by
    simp only [Params,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,N,Nat.add_mul,
      Nat.one_mul]
    omega
  have rn : r ≤ N := by unfold N; rw [Nat.add_mul,Nat.one_mul]; omega
  have ht : 16*r < 4096*(b+k+1)*N := by
    have hi := Nat.mul_le_mul_right N (show 4096 ≤ 4096*(b+k+1) by omega)
    omega
  have h := Detect.simultaneous.{max u w} (family (Fin r) T) (b+k) N r
    (degree T b hd) hn ht
  apply h.mono
  · rintro c ⟨K,fieldK,infiniteK,ψ,hcut,no⟩
    obtain ⟨v,hv⟩ := cut_probe o hcut
    obtain ⟨φ,eq⟩ := realize T ψ v
    refine ⟨_,_,φ,?_,?_⟩
    · simp only [eq]; exact hv
    · simp only [eq]
      by_contra! small
      let n := 4096*(b+k+1)*N-1
      obtain ⟨B,hB,matchB⟩ := return_edge (ψ ∘ T) v
        (matrixCompletion (matrix (embed k (Fin r) X K) (probe v) (ψ ∘ T))
          Set.univ Set.univ n (fun U _ V _ dis => small U V dis))
      have cost : Cost B (loss k b * r) := by
        apply hB.mono
        rw [Fintype.card_fin]
        calc
          _ ≤ 3 * (4096*(b+k+1)*N) * 2^k + (k*r+r)*(2^k-1) :=
            Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
              (Nat.mul_le_mul_right _ (by omega))
          _ = _ := by unfold N loss; ring
      apply no
      have e : selector none (some none) B = selector none (some none) (ψ ∘ T) := by
        funext y
        let x := y ∘ some
        by_cases ne : x none = x (some none)
        · change y (some none) = y (some (some none)) at ne
          simp [selector,mark,ne]
        · have hm := matchB x (Set.mem_univ _) (Set.mem_univ _) ne
          change B (fun i => y (some i)) = _ at hm
          simp only [selector,mark,Pi.sub_apply,Function.comp_def,hm]
          rfl
      rw [← e]
      exact cost.selector _ _
  · exact Real.exp_le_exp.mpr (neg_le_neg (by exact_mod_cast rn))

end PartitionRank.Center
end
