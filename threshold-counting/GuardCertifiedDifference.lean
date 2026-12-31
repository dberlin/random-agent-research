module
public import GuardCertifiedClock
public import GuardSparse2List

@[expose] public section
namespace ThresholdCounting.Gcost.CertifiedRows
open Finset Counted Guard7 ProjectionGuard ProjectionGuard.GuardPanel ProjectionGuard.Sparse2 ProductPanel
open scoped Classical
noncomputable section

variable {I J K : Type} (L E : I → J → ℚ) (θ : I → ℚ) (β : K → I → ℚ) (τ : K → ℚ)
    (M U : I → ℕ) (N V : K → ℕ) {d : ℕ}

def adjust (j : I) (α : I → ℝ) (i : I) := α i * M i / M j

/-- The relation on the scaled rows and its pullback on the unscaled
    rows have the same difference support. The `adjust` coefficients are
    proof data, not computed by the algorithm. -/
lemma difference (h : ∀ i, 0 < M i) (s : Finset I) (j : I) (α : I → ℝ) (k : J) :
    realRows (scale E M) j k - ∑ i ∈ s, α i * realRows (scale E M) i k =
      (M j : ℝ) * (realRows E j k - ∑ i ∈ s, adjust M j α i * realRows E i k) := by
  have nz : (M j : ℝ) ≠ 0 := by exact_mod_cast (h j).ne'
  rw [mul_sub,mul_sum]
  refine congrArg₂ (· - ·) ?_ (sum_congr rfl fun i _ => ?_)
  · simp [realRows,scale]
  · simp only [realRows,scale,Rat.cast_mul,Rat.cast_natCast,adjust]
    field_simp

/-- The pin sets are supplied by the same original independent-set keys;
    no new sparsity witness, assignment enumeration, or projection is read. -/
def transport (h : ∀ i, 0 < M i) (H : SparseDiff (realRows L) (realRows E) d) :
    SparseDiff (realRows (scale L M)) (realRows (scale E M)) d where
  pin s := H.pin ⟨s.val,(independent L M h _).mp s.property⟩
  pin_card s := H.pin_card ⟨s.val,(independent L M h _).mp s.property⟩
  sparse s j α hj eq := by
    let t : IndependentSet (realRows L) := ⟨s.val,(independent L M h _).mp s.property⟩
    have dep : realRows L j = ∑ i ∈ t.val, adjust M j α i • realRows L i := by
      funext k
      have orig : realRows (scale L M) j k =
          ∑ i ∈ s.val, α i * realRows (scale L M) i k := by
        conv_lhs => rw [eq,Finset.sum_apply]
        rfl
      rw [Finset.sum_apply]
      have zero := (difference L M h s.val j α k).symm.trans (sub_eq_zero.mpr orig)
      exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left
        (show (M j : ℝ) ≠ 0 by exact_mod_cast (h j).ne'))
    obtain ⟨S,small,off⟩ := H.sparse t j (adjust M j α) hj dep
    refine ⟨S,small,fun k hk hs => ?_⟩
    rw [difference E M h,off k hk hs,mul_zero]

variable [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (H : SparseDiff (realRows L) (realRows E) d) (μ : J → Bool → ℚ) {ε : ℚ} (he : 0 < ε)
    (pos : ∀ i, 0 < M i)

def consumeDifference (p : (I → J → ℚ) × (I → J → ℚ) × (I → ℚ) × (K → I → ℚ) × (K → ℚ))
    (eq : p = (scale L M,scale E M,offset θ M,scale β N,offset τ N)) :=
  sparseList p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 (d:=d)
    (by rw [eq]; exact transport L E M pos H) μ he

def runDifference : Counted (Fin (GuardList.length (K → Bool) ε) → J → Bool) :=
  let p := prepare L E θ β τ M N
  let r := consumeDifference L E θ β τ M N H μ he pos p.val (prepare_val L E θ β τ M N)
  ⟨r.val,p.cost+r.cost⟩

lemma diff_eq :
    let r := sparseList (scale L M) (scale E M) (offset θ M) (scale β N) (offset τ N)
      (transport L E M pos H) μ he
    runDifference L E θ β τ M N H μ he pos = ⟨r.val,(prepare L E θ β τ M N).cost + r.cost⟩ := by
  have eq (p) (h : p = (scale L M,scale E M,offset θ M,scale β N,offset τ N)) :
      consumeDifference L E θ β τ M N H μ he pos p h =
        sparseList (scale L M) (scale E M) (offset θ M) (scale β N) (offset τ N)
          (transport L E M pos H) μ he := by subst p; rfl
  simp only [runDifference,eq]

/-- The sparse-difference extension of the certified guarded clock. -/
theorem certified_difference [Nonempty K] (hb : Valid (L+E) θ M U) (ht : Valid β τ N V)
    (hw : ∀ i b, 0 ≤ μ i b) (total : ∀ i, ∑ b, μ i b = 1) (h1 : ε ≤ 1) :
    let out := runDifference L E θ β τ M N H μ he hb.pos
    0 < GuardList.length (K → Bool) ε ∧
    (∀ j, 0 < wordMass (A:=fun _ : J => Bool) μ (out.val j)) ∧
    (∀ event : (K → Bool) → Bool,
      let f := event ∘ GuardList.answer L E θ β τ
      |eventFrequency (A:=fun _ : J => Bool) out.val f - eventMass (A:=fun _ : J => Bool) μ f| ≤ ε) ∧
    out.cost ≤ fine L E θ β τ M U N V μ ε ^ ((13*exponent7)*2^d) ∧
    out.cost ≤ coarse L E θ β τ M U N V μ ε ^ ((166*exponent7)*2^d) := by
  obtain ⟨nz,supp,acc,cost,_⟩ := sparse_list_clock (scale L M) (scale E M) (offset θ M)
    (scale β N) (offset τ N) (transport L E M hb.pos H) μ hw total he h1
  rw [answer_eq L E θ β τ M N hb.pos ht.pos] at acc
  rw [diff_eq]
  exact ⟨nz,supp,acc,prices L E θ β τ M U N V μ hb ht cost⟩

end
end ThresholdCounting.Gcost.CertifiedRows
