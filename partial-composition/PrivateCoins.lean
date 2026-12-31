module

public import PrivateTree

@[expose] public section
noncomputable section
namespace PartialComposition.Pattern.Private
open Finset

/-- An arbitrary finite random tape. Bits on one tape need not be independent. -/
structure Coins (A : Type) [Fintype A] where
  mass : A → ℝ
  nonneg : ∀ i, 0 ≤ mass i
  total : ∑ i, mass i = 1

variable {X Y A B : Type} [Fintype A] [Fintype B] {c : ℕ}

namespace Coins
variable (μ : Coins A)

def mean (f : A → ℝ) := ∑ i, μ.mass i * f i

lemma interval {f : A → ℝ} {l r : ℝ} (h : ∀ i, l ≤ f i ∧ f i ≤ r) :
    l ≤ μ.mean f ∧ μ.mean f ≤ r := by
  have m (z : ℝ) : (∑ i, μ.mass i * z) = z := by rw [← sum_mul,μ.total,one_mul]
  exact ⟨(m l).symm.le.trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i).1 (μ.nonneg i)),
    (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i).2 (μ.nonneg i)).trans (m r).le⟩

lemma bounded {f : A → ℝ} (h : ∀ i, |f i| ≤ 1) : |μ.mean f| ≤ 1 :=
  abs_le.mpr (μ.interval fun i => abs_le.mp (h i))

lemma affine (f : A → ℝ) : 2 * μ.mean f - 1 = μ.mean (fun i => 2 * f i - 1) := by
  unfold mean
  simp only [mul_sub,mul_one,sum_sub_distrib,μ.total]
  rw [mul_sum]
  exact congrArg (· - (1:ℝ)) (sum_congr rfl fun _ _ => mul_left_comm ..)

lemma distribute {D : Type} [Fintype D] (g : A → D → ℝ) :
    μ.mean (fun i => ∑ d, g i d) = ∑ d, μ.mean (fun i => g i d) := by
  simp only [mean,mul_sum]
  exact sum_comm

lemma independent (ν : Coins B) (u : A → ℝ) (v : B → ℝ) :
    μ.mean (fun i => ν.mean (fun j => u i * v j)) = μ.mean u * ν.mean v := by
  unfold mean
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end Coins

variable (μ : Coins A) (ν : Coins B) (P : Protocol (X × A) (Y × B) c)

/-- The same tape is reused at all nodes. Independence is between the
    parties, not a resampling assumption on private decisions. -/
def accept (x : X) (y : Y) : ℝ :=
  μ.mean fun i => ν.mean fun j => if P.run (x,i) (y,j) then 1 else 0

lemma accept_range (x : X) (y : Y) : 0 ≤ accept μ ν P x y ∧ accept μ ν P x y ≤ 1 := by
  unfold accept
  apply μ.interval
  intro i
  apply ν.interval
  intro j
  split <;> simp

lemma signed_mean (x : X) (y : Y) : 2 * accept μ ν P x y - 1 =
    μ.mean (fun i => ν.mean fun j => sgn (P.run (x,i) (y,j))) := by
  rw [accept,μ.affine]
  apply congrArg μ.mean
  funext i
  rw [ν.affine]
  apply congrArg ν.mean
  funext j
  cases P.run (x,i) (y,j) <;> norm_num [sgn]

/-- Average the two factors separately. This step uses independent
    private tapes; no factorization assertion about protocols is assumed. -/
theorem bias_expansion : Expansion c (fun x y => 2 * accept μ ν P x y - 1) := by
  obtain ⟨D,inst,small,u,v,hu,hv,e⟩ := P.expansion
  refine ⟨D,inst,small,fun d x => μ.mean fun i => u d (x,i),fun d y => ν.mean fun j => v d (y,j),
    fun d x => μ.bounded (fun i => hu d (x,i)),fun d y => ν.bounded (fun j => hv d (y,j)),?_⟩
  intro x y
  dsimp only at e ⊢
  rw [signed_mean]
  simp_rw [e]
  simp_rw [ν.distribute,μ.distribute]
  exact sum_congr rfl fun d _ => μ.independent ν (fun i => u d (x,i)) (fun j => v d (y,j))

end PartialComposition.Pattern.Private
