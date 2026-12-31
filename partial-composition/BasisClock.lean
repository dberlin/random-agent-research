module

public import BasisDecoder
import all PrefixDirectoryCost

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.RowBasis.Build
open LocalRead Signal ParityPrice.Tariff PrefixRank.Borrow Sweep.SequentialSweep
open Sweep.SequentialSweep.Routing.Uniform
open Sweep.BitTime.Addresses.StageSynthesis.IndexConversion.SequentialArithmetic (Path)
variable {N : ℕ}

private lemma action_bound {m k M : ℕ} (mk : m ≤ k) (hk : 1 ≤ k) (hM : 1 ≤ M) :
    visit k * actions m k M ≤ 2048*k^2*M := by
  have h : actions m k M ≤ 8*k*M := by
    calc
      _ ≤ M*(2*k) + k*(3*M) + M*(3*k) :=
        Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (by omega))
          (Nat.mul_le_mul mk (by omega))) (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by ring
  exact (Nat.mul_le_mul_left _ h).trans_eq (by unfold visit; ring)

lemma build_time (large : 16 ≤ depth N) :
    headerTime N + (build N).2 ≤ 8192 * groups N^2 * 2^labels N := by
  have hk : 1 ≤ groups N := (by decide : 1 ≤ 128).trans (group_bound large).2.1
  have bound := preparation_bound (valid large).le hk
  have calls := action_bound (valid large).le hk (Nat.two_pow_pos (labels N))
  have q : N^2 ≤ 2^labels N :=
    (Nat.pow_le_pow_right (by have := base_size large; omega : 0 < N) (by decide : 2 ≤ 8)).trans
      (label_bound N)
  have size : N^2 ≤ groups N^2 * 2^labels N := q.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have head := (header_run large).2.trans (Nat.mul_le_mul_left 2048 size)
  simp only [build,generateColumns_spec,PrefixRank.Borrow.cache_spec,scan_length]
  rw [Nat.mul_assoc 128] at bound
  rw [Nat.mul_assoc 2048] at calls
  rw [Nat.mul_assoc 8192]
  omega

lemma query_time (large : 16 ≤ depth N) (s : Label N) (r : Fin (2^(groups N-labels N))) :
    (query (build N).1 s r).2 ≤ 32 * groups N^2 := by
  have k := (group_bound large).2.1
  have m := (valid large).le
  rw [(query_spec (valid large) s r).2]
  have a : visit (groups N) ≤ 2 * groups N * groups N := by
    unfold visit
    nlinarith only [Nat.mul_le_mul_right (groups N) k]
  have b : digitCost (labels N) (groups N+1) ≤ 30*groups N := by unfold digitCost; omega
  exact (Nat.add_le_add a (Nat.mul_le_mul_left _ b)).trans_eq (by ring)

/-- The constructive change of basis: a header on binary N, followed by
    the same padded random-access bit model as the greedy prefix directory.
    The inverse bank is computed, not supplied by an oracle. -/
theorem binary_basis (large : 16 ≤ depth N) :
    let d := Nat.log 2 N+1
    let src := Sweep.SequentialSweep.mask d N
    let v := valid large
    ∃ R : Rows v,
      Path headerStep HeaderPC.live (.init (.copy (.go src []))) (headerTime N)
        (.done src (bits N) (groups N) (groups N-labels N) (d-68) (Nat.clog 2 d-1)) ∧
      headerTime N + (build N).2 ≤ 8192 * groups N^2 * 2^labels N ∧
      (∀ i : Fin (labels N), R.row i = decode (build N).1.matrix[i.val]) ∧
      (∀ s r, (query (build N).1 s r).2 ≤ 32 * groups N^2 ∧
        ∀ j : Group N, (query (build N).1 s r).1.val.testBit j.val = (R.pattern s r).val j) ∧
      ∀ b, R.Recovers b ↔ cost v 0 (plan N) ≤ b := by
  refine ⟨rows (valid large),(header_run large).1,build_time large,?_,
    fun s r => ⟨query_time large s r,(query_spec (valid large) s r).1⟩,
    (rows (valid large)).exact_recovery large⟩
  intro i
  rw [built]
  rfl

end PartialComposition.Secret.Linear.RowBasis.Build
