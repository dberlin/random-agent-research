module

public import Codes
public import RepairNP

/- `Run.cost` records hand-assigned operation counts for the greedy code.
   The value and arithmetic bounds are proved separately; the counts are not
   derived from execution in a machine model. -/

@[expose] public section
namespace Multi.GreedyRun
open Finset
open SignedRepair (Run)

variable {L k : ℕ}

/-- Scan all positions, allowing `4*L+1` units per digit for repeated division
    of a base-32 rank. Tuple lookup is charged in the previous-word loop. -/
def matchesRun (x y : Greedy.Word L) : Run ℕ :=
  ⟨(univ.filter fun i => x i = y i).card, 1 + (4*L) * (2*(4*L+1)+1)⟩

/-- Read every previous word, allowing even linear lookup in the cons tuple. -/
def test (prev : Fin k → Greedy.Word L) (r : Fin (32 ^ (4*L))) : Run Bool :=
  let x := finFunctionFinEquiv.symm r
  let checks := fun i => matchesRun x (prev i)
  ⟨decide (∀ i, (checks i).value < L),
    1 + ∑ i, (k + 2 + (checks i).cost)⟩

/-- Filter all ranks. The subsequent minimum costs one more pass at most. -/
def ranks (prev : Fin k → Greedy.Word L) : Run (Finset (Fin (32 ^ (4*L)))) :=
  ⟨univ.filter fun r => (test prev r).value,
    1 + ∑ r, (1 + (test prev r).cost)⟩

theorem ranks_value (prev : Fin k → Greedy.Word L) :
    (ranks prev).value = Greedy.available prev := by
  apply Finset.filter_congr
  intro r _
  exact decide_eq_true_iff

def pick (prev : Fin k → Greedy.Word L) (hk : k < 2 ^ L) : Run (Greedy.Word L) :=
  let a := ranks prev
  have h : a.value.Nonempty := (ranks_value prev).symm ▸ Greedy.available_nonempty prev hk
  ⟨finFunctionFinEquiv.symm (a.value.min' h), a.cost + 32 ^ (4*L) + 1⟩

theorem pick_value (prev : Fin k → Greedy.Word L) (hk : k < 2 ^ L) :
    (pick prev hk).value = Greedy.first prev hk := by
  simp only [pick, ranks_value, Greedy.first]

def words (L : ℕ) : (k : ℕ) → k ≤ 2 ^ L → Run (Fin k → Greedy.Word L)
  | 0, _ => ⟨Fin.elim0, 1⟩
  | k+1, hk =>
    let prev := words L k (Nat.le_of_succ_le hk)
    let next := pick prev.value hk
    ⟨Fin.cons (α := fun _ => Greedy.Word L) next.value prev.value,
      prev.cost + (next.cost + 1)⟩

theorem words_value (hk : k ≤ 2 ^ L) : (words L k hk).value = Greedy.build L k hk := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [words, Greedy.build, pick_value, ih]

private theorem words_cost (hk : k ≤ 2 ^ L) :
    (words L k hk).cost ≤ 1 + k * (10 * (k+1)^2 * (32^(4*L)+1) * (128*L+1)^2) := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
    have h := ih (Nat.le_of_succ_le hk)
    rw [words]
    refine (Nat.add_le_add_right h _).trans ?_
    simp [pick, ranks, test, matchesRun]
    generalize 32 ^ (4 * L) = R
    ring_nf
    omega

/-- Write a one-hot mask by visiting every position-symbol pair. -/
def mask {n : ℕ} (x : CodeWord n) : Run (Finset (CodeBit n)) :=
  ⟨univ.filter fun p => p.2 = x p.1,
    1 + Fintype.card (CodeBit n) * (4*(Nat.log 2 n + 1)+3)⟩

/-- Tabulate every mask, including tuple access and writes. The initial scan
    charges for computing the logarithm and rank limit by doubling. -/
def run (n : ℕ) : Run (Fin n → Finset (CodeBit n)) :=
  let w := words (Nat.log 2 n + 1) n (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  let row := fun v => mask (w.value v)
  ⟨fun v => (row v).value, 24*(n+1) + w.cost + ∑ v, (n + 2 + (row v).cost)⟩

theorem run_value (n : ℕ) : (run n).value = code n := by
  funext v
  simp only [run, words_value, mask, code]

theorem run_cost {n : ℕ} (hn : 2 ≤ n) :
    (run n).cost ≤ 100 * (n+1)^3 * ((2*n)^20 + 1) * (128*(n+1)+1)^2 := by
  have hr := card_codeWord_le hn
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hr
  have hl : Nat.log 2 n + 1 ≤ n + 1 := Nat.add_le_add_right (Nat.log_le_self _ _) _
  have hw := words_cost (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  simp only [run, mask, card_codeBit, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  refine (Nat.add_le_add_right (Nat.add_le_add_left hw _) _).trans ?_
  calc
    _ ≤ 24*(n+1) + (1 + n * (10 * (n+1)^2 * ((2*n)^20+1) * (128*(n+1)+1)^2)) +
        n * (n + 2 + (1 + 128*(n+1) * (4*(n+1)+3))) := by gcongr
    _ ≤ _ := by
      generalize (2*n)^20 = R
      ring_nf
      omega

end Multi.GreedyRun
