module
public import ShareLaw

@[expose] public section
namespace PartialComposition.Secret.Linear
open Finset

variable {M T : Type} {m k : ℕ}

namespace Greedy

def factor (v : Finset M) (x : M → Bool) : ℕ :=
  if (∏ j ∈ v, if x j then (1 : ℤ) else -1) = -1 then 1 else 3

def advance (w : Multiset (Finset M × ℕ)) (x : M → Bool) :=
  w.map fun p => (p.1, p.2 * factor p.1 x)

def cost (w : Multiset (Finset M × ℕ)) (x : M → Bool) : ℕ :=
  (w.map fun p => p.2 * factor p.1 x).sum

/-- The given row numbering fixes the binary order on candidate columns. -/
def binary (e : M ≃ Fin m) : Fin (2 ^ m) ≃ (M → Bool) :=
  finFunctionFinEquiv.symm.trans (Equiv.arrowCongr e.symm finTwoEquiv)

def ranked (e : M ≃ Fin m) (w : Multiset (Finset M × ℕ)) (i : Fin (2 ^ m)) :=
  toLex (cost w (binary e i), i)

def pick (e : M ≃ Fin m) (w : Multiset (Finset M × ℕ)) : M → Bool :=
  binary e (ofLex (univ.inf' univ_nonempty (ranked e w))).2

private theorem pick_min (e : M ≃ Fin m) (w : Multiset (Finset M × ℕ)) (x : M → Bool) :
    cost w (pick e w) ≤ cost w x := by
  obtain ⟨i, hi⟩ := (binary e).surjective x
  obtain ⟨j, _, hj⟩ := exists_mem_eq_inf' univ_nonempty (ranked e w)
  have h := inf'_le (ranked e w) (mem_univ i)
  rw [hj] at h
  rw [pick, hj, ← hi]
  exact (Prod.Lex.le_iff.mp h).elim le_of_lt fun p => p.1.le

variable [Fintype M] [DecidableEq M]

def rows (M : Type) [Fintype M] [DecidableEq M] :=
  (univ : Finset M).powerset.erase ∅

def pack (w : Finset M → ℕ) :=
  (rows M).val.map fun v => (v, w v)

def run (e : M ≃ Fin m) : (k : ℕ) → Multiset (Finset M × ℕ) → Fin k → M → Bool
  | 0, _ => Fin.elim0
  | n+1, w =>
    let x := pick e w
    Fin.cons x (run e n (advance w x))

private theorem cost_pack (w : Finset M → ℕ) (x : M → Bool) :
    cost (pack w) x = ∑ v ∈ rows M, w v * factor v x := by
  rw [cost, pack, Multiset.map_map]
  rfl

private theorem advance_pack (w : Finset M → ℕ) (x : M → Bool) :
    advance (pack w) x = pack (fun v => w v * factor v x) := by
  rw [advance, pack, Multiset.map_map]
  rfl

private theorem factor_sum {v : Finset M} (hv : v.Nonempty) :
    ∑ x : M → Bool, factor v x = Fintype.card (M → Bool) * 2 := by
  let s (b : Bool) : ℤ := if b then 1 else -1
  let f (j : M) (b : Bool) := if j ∈ v then s b else 1
  have hz : ∑ x : M → Bool, ∏ j ∈ v, s (x j) = 0 := by
    have he (x : M → Bool) : (∏ j, f j (x j)) = ∏ j ∈ v, s (x j) := by simp [f]
    simp_rw [← he]
    rw [← Fintype.prod_sum (κ := fun _ => Bool) f]
    obtain ⟨j, hj⟩ := hv
    apply prod_eq_zero (mem_univ j)
    simp [f, hj, s]
  have hcast (x : M → Bool) : (factor v x : ℤ) = 2 + ∏ j ∈ v, s (x j) := by
    have h : |∏ j ∈ v, s (x j)| = 1 := by
      rw [abs_prod]
      apply prod_eq_one
      intro j _
      cases x j <;> simp [s]
    change ((if (∏ j ∈ v, s (x j)) = -1 then 1 else 3 : ℕ) : ℤ) = _
    rcases eq_or_eq_neg_of_abs_eq (by simpa using h : |∏ j ∈ v, s (x j)| = |(1 : ℤ)|)
      with e | e <;> norm_num [e]
  apply Int.ofNat_injective
  simp [hcast, sum_add_distrib, hz]

private theorem step (e : M ≃ Fin m) (w : Finset M → ℕ) :
    cost (pack w) (pick e (pack w)) ≤ 2 * ∑ v ∈ rows M, w v := by
  apply Nat.le_of_mul_le_mul_left (c := Fintype.card (M → Bool)) _ Fintype.card_pos
  calc
    _ = ∑ _ : M → Bool, cost (pack w) (pick e (pack w)) := by simp
    _ ≤ ∑ x : M → Bool, cost (pack w) x := sum_le_sum fun x _ => pick_min e _ x
    _ = _ := by
      simp_rw [cost_pack]
      rw [sum_comm, mul_sum, mul_sum]
      refine sum_congr rfl fun v hv => ?_
      have hn := nonempty_iff_ne_empty.mpr (mem_erase.mp hv).1
      rw [← mul_sum, factor_sum hn]
      ac_rfl

private theorem run_bound (e : M ≃ Fin m) (n : ℕ) (w : Finset M → ℕ) :
    (∑ v ∈ rows M, w v * ∏ i, factor v (run e n (pack w) i)) ≤
      2 ^ n * ∑ v ∈ rows M, w v := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    let x := pick e (pack w)
    have h := step e w
    rw [cost_pack] at h
    simp only [run, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, advance_pack, ← mul_assoc]
    refine (ih (fun v => w v * factor v x)).trans ?_
    rw [pow_succ, mul_assoc]
    exact Nat.mul_le_mul_left _ h

end Greedy

open Greedy
variable [Fintype M] [DecidableEq M]

/-- Start every nonempty parity at weight one. At each step minimize the next total
weight over the binary columns, breaking ties by the index induced by `e`. -/
def greedyColumns (e : M ≃ Fin m) (k : ℕ) : Fin k → M → Bool :=
  run e k (pack fun _ => 1)

/-- Reindex the computed columns using any supplied numbering of the output slots. -/
def greedyColumnsEquiv (e : M ≃ Fin m) (t : T ≃ Fin k) : T → M → Bool :=
  greedyColumns e k ∘ t

open scoped Classical

omit [Fintype M] [DecidableEq M] in
private theorem factor_value (v : Finset M) (x : M → Bool) :
    factor v x = if (∏ j ∈ v, sgn (x j)) = -1 then 1 else 3 := by
  have h : (∏ j ∈ v, if x j then (1 : ℤ) else -1) = -1 ↔
      (∏ j ∈ v, sgn (x j)) = -1 := by
    rw [← Int.cast_inj (α := ℝ), Int.cast_prod]
    simp [sgn]
  simp only [factor, h]

private theorem powers {r : ℕ} (hk : 128 * r ≤ k) (hd : 4 ∣ k) :
    2 ^ k * 2 ^ r ≤ (3 : ℕ) ^ (3 * (k / 4)) := by
  let d := k / 4 - 2 * r
  have he := Nat.mul_div_cancel' hd
  rw [← pow_add, show 3 * (k / 4) = 6 * r + 3 * d by omega,
    show k + r = 9 * r + 4 * d by omega, pow_add, pow_add, pow_mul, pow_mul, pow_mul, pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)

/-- Every nonempty row parity of the computed matrix has relative distance at least 1/4. -/
theorem greedyColumns_distance (e : M ≃ Fin m) (hk : 128 * Fintype.card M ≤ k)
    (hd : 4 ∣ k) (_hp : 0 < k) (v : Finset M) (hv : v.Nonempty) :
    k / 4 ≤ #{i | (∏ j ∈ v, sgn (greedyColumns e k i j)) = -1} := by
  let P (i : Fin k) := (∏ j ∈ v, sgn (greedyColumns e k i j)) = -1
  have hsum : (∑ u ∈ rows M, ∏ i, factor u (greedyColumns e k i)) ≤
      2 ^ k * (rows M).card := by
    simpa [greedyColumns] using run_bound e k (fun _ => 1)
  have hcard : (rows M).card ≤ 2 ^ Fintype.card M := by
    simpa only [rows, card_powerset, card_univ] using card_le_card
      (erase_subset (∅ : Finset M) (univ : Finset M).powerset)
  have hm : v ∈ rows M := mem_erase.mpr ⟨hv.ne_empty, mem_powerset.mpr (subset_univ _)⟩
  have hprod : (∏ i, factor v (greedyColumns e k i)) ≤ 3 ^ (3 * (k / 4)) :=
    (single_le_sum (f := fun u => ∏ i, factor u (greedyColumns e k i))
      (fun _ _ => Nat.zero_le _) hm).trans
      (hsum.trans ((Nat.mul_le_mul_left _ hcard).trans (powers hk hd)))
  have hval (i : Fin k) : factor v (greedyColumns e k i) = if ¬ P i then 3 else 1 := by
    rw [factor_value, ite_not]
  simp only [hval, ← prod_filter, prod_const] at hprod
  change k / 4 ≤ #{i | P i}
  apply le_of_not_gt
  intro h
  have hc := card_filter_add_card_filter_not (s := univ) P
  rw [card_univ, Fintype.card_fin] at hc
  have he := Nat.mul_div_cancel' hd
  apply Nat.not_lt_of_ge hprod
  apply Nat.pow_lt_pow_right (by decide)
  refine Nat.lt_of_add_lt_add_left
    (show #{i | P i} + 3 * (k / 4) < #{i | P i} + #{i | ¬ P i} from ?_)
  rw [hc]
  omega

theorem greedyColumnsEquiv_distance [Fintype T] (e : M ≃ Fin m) (t : T ≃ Fin k)
    (hk : 128 * Fintype.card M ≤ Fintype.card T) (hd : 4 ∣ Fintype.card T)
    (hp : 0 < Fintype.card T) (v : Finset M) (hv : v.Nonempty) :
    Fintype.card T / 4 ≤ #{i | (∏ j ∈ v, sgn (greedyColumnsEquiv e t i j)) = -1} := by
  have ht : Fintype.card T = k := by simpa using Fintype.card_congr t
  rw [ht] at hk hd hp ⊢
  refine (greedyColumns_distance e hk hd hp v hv).trans_eq ?_
  apply card_equiv t.symm
  intro i
  constructor <;> intro hi <;> refine mem_filter.mpr ⟨mem_univ _, ?_⟩ <;>
    simpa [greedyColumnsEquiv] using (mem_filter.mp hi).2

/-- The existential form needs no row or slot numbering as additional input. -/
theorem exists_greedy_columns (M T : Type) [Fintype M] [Fintype T]
    (hk : 128 * Fintype.card M ≤ Fintype.card T) (hd : 4 ∣ Fintype.card T)
    (hp : 0 < Fintype.card T) :
    ∃ H : T → M → Bool, ∀ v : Finset M, v.Nonempty →
      Fintype.card T / 4 ≤ #{i | (∏ j ∈ v, sgn (H i j)) = -1} :=
  ⟨_, greedyColumnsEquiv_distance (Fintype.equivFin M) (Fintype.equivFin T) hk hd hp⟩

#check greedyColumns
#check greedyColumnsEquiv
#print axioms greedyColumns
#print axioms greedyColumnsEquiv
#check greedyColumns_distance
#check greedyColumnsEquiv_distance
#print axioms greedyColumns_distance
#print axioms greedyColumnsEquiv_distance
#check exists_greedy_columns
#print axioms exists_greedy_columns
end PartialComposition.Secret.Linear
