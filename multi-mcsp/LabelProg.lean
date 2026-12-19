module

public import MachineLang
public import Reduction

@[expose] public section
namespace Multi.Exec
noncomputable section
open Finset Greedy
open scoped Classical

variable {X : Type} {Γ : X → Env} {n L k : X → ℕ}

/-- The minimum is the length of the initial segment strictly below every member. -/
private theorem count_min {b : ℕ} (s : Finset (Fin b)) (hs : s.Nonempty)
    (d : DecidablePred fun j : Fin b => ∀ r ∈ s, j.val < r.val) :
    (@filter _ (fun j : Fin b => ∀ r ∈ s, j.val < r.val) d univ).card = (s.min' hs).val := by
  have he : (@filter _ (fun j : Fin b => ∀ r ∈ s, j.val < r.val) d univ) =
      (univ.filter fun j : Fin b => j.val < (s.min' hs).val) := by
    apply filter_congr
    intro j _
    exact ⟨fun h => h _ (s.min'_mem hs), fun h r hr => lt_of_lt_of_le h (s.min'_le r hr)⟩
  rw [he, Fin.card_filter_val_lt, min_eq_right (s.min' hs).isLt.le]

private abbrev size (L : ℕ) := 32 ^ (4 * L)

/-- Rank chosen given precisely the previously written words. -/
private def rankStep {L k : ℕ} (w : Fin k → Word L) (hk : k < 2 ^ L) : ℕ :=
  ((available w).min' (available_nonempty w hk)).val

private def ranks (L t j : ℕ) : ℕ :=
  if ht : t ≤ 2 ^ L then
    if hj : j < t then (finFunctionFinEquiv (build L t ht ⟨j,hj⟩)).val else 0
  else 0

private theorem ranks_read {L t : ℕ} (ht : t ≤ 2 ^ L) (j : Fin t) :
    ranks L t j.val = (finFunctionFinEquiv (build L t ht j)).val := by
  simp only [ranks, dite_eq_left ht, dite_eq_left j.isLt]

private theorem ranks_shift {L t : ℕ} (ht : t < 2 ^ L) (j : ℕ) :
    ranks L (t+1) (j+1) = ranks L t j := by
  by_cases hj : j < t
  · refine (ranks_read ht (Fin.succ (⟨j,hj⟩ : Fin t))).trans ?_
    refine Eq.trans ?_ (ranks_read ht.le ⟨j,hj⟩).symm
    rw [build, Fin.cons_succ]
  · simp [ranks, hj]

private theorem ranks_step {L t : ℕ} (ht : t < 2 ^ L) :
    ranks L (t+1) 0 = rankStep (build L t ht.le) ht := by
  refine (ranks_read ht (0 : Fin (t+1))).trans ?_
  rw [build, Fin.cons_zero, first, Equiv.apply_symm_apply]
  rfl

private theorem sizeN (hn : N Γ n) (h2 : ∀ x, 2 ≤ n x) :
    N Γ (fun x => size (Nat.log 2 (n x) + 1)) := by
  have higher := ((N.const 2).log hn).add (N.const 1)
  refine (((N.const 5).mul ((N.const 4).mul higher)).pow2
    (((N.const 2).mul hn).pow 20)).congr ?_
  intro x
  unfold size
  rw [pow_mul, show (2 : ℕ)^5 = 32 by decide, min_eq_left]
  simpa only [CodeWord, Fintype.card_fun, Fintype.card_fin] using card_codeWord_le (h2 x)

private theorem digitN (hs : N Γ (fun x => size (L x))) (w : ∀ x, Word (L x))
    (hw : N Γ (fun x => (finFunctionFinEquiv (w x)).val))
    (j : ∀ x, Fin (4 * L x)) (hj : N Γ (fun x => (j x).val)) :
    N Γ (fun x => (w x (j x)).val) := by
  refine ((hw.div (((N.const 5).mul hj).pow2 hs)).mod (N.const 32)).congr ?_
  intro x
  rw [pow_mul (2 : ℕ) 5 (j x).val, show (2 : ℕ)^5 = 32 by decide,
    min_eq_left (Nat.pow_le_pow_right (by decide : 0 < 32) (j x).isLt.le)]
  exact congrArg (fun f : Word (L x) => (f (j x)).val)
    (finFunctionFinEquiv.symm_apply_apply (w x))

private theorem agreementN (hL : N Γ L) (hs : N Γ (fun x => size (L x)))
    (r : ∀ x, Fin (size (L x))) (hr : N Γ (fun x => (r x).val))
    (w : ∀ x, Word (L x)) (hw : N Γ (fun x => (finFunctionFinEquiv (w x)).val)) :
    N Γ (fun x => (agree (finFunctionFinEquiv.symm (r x)) (w x)).card) := by
  let m := fun x => 4 * L x
  have hi := N.idx Γ m
  refine (((N.const 4).mul hL).count (fun x i => finFunctionFinEquiv.symm (r x) i = w x i)
    ?_).congr (by intro x; unfold agree; congr)
  have hc := digitN (L := fun y : Σ x, Fin (m x) => L y.1) (hs.up m)
    (fun y => finFunctionFinEquiv.symm (r y.1))
    ((hr.up m).congr (by intro y; rw [Equiv.apply_symm_apply])) (fun y => y.2) hi
  have hd := digitN (L := fun y : Σ x, Fin (m x) => L y.1) (hs.up m)
    (fun y => w y.1) (hw.up m) (fun y => y.2) hi
  exact (hc.eq hd).congr fun _ => Fin.ext_iff.symm

private theorem availableP (hL : N Γ L) (hs : N Γ (fun x => size (L x))) (hk : N Γ k)
    (w : ∀ x, Fin (k x) → Word (L x)) (port : ℕ)
    (hw : ∀ x j, Γ x port j.val = (finFunctionFinEquiv (w x j)).val)
    (r : ∀ x, Fin (size (L x))) (hr : N Γ (fun x => (r x).val)) :
    P Γ (fun x => r x ∈ available (w x)) := by
  refine (hk.all (fun x j => (agree (finFunctionFinEquiv.symm (r x)) (w x j)).card < L x)
    ?_).congr (by intro x; simp [available])
  exact (agreementN (hL.up k) (hs.up k) (fun y => r y.1) (hr.up k)
    (fun y => w y.1 y.2) ((N.read (port+1) (N.idx Γ k)).congr fun y => hw y.1 y.2)).lt (hL.up k)

private theorem rankStepN (hL : N Γ L) (hs : N Γ (fun x => size (L x))) (hk : N Γ k)
    (w : ∀ x, Fin (k x) → Word (L x)) (port : ℕ)
    (hw : ∀ x j, Γ x port j.val = (finFunctionFinEquiv (w x j)).val)
    (hlt : ∀ x, k x < 2 ^ L x) : N Γ (fun x => rankStep (w x) (hlt x)) := by
  let b := fun x => size (L x)
  let b' := fun y : Σ x, Fin (b x) => b y.1
  refine (hs.count (fun x j => ∀ r ∈ available (w x), j.val < r.val) ?_).congr
    (fun x => count_min _ (available_nonempty (w x) (hlt x)) _)
  apply (hs.up b).all (fun y r => r ∈ available (w y.1) → y.2.val < r.val)
  have hr := N.idx (ext Γ b) b'
  exact (availableP ((hL.up b).up b') ((hs.up b).up b') ((hk.up b).up b')
    (fun y => w y.1.1) (port+2) (fun y => hw y.1.1) (fun y => y.2) hr).imp
    (((N.idx Γ b).up b').lt hr)

private theorem buildN (hn : N Γ n) (hL : N Γ L) (hs : N Γ (fun x => size (L x)))
    (hle : ∀ x, n x ≤ 2 ^ L x) (i : ∀ x, Fin (n x)) (hi : N Γ (fun x => (i x).val)) :
    N Γ (fun x => (finFunctionFinEquiv (build (L x) (n x) (hle x) (i x))).val) := by
  let prev := fun x => ranks (L x)
  have ht (y : Σ x, Fin (n x)) : y.2.val < 2 ^ L y.1 := y.2.isLt.trans_le (hle y.1)
  refine (hn.tab hs hi prev (by simp [prev, ranks])
    (fun x t => ranks_shift (ht ⟨x,t⟩)) ?_ ?_).congr (fun x => ranks_read (hle x) (i x))
  · intro x t
    rw [show prev x (t.val+1) 0 = _ from ranks_step (ht ⟨x,t⟩)]
    exact (Fin.isLt _).le
  · let f := fun y : Σ x, Fin (n x) => y.1
    let v := fun y : Σ x, Fin (n x) => prev y.1 y.2.val
    let u := fun y : Σ x, Fin (n x) => fun _ : ℕ => y.2.val
    have tk : N (stepEnv Γ prev n) (fun y => y.2.val) := N.read 0 (N.const 0)
    exact (rankStepN (((hL.pull f).push v).push u) (((hs.pull f).push v).push u) tk
      (fun y => build _ _ (ht y).le) 1 (fun y => ranks_read (ht y).le) ht).congr
      fun y => (ranks_step (ht y)).symm

/-- One-hot membership using the actual greedy tuple and the flattened coordinate. -/
theorem labelBit (hn : N Γ n) (h2 : ∀ x, 2 ≤ n x)
    (i : ∀ x, Fin (n x)) (hi : N Γ (fun x => (i x).val))
    (c : ∀ x, CodeBit (n x)) (hc : N Γ (fun x => index (c x))) :
    P Γ (fun x => c x ∈ code (n x) (i x)) := by
  let len := fun x => Nat.log 2 (n x) + 1
  have hl : N Γ len := ((N.const 2).log hn).add (N.const 1)
  have hs := sizeN hn h2
  have hj : N Γ (fun x => (c x).1.val) := (hc.div (N.const 32)).congr
    (by intro x; unfold index; omega)
  have ha : N Γ (fun x => (c x).2.val) := (hc.mod (N.const 32)).congr
    (by intro x; unfold index; omega)
  have hle (x) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n x)).le
  have hd := digitN (L := len) hs (fun x => build _ _ (hle x) (i x))
    (buildN hn hl hs hle i hi) (fun x => (c x).1) hj
  exact (ha.eq hd).congr (by intro x; simp [code, Fin.ext_iff, len])

end
end Multi.Exec
