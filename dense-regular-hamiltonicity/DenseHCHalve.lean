module

public import DenseHCVote

@[expose] public section

namespace DenseHC.Factor.Pool
open Sample Finset
open scoped Classical

variable {V I : Type} [Fintype V] {a p : ℝ} {r b b' : ℕ} {f : V → I} {E : V → Prop}

def Stable (f : V → I) (E : V → Prop) (p : ℝ) (q : Fin b → V → I) :=
  ∃ σ : Fin b → Equiv.Perm I, ∀ v, ¬ E v → size (fun i => q i v ≠ σ i (f v)) ≤ p * b

def accurate (f : V → I) (E : V → Prop) (a : ℝ) (q : V → I) (σ : Equiv.Perm I) :=
  size (fun v => ¬ E v ∧ q v ≠ σ (f v)) ≤ a * Nat.card V

theorem accurate.full {q : V → I} {σ : Equiv.Perm I} (h : accurate f E a q σ)
    (tiny : size E ≤ a * Nat.card V) : errors q (σ ∘ f) ≤ 2 * a * Nat.card V := by
  have le : errors q (σ ∘ f) ≤ size E + size (fun v => ¬ E v ∧ q v ≠ σ (f v)) :=
    size_union_le fun _ bad => or_iff_not_imp_left.mpr fun out => ⟨out,bad⟩
  unfold accurate at h
  linarith only [le,h,tiny]

theorem count_comm {U : Type} [Fintype U] (P : U → V → Prop) :
    (∑ i, size (P i)) = ∑ v, size (fun i => P i v) := by
  simp_rw [size_sum]; exact sum_comm

variable [Nonempty V] {q : Fin b → V → I}

theorem bad_templates (ap : 0 < a) (pp : 0 < p) (pa : 100 * p ≤ a)
    {σ : Fin b → Equiv.Perm I}
    (h : ∀ v, ¬ E v → size (fun i => q i v ≠ σ i (f v)) ≤ p * b) :
    size (fun i => ¬ accurate f E a (q i) (σ i)) ≤ b / (100 : ℝ) := by
  let P := fun i v => ¬ E v ∧ q i v ≠ σ i (f v)
  have bound (v : V) : size (fun i => P i v) ≤ p * b := by
    by_cases e : E v
    · rw [size_sum]; simp [P,e,ind]; positivity
    · simpa only [P,e,not_false_eq_true,true_and] using h v e
  have le := sum_le_sum (s := univ) fun v _ => bound v
  rw [← count_comm P,sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card] at le
  apply le_of_mul_le_mul_left _ (mul_pos ap (denominator V))
  refine (many (w := fun i => size (P i)) (fun _ => size_nonneg _)
    (fun i bad => (lt_of_not_ge bad).le)).trans (le.trans ?_)
  linarith only [mul_le_mul_of_nonneg_right pa (mul_nonneg
    (Nat.cast_nonneg b : (0 : ℝ) ≤ b) (Nat.cast_nonneg (Nat.card V)))]

variable [Nonempty I]

noncomputable def shrink (s : Fin b' → Fin r → Fin b) (q : Fin b → V → I) (a : ℝ) :=
  fun i => reduce (fun j => q (s i j)) a

theorem halve (ap : 0 < a) (pp : 0 < p) (pa : 100 * p ≤ a) (p1 : p ≤ 1 / 100)
    (large : Large f a) (tiny : size E ≤ a * Nat.card V) (h : Stable f E p q)
    (rp : 0 < r) {s : Fin b' → Fin r → Fin b} (sample : Halves s p) :
    Stable f E p (shrink s q a) := by
  let _ : NeZero r := ⟨rp.ne'⟩
  obtain ⟨σ,ok⟩ := h
  let bad := fun i => ¬ accurate f E a (q i) (σ i)
  let fail := fun (P : Fin b → Prop) i => r / (10 : ℝ) < size (fun j => P (s i j))
  have bound : size (fail bad) ≤ p/2 * b' := sample bad (bad_templates ap pp pa ok)
  have orientable (i : Fin b') : ∃ π : Equiv.Perm I, ¬ fail bad i → ∀ v,
      ¬ fail (fun k => q k v ≠ σ k (f v)) i → shrink s q a i v = π (f v) := by
    by_cases e : fail bad i
    · exact ⟨Equiv.refl _,fun ne => False.elim (ne e)⟩
    let G := fun j => accurate f E a (q (s i j)) (σ (s i j))
    have few : size (fun j => ¬ G j) ≤ Nat.card (Fin r) / (10 : ℝ) := by
      rw [Nat.card_eq_fintype_card,Fintype.card_fin]; exact le_of_not_gt e
    obtain ⟨π,good⟩ := align (q := fun j => q (s i j)) (σ := fun j => σ (s i j)) ap large G few
      (fun _ h => accurate.full h tiny)
    refine ⟨π,fun _ v hv => good v ?_⟩
    rw [Nat.card_eq_fintype_card,Fintype.card_fin]; exact le_of_not_gt hv
  choose π valid using orientable
  refine ⟨π,fun v hv => ?_⟩
  let wrong := fun i => q i v ≠ σ i (f v)
  have small : size wrong ≤ b / (100 : ℝ) := (ok v hv).trans (by
    linarith only [mul_le_mul_of_nonneg_right p1 (Nat.cast_nonneg b)])
  have count := sample wrong small
  have cover : size (fun i => shrink s q a i v ≠ π i (f v)) ≤ size (fail bad) + size (fail wrong) := by
    apply size_union_le
    intro i diff
    exact or_iff_not_imp_left.mpr fun e => Classical.byContradiction fun ne => diff (valid i e v ne)
  change size (fail wrong) ≤ _ at count
  linarith only [count,bound,cover]

omit [Nonempty V] [Nonempty I] in
theorem final_one (p1 : p < 1) {q : Fin 1 → V → I} (h : Stable f E p q) :
    ∃ π : Equiv.Perm I, errors (q 0) (π ∘ f) ≤ size E := by
  obtain ⟨σ,ok⟩ := h
  refine ⟨σ 0,size_mono ?_⟩
  intro v diff
  by_contra outside
  have le := ok v outside
  have one : 1 ≤ size (fun i => q i v ≠ σ i (f v)) := by
    rw [← size_single (0 : Fin 1)]
    exact size_mono fun i hi => hi.symm ▸ diff
  norm_num at le
  exact (not_le_of_gt p1) (one.trans le)

end DenseHC.Factor.Pool
