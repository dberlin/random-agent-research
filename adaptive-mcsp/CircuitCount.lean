module

public import BoxTheorem
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Quotient
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section
namespace AdaptiveMCSP
open Finset Classical
noncomputable section

/-!
# Circuit Counting and Shared-Prefix `p`-Box Upper Bounds

This file formalizes Section 2 ("Counting and upper bounds") of `Paper.typ`:
1. Duplicate-free acyclic DAGs with `m!` gate-permutation symmetry, giving
   `Fintype.card (DAGClass b m) * m.factorial ≤ (3 * (b + m) ^ 2) ^ m`.
2. Explicit finite upper bounds on `|A_a|` (the number of distinct Boolean
   functions `f : D → Bool` with `Cost S a {f}` for a finite bank `S`),
   both in sharp factorial-sum form and in closed form
   `3 * 3 ^ b * 9 ^ a * (b + a) ^ (a + 1)` (giving `log |A_a| ≤ (a + 1) log(b + a) + O(a)`
   when `b ≤ a`), specialized also to `addressBank X Y w u P`.
3. The shared-prefix `p`-box cover upper bound: grouping circuits of size `≤ s`
   by their first `j` gates (up to gate relabeling) yields a cover of `A_s` by
   `p`-boxes inside `A_{j + p * (s - j) + c_p}` using at most the prefix-type
   count plus the short-circuit singleton count.
-/

/-! ## Section 1: Gates, Relabeling, and Duplicate-Free Acyclic DAGs -/

/-- A single gate specification referencing `b` fixed inputs and `m` internal gates. -/
inductive Gate (b m : ℕ) where
  | conj : (Fin b ⊕ Fin m) → (Fin b ⊕ Fin m) → Gate b m
  | disj : (Fin b ⊕ Fin m) → (Fin b ⊕ Fin m) → Gate b m
  | neg : (Fin b ⊕ Fin m) → Gate b m
  deriving DecidableEq

/-- Equivalence used to compute the exact cardinality of `Gate b m`. -/
def gateEquiv (b m : ℕ) :
    Gate b m ≃
      ((Fin b ⊕ Fin m) × (Fin b ⊕ Fin m)) ⊕
      ((Fin b ⊕ Fin m) × (Fin b ⊕ Fin m)) ⊕
      (Fin b ⊕ Fin m) where
  toFun
    | .conj u v => Sum.inl (u, v)
    | .disj u v => Sum.inr (Sum.inl (u, v))
    | .neg u => Sum.inr (Sum.inr u)
  invFun
    | Sum.inl (u, v) => .conj u v
    | Sum.inr (Sum.inl (u, v)) => .disj u v
    | Sum.inr (Sum.inr u) => .neg u
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (⟨_, _⟩ | ⟨_, _⟩ | _) <;> rfl

instance instFintypeGate (b m : ℕ) : Fintype (Gate b m) :=
  Fintype.ofEquiv _ (gateEquiv b m).symm

theorem card_gate (b m : ℕ) : Fintype.card (Gate b m) = 2 * (b + m) ^ 2 + (b + m) := by
  rw [Fintype.card_congr (gateEquiv b m)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

theorem card_gate_le (b m : ℕ) : Fintype.card (Gate b m) ≤ 3 * (b + m) ^ 2 := by
  rw [card_gate]
  have h : b + m ≤ (b + m) ^ 2 := by
    rw [sq]
    exact Nat.le_mul_self (b + m)
  omega

/-- Predicate indicating that gate `g` directly references internal gate `j`. -/
def UsesGate {b m : ℕ} : Gate b m → Fin m → Prop
  | .conj u v, j => u = Sum.inr j ∨ v = Sum.inr j
  | .disj u v, j => u = Sum.inr j ∨ v = Sum.inr j
  | .neg u, j => u = Sum.inr j

/-- Apply a gate-index permutation `σ` to the wire references of a gate, fixing inputs. -/
def mapGate {b m : ℕ} (σ : Equiv.Perm (Fin m)) : Gate b m → Gate b m
  | .conj u v => .conj (Sum.map id σ u) (Sum.map id σ v)
  | .disj u v => .disj (Sum.map id σ u) (Sum.map id σ v)
  | .neg u => .neg (Sum.map id σ u)

theorem mapGate_one {b m : ℕ} (g : Gate b m) : mapGate 1 g = g := by
  cases g with
  | conj u v => cases u <;> cases v <;> rfl
  | disj u v => cases u <;> cases v <;> rfl
  | neg u => cases u <;> rfl

theorem mapGate_mul {b m : ℕ} (σ τ : Equiv.Perm (Fin m)) (g : Gate b m) :
    mapGate (σ * τ) g = mapGate σ (mapGate τ g) := by
  cases g with
  | conj u v => cases u <;> cases v <;> rfl
  | disj u v => cases u <;> cases v <;> rfl
  | neg u => cases u <;> rfl

theorem mapGate_injective {b m : ℕ} (σ : Equiv.Perm (Fin m)) :
    Function.Injective (mapGate (b := b) σ) := by
  intro g₁ g₂ h
  have := congrArg (mapGate σ⁻¹) h
  simpa [← mapGate_mul, mapGate_one] using this

theorem usesGate_mapGate {b m : ℕ} (σ : Equiv.Perm (Fin m)) {g : Gate b m} {j : Fin m}
    (h : UsesGate g j) : UsesGate (mapGate σ g) (σ j) := by
  cases g with
  | conj u v =>
    rcases h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  | disj u v =>
    rcases h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  | neg u =>
    cases h
    rfl

theorem mapGate_eq_self_of_usesGate {b m : ℕ} (σ : Equiv.Perm (Fin m)) {g : Gate b m}
    (h : ∀ j, UsesGate g j → σ j = j) : mapGate σ g = g := by
  cases g with
  | conj u v =>
    simp only [mapGate]
    congr 1
    · cases u with
      | inl _ => rfl
      | inr j => exact congrArg Sum.inr (h j (Or.inl rfl))
    · cases v with
      | inl _ => rfl
      | inr j => exact congrArg Sum.inr (h j (Or.inr rfl))
  | disj u v =>
    simp only [mapGate]
    congr 1
    · cases u with
      | inl _ => rfl
      | inr j => exact congrArg Sum.inr (h j (Or.inl rfl))
    · cases v with
      | inl _ => rfl
      | inr j => exact congrArg Sum.inr (h j (Or.inr rfl))
  | neg u =>
    simp only [mapGate]
    congr 1
    cases u with
    | inl _ => rfl
    | inr j => exact congrArg Sum.inr (h j rfl)

/-- Relabel all internal gates of a circuit `C` by permutation `σ`. -/
def relabel {b m : ℕ} (σ : Equiv.Perm (Fin m)) (C : Fin m → Gate b m) : Fin m → Gate b m :=
  fun i => mapGate σ (C (σ.symm i))

theorem relabel_one {b m : ℕ} (C : Fin m → Gate b m) : relabel 1 C = C := by
  funext i
  exact mapGate_one (C i)

theorem relabel_mul {b m : ℕ} (σ τ : Equiv.Perm (Fin m)) (C : Fin m → Gate b m) :
    relabel (σ * τ) C = relabel σ (relabel τ C) := by
  funext i
  simp [relabel, mapGate_mul, ← Equiv.Perm.inv_def, mul_inv_rev]

theorem relabel_apply {b m : ℕ} (σ : Equiv.Perm (Fin m)) (C : Fin m → Gate b m) (i : Fin m) :
    relabel σ C (σ i) = mapGate σ (C i) := by
  simp [relabel]

theorem relabel_injective {b m : ℕ} (σ : Equiv.Perm (Fin m)) {C : Fin m → Gate b m}
    (hC : Function.Injective C) : Function.Injective (relabel σ C) := by
  intro i₁ i₂ h
  have h1 := mapGate_injective σ h
  have h2 := hC h1
  exact σ.symm.injective h2

/-- A circuit is topologically ordered if every gate only references strictly earlier gates. -/
def IsTopo {b m : ℕ} (C : Fin m → Gate b m) : Prop :=
  ∀ i j : Fin m, UsesGate (C i) j → j.val < i.val

/-- A circuit is acyclic if some gate relabeling makes it topologically ordered. -/
def IsAcyclic {b m : ℕ} (C : Fin m → Gate b m) : Prop :=
  ∃ σ : Equiv.Perm (Fin m), IsTopo (relabel σ C)

theorem isAcyclic_of_isTopo {b m : ℕ} {C : Fin m → Gate b m} (h : IsTopo C) : IsAcyclic C :=
  ⟨1, by simpa [relabel_one] using h⟩

theorem isAcyclic_relabel {b m : ℕ} (τ : Equiv.Perm (Fin m)) {C : Fin m → Gate b m}
    (h : IsAcyclic C) : IsAcyclic (relabel τ C) := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨σ * τ⁻¹, ?_⟩
  rw [← relabel_mul, mul_assoc, inv_mul_cancel, mul_one]
  exact hσ

/-- Key symmetry-breaking lemma (Paper.typ Section 2): no nonidentity gate permutation
preserves an acyclic duplicate-free circuit. -/
theorem relabel_eq_self_imp_eq_one {b m : ℕ} {C : Fin m → Gate b m}
    (hacyc : IsAcyclic C) (hinj : Function.Injective C) {σ : Equiv.Perm (Fin m)}
    (hfix : relabel σ C = C) : σ = 1 := by
  obtain ⟨τ, hτ⟩ := hacyc
  have key : ∀ n : ℕ, ∀ i : Fin m, (τ i).val = n → σ i = i := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i hi
      have hmap : mapGate σ (C i) = C i := by
        apply mapGate_eq_self_of_usesGate
        intro j hj
        have hlt : (τ j).val < (τ i).val := by
          have huse : UsesGate (relabel τ C (τ i)) (τ j) := by
            rw [relabel_apply]
            exact usesGate_mapGate τ hj
          exact hτ (τ i) (τ j) huse
        exact ih (τ j).val (hi ▸ hlt) j rfl
      have heq : C (σ i) = C i := by
        have h1 : relabel σ C (σ i) = C (σ i) := congrFun hfix (σ i)
        rw [relabel_apply, hmap] at h1
        exact h1.symm
      exact hinj heq
  exact Equiv.ext fun i => key (τ i).val i rfl

/-- Acyclic duplicate-free circuits on `m` gates with `b` inputs. -/
abbrev ValidDAG (b m : ℕ) := { C : Fin m → Gate b m // IsAcyclic C ∧ Function.Injective C }

/-- Equivalence of valid DAGs up to relabeling internal gates (fixing inputs). -/
def dagSetoid (b m : ℕ) : Setoid (ValidDAG b m) where
  r C₁ C₂ := ∃ σ : Equiv.Perm (Fin m), relabel σ C₁.1 = C₂.1
  iseqv :=
    { refl := fun C => ⟨1, relabel_one C.1⟩
      symm := by
        rintro C₁ C₂ ⟨σ, hσ⟩
        refine ⟨σ⁻¹, ?_⟩
        rw [← hσ, ← relabel_mul, inv_mul_cancel, relabel_one]
      trans := by
        rintro C₁ C₂ C₃ ⟨σ, hσ⟩ ⟨τ, hτ⟩
        exact ⟨τ * σ, by rw [relabel_mul, hσ, hτ]⟩ }

/-- Isomorphism classes of acyclic duplicate-free `m`-gate DAGs with `b` inputs. -/
abbrev DAGClass (b m : ℕ) := Quotient (dagSetoid b m)

/-- Exact factorial upper bound on isomorphism classes of valid `m`-gate DAGs:
`|DAGClass b m| * m! ≤ (2 * (b + m)^2 + (b + m))^m`. -/
theorem card_dagClass_mul_factorial_le (b m : ℕ) :
    Fintype.card (DAGClass b m) * m.factorial ≤ (2 * (b + m) ^ 2 + (b + m)) ^ m := by
  let rep : DAGClass b m → ValidDAG b m := Quotient.out
  let φ : DAGClass b m × Equiv.Perm (Fin m) → (Fin m → Gate b m) :=
    fun p => relabel p.2 (rep p.1).1
  have hinj : Function.Injective φ := by
    rintro ⟨q₁, σ₁⟩ ⟨q₂, σ₂⟩ h
    dsimp only [φ] at h
    have heq_rel : relabel (σ₂⁻¹ * σ₁) (rep q₁).1 = (rep q₂).1 := by
      rw [relabel_mul, h, ← relabel_mul, inv_mul_cancel, relabel_one]
    have hq : q₁ = q₂ := by
      have hr : (dagSetoid b m).r (rep q₁) (rep q₂) := ⟨σ₂⁻¹ * σ₁, heq_rel⟩
      rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
      exact Quotient.sound hr
    subst hq
    have hfix : relabel (σ₂⁻¹ * σ₁) (rep q₁).1 = (rep q₁).1 := heq_rel
    have hone : σ₂⁻¹ * σ₁ = 1 :=
      relabel_eq_self_imp_eq_one (rep q₁).2.1 (rep q₁).2.2 hfix
    have hσ : σ₁ = σ₂ := (eq_of_inv_mul_eq_one hone).symm
    exact Prod.ext rfl hσ
  have hcard := Fintype.card_le_of_injective φ hinj
  rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_fin, card_gate] at hcard
  exact hcard

theorem card_dagClass_mul_factorial_le_three (b m : ℕ) :
    Fintype.card (DAGClass b m) * m.factorial ≤ (3 * (b + m) ^ 2) ^ m := by
  refine (card_dagClass_mul_factorial_le b m).trans ?_
  apply Nat.pow_le_pow_left
  have h := card_gate_le b m
  rw [card_gate] at h
  exact h

theorem card_dagClass_le_div (b m : ℕ) :
    Fintype.card (DAGClass b m) ≤ (3 * (b + m) ^ 2) ^ m / m.factorial := by
  exact (Nat.le_div_iff_mul_le (Nat.factorial_pos m)).mpr
    (card_dagClass_mul_factorial_le_three b m)

theorem card_dagClass_zero (b : ℕ) : Fintype.card (DAGClass b 0) = 1 := by
  have hsub : Subsingleton (DAGClass b 0) := by
    constructor
    intro q₁ q₂
    induction q₁ using Quotient.ind with
    | _ C₁ =>
      induction q₂ using Quotient.ind with
      | _ C₂ =>
        apply Quotient.sound
        refine ⟨1, ?_⟩
        funext i
        exact Fin.elim0 i
  have hne : Nonempty (DAGClass b 0) := by
    refine ⟨Quotient.mk (dagSetoid b 0) ⟨Fin.elim0, ?_, ?_⟩⟩
    · exact isAcyclic_of_isTopo (fun i => Fin.elim0 i)
    · intro i; exact Fin.elim0 i
  exact Fintype.card_eq_one_iff.mpr ⟨hne.some, fun y => hsub.elim y _⟩

/-! ## Section 2: Elementary Stirling-Free Factorial Inequalities -/

private theorem two_pow_pred_le_factorial : ∀ i : ℕ, 2 ≤ i → 2 ^ (i - 1) ≤ i.factorial
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by decide
  | i + 3, _ => by
    have ih : 2 ^ (i + 1) ≤ (i + 2).factorial := two_pow_pred_le_factorial (i + 2) (by omega)
    show 2 ^ (i + 2) ≤ (i + 3).factorial
    calc
      2 ^ (i + 2) = 2 * 2 ^ (i + 1) := by rw [pow_succ']
      _ ≤ (i + 3) * (i + 2).factorial := Nat.mul_le_mul (by omega) ih
      _ = (i + 3).factorial := rfl

private theorem sum_two_pow_Ico_le (k : ℕ) (hk : 1 ≤ k) :
    ∑ i ∈ Ico 2 (k + 1), 2 ^ (k - i) ≤ 2 ^ (k - 1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hsplit : Ico 2 (k + 3) = insert 2 (Ico 3 (k + 3)) := by
        ext x
        simp only [mem_Ico, mem_insert]
        omega
      rw [hsplit, sum_insert (by simp)]
      have hshift :
          ∑ i ∈ Ico 3 (k + 3), 2 ^ (k + 2 - i) = ∑ i ∈ Ico 2 (k + 2), 2 ^ (k + 1 - i) := by
        refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
        · intro i hi; simp only [mem_Ico] at hi ⊢; omega
        · intro i₁ hi₁ i₂ hi₂ h; simp only [mem_Ico] at hi₁ hi₂; omega
        · intro j hj; refine ⟨j + 1, ?_, by omega⟩; simp only [mem_Ico] at hj ⊢; omega
        · intro i hi; simp only [mem_Ico] at hi; congr 1; omega
      rw [hshift]
      have hih := ih (by omega)
      simp only [Nat.add_sub_cancel] at hih ⊢
      calc
        2 ^ (k + 2 - 2) + ∑ i ∈ Ico 2 (k + 2), 2 ^ (k + 1 - i)
          ≤ 2 ^ k + 2 ^ k := by
            have : k + 2 - 2 = k := by omega
            rw [this]
            exact Nat.add_le_add_left hih _
        _ = 2 ^ (k + 1) := by ring

/-- Elementary bound `(k + 1)^k ≤ 3 * k^k` for all `k ≥ 1`, proved purely in `ℕ`. -/
theorem pow_succ_le_three_mul (k : ℕ) (hk : 1 ≤ k) : (k + 1) ^ k ≤ 3 * k ^ k := by
  have hbinom : (k + 1) ^ k = ∑ i ∈ range (k + 1), k.choose i * k ^ (k - i) := by
    conv_lhs => rw [add_comm]
    rw [add_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_comm]
  rw [hbinom]
  have hterm : ∀ i ∈ Ico 2 (k + 1), k.choose i * k ^ (k - i) * 2 ^ (k - 1) ≤ k ^ k * 2 ^ (k - i) := by
    intro i hi
    simp only [mem_Ico] at hi
    have hcho : k.choose i * i.factorial ≤ k ^ i := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow k i
    have h2 : 2 ^ (i - 1) ≤ i.factorial := two_pow_pred_le_factorial i hi.1
    have hmul : k.choose i * 2 ^ (i - 1) ≤ k ^ i :=
      (Nat.mul_le_mul_left _ h2).trans hcho
    have hexp : (i - 1) + (k - i) = k - 1 := by omega
    have hexp2 : i + (k - i) = k := by omega
    calc
      k.choose i * k ^ (k - i) * 2 ^ (k - 1)
        = (k.choose i * 2 ^ (i - 1)) * (k ^ (k - i) * 2 ^ (k - i)) := by
          rw [← hexp, pow_add]; ring
      _ ≤ k ^ i * (k ^ (k - i) * 2 ^ (k - i)) := Nat.mul_le_mul_right _ hmul
      _ = k ^ k * 2 ^ (k - i) := by rw [← mul_assoc, ← pow_add, hexp2]
  have htail_mul :
      (∑ i ∈ Ico 2 (k + 1), k.choose i * k ^ (k - i)) * 2 ^ (k - 1) ≤ k ^ k * 2 ^ (k - 1) := by
    rw [Finset.sum_mul]
    calc
      ∑ i ∈ Ico 2 (k + 1), k.choose i * k ^ (k - i) * 2 ^ (k - 1)
        ≤ ∑ i ∈ Ico 2 (k + 1), k ^ k * 2 ^ (k - i) := Finset.sum_le_sum hterm
      _ = k ^ k * ∑ i ∈ Ico 2 (k + 1), 2 ^ (k - i) := by rw [Finset.mul_sum]
      _ ≤ k ^ k * 2 ^ (k - 1) := Nat.mul_le_mul_left _ (sum_two_pow_Ico_le k hk)
  have htail : ∑ i ∈ Ico 2 (k + 1), k.choose i * k ^ (k - i) ≤ k ^ k :=
    Nat.le_of_mul_le_mul_right htail_mul (Nat.two_pow_pos (k - 1))
  have hrange : range (k + 1) = insert 0 (insert 1 (Ico 2 (k + 1))) := by
    ext x
    simp only [mem_range, mem_insert, mem_Ico]
    omega
  rw [hrange, sum_insert (by simp), sum_insert (by simp)]
  have h0 : k.choose 0 * k ^ (k - 0) = k ^ k := by simp
  have h1 : k.choose 1 * k ^ (k - 1) = k ^ k := by
    rw [Nat.choose_one_right, ← pow_succ', Nat.sub_add_cancel hk]
  rw [h0, h1]
  omega

/-- Elementary bound `(b + k)^k ≤ 3^b * k^k` for all `b` and `k ≥ 1`. -/
theorem add_pow_le_three_pow_mul (b k : ℕ) (hk : 1 ≤ k) : (b + k) ^ k ≤ 3 ^ b * k ^ k := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hstep : (b + 1 + k) ^ k ≤ 3 * (b + k) ^ k := by
      have hm : k ≤ b + k := Nat.le_add_left k b
      have hlin : (b + 1 + k) * k ≤ (b + k) * (k + 1) := by nlinarith
      have hpow : ((b + 1 + k) * k) ^ k ≤ ((b + k) * (k + 1)) ^ k :=
        Nat.pow_le_pow_left hlin k
      rw [mul_pow, mul_pow] at hpow
      have h3 : (b + k) ^ k * (k + 1) ^ k ≤ (b + k) ^ k * (3 * k ^ k) :=
        Nat.mul_le_mul_left _ (pow_succ_le_three_mul k hk)
      have hcomb : (b + 1 + k) ^ k * k ^ k ≤ 3 * (b + k) ^ k * k ^ k := by
        calc
          (b + 1 + k) ^ k * k ^ k ≤ (b + k) ^ k * (k + 1) ^ k := hpow
          _ ≤ (b + k) ^ k * (3 * k ^ k) := h3
          _ = 3 * (b + k) ^ k * k ^ k := by ring
      exact Nat.le_of_mul_le_mul_right hcomb (Nat.pow_pos (by omega : 0 < k))
    calc
      (b + 1 + k) ^ k ≤ 3 * (b + k) ^ k := hstep
      _ ≤ 3 * (3 ^ b * k ^ k) := Nat.mul_le_mul_left 3 ih
      _ = 3 ^ (b + 1) * k ^ k := by rw [pow_succ', mul_assoc]

/-- Elementary bound `k^k ≤ 3^k * k!` for all `k : ℕ`. -/
theorem pow_self_le_three_pow_mul_factorial : ∀ k : ℕ, k ^ k ≤ 3 ^ k * k.factorial
  | 0 => by simp
  | 1 => by decide
  | k + 1 => by
    have ih := pow_self_le_three_pow_mul_factorial k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · decide
    · calc
        (k + 1) ^ (k + 1) = (k + 1) * (k + 1) ^ k := by rw [pow_succ']
        _ ≤ (k + 1) * (3 * k ^ k) := Nat.mul_le_mul_left _ (pow_succ_le_three_mul k hk)
        _ ≤ (k + 1) * (3 * (3 ^ k * k.factorial)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 3 ih)
        _ = 3 ^ (k + 1) * (k + 1).factorial := by
          rw [pow_succ', Nat.factorial_succ]; ring

/-- Closed-form upper bound on `DAGClass b m` without factorials:
`|DAGClass b m| ≤ 3^(b + 2m) * (b + m)^m`. -/
theorem card_dagClass_le_exp (b m : ℕ) :
    Fintype.card (DAGClass b m) ≤ 3 ^ (b + 2 * m) * (b + m) ^ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [card_dagClass_zero]
    simp only [mul_zero, add_zero, pow_zero, mul_one]
    exact Nat.one_le_pow b 3 (by decide)
  · have h1 := card_dagClass_mul_factorial_le_three b m
    have h2 : (3 * (b + m) ^ 2) ^ m ≤ (3 ^ (b + 2 * m) * (b + m) ^ m) * m.factorial := by
      have hadd := add_pow_le_three_pow_mul b m hm
      have hfac := pow_self_le_three_pow_mul_factorial m
      calc
        (3 * (b + m) ^ 2) ^ m = 3 ^ m * (b + m) ^ m * (b + m) ^ m := by
          rw [mul_pow, sq, mul_pow, mul_assoc]
        _ ≤ 3 ^ m * (b + m) ^ m * (3 ^ b * m ^ m) := Nat.mul_le_mul_left _ hadd
        _ ≤ 3 ^ m * (b + m) ^ m * (3 ^ b * (3 ^ m * m.factorial)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hfac)
        _ = 3 ^ (b + 2 * m) * (b + m) ^ m * m.factorial := by
          have : 3 ^ m * 3 ^ b * 3 ^ m = 3 ^ (b + 2 * m) := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          calc
            3 ^ m * (b + m) ^ m * (3 ^ b * (3 ^ m * m.factorial))
              = (3 ^ m * 3 ^ b * 3 ^ m) * (b + m) ^ m * m.factorial := by ring
            _ = 3 ^ (b + 2 * m) * (b + m) ^ m * m.factorial := by rw [this]
    exact Nat.le_of_mul_le_mul_right (h1.trans h2) (Nat.factorial_pos m)

/-! ## Section 3: DAG Semantics and Equivalence with `Builds` -/

variable {D : Type}

/-- Evaluate a single gate under a wire valuation `val`. -/
def evalGate {b m : ℕ} (val : Fin b ⊕ Fin m → Wire D) : Gate b m → Wire D
  | .conj u v => fun x => val u x && val v x
  | .disj u v => fun x => val u x || val v x
  | .neg u => fun x => !(val u x)

/-- A wire valuation consistent with input bank `inp` and gate specification `C`. -/
def IsValuation {b m : ℕ} (inp : Fin b → Wire D) (C : Fin m → Gate b m)
    (val : Fin b ⊕ Fin m → Wire D) : Prop :=
  (∀ r : Fin b, val (Sum.inl r) = inp r) ∧
  (∀ i : Fin m, val (Sum.inr i) = evalGate val (C i))

theorem evalGate_relabel {b m : ℕ} (σ : Equiv.Perm (Fin m)) (val : Fin b ⊕ Fin m → Wire D)
    (g : Gate b m) :
    evalGate (val ∘ Sum.map id σ.symm) (mapGate σ g) = evalGate val g := by
  cases g with
  | conj u v => cases u <;> cases v <;> simp [evalGate, mapGate]
  | disj u v => cases u <;> cases v <;> simp [evalGate, mapGate]
  | neg u => cases u <;> simp [evalGate, mapGate]

theorem isValuation_relabel {b m : ℕ} (σ : Equiv.Perm (Fin m)) {inp : Fin b → Wire D}
    {C : Fin m → Gate b m} {val : Fin b ⊕ Fin m → Wire D}
    (h : IsValuation inp C val) :
    IsValuation inp (relabel σ C) (val ∘ Sum.map id σ.symm) := by
  refine ⟨fun r => h.1 r, fun i => ?_⟩
  simp only [Function.comp_apply, Sum.map_inr, relabel]
  rw [evalGate_relabel]
  exact h.2 (σ.symm i)

theorem isValuation_unique {b m : ℕ} {inp : Fin b → Wire D} {C : Fin m → Gate b m}
    (hacyc : IsAcyclic C) {val₁ val₂ : Fin b ⊕ Fin m → Wire D}
    (h₁ : IsValuation inp C val₁) (h₂ : IsValuation inp C val₂) : val₁ = val₂ := by
  obtain ⟨τ, hτ⟩ := hacyc
  have hgate : ∀ n : ℕ, ∀ i : Fin m, (τ i).val = n → val₁ (Sum.inr i) = val₂ (Sum.inr i) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i hi
      rw [h₁.2 i, h₂.2 i]
      have harg : ∀ u : Fin b ⊕ Fin m, (∀ j, u = Sum.inr j → UsesGate (C i) j) →
          val₁ u = val₂ u := by
        intro u hu
        cases u with
        | inl r => rw [h₁.1 r, h₂.1 r]
        | inr j =>
          have hj := hu j rfl
          have hlt : (τ j).val < (τ i).val := by
            have huse : UsesGate (relabel τ C (τ i)) (τ j) := by
              rw [relabel_apply]
              exact usesGate_mapGate τ hj
            exact hτ (τ i) (τ j) huse
          exact ih (τ j).val (hi ▸ hlt) j rfl
      cases hCi : C i with
      | conj u v =>
        simp only [evalGate]
        rw [harg u (fun j hj => by rw [hCi]; exact Or.inl hj),
          harg v (fun j hj => by rw [hCi]; exact Or.inr hj)]
      | disj u v =>
        simp only [evalGate]
        rw [harg u (fun j hj => by rw [hCi]; exact Or.inl hj),
          harg v (fun j hj => by rw [hCi]; exact Or.inr hj)]
      | neg u =>
        simp only [evalGate]
        rw [harg u (fun j hj => by rw [hCi]; exact hj)]
  funext u
  cases u with
  | inl r => rw [h₁.1 r, h₂.1 r]
  | inr i => exact hgate (τ i).val i rfl

/-- Embed a gate on `m` internal wires into `m + 1` internal wires via `Fin.castSucc`. -/
def liftGate {b m : ℕ} : Gate b m → Gate b (m + 1)
  | .conj u v => .conj (Sum.map id Fin.castSucc u) (Sum.map id Fin.castSucc v)
  | .disj u v => .disj (Sum.map id Fin.castSucc u) (Sum.map id Fin.castSucc v)
  | .neg u => .neg (Sum.map id Fin.castSucc u)

theorem liftGate_injective {b m : ℕ} : Function.Injective (liftGate (b := b) (m := m)) := by
  intro g₁ g₂ h
  cases g₁ <;> cases g₂ <;> simp only [liftGate, Gate.conj.injEq, Gate.disj.injEq, Gate.neg.injEq,
    reduceCtorEq] at h
  · rcases h with ⟨h1, h2⟩
    exact congrArg₂ Gate.conj
      (Sum.map_injective.mpr ⟨Function.injective_id, Fin.castSucc_injective m⟩ h1)
      (Sum.map_injective.mpr ⟨Function.injective_id, Fin.castSucc_injective m⟩ h2)
  · rcases h with ⟨h1, h2⟩
    exact congrArg₂ Gate.disj
      (Sum.map_injective.mpr ⟨Function.injective_id, Fin.castSucc_injective m⟩ h1)
      (Sum.map_injective.mpr ⟨Function.injective_id, Fin.castSucc_injective m⟩ h2)
  · exact congrArg Gate.neg
      (Sum.map_injective.mpr ⟨Function.injective_id, Fin.castSucc_injective m⟩ h)

theorem usesGate_liftGate {b m : ℕ} {g : Gate b m} {j : Fin (m + 1)}
    (h : UsesGate (liftGate g) j) : ∃ j' : Fin m, j = j'.castSucc ∧ UsesGate g j' := by
  cases g with
  | conj u v =>
    rcases h with hu | hv
    · cases u with
      | inl _ => cases hu
      | inr j' => exact ⟨j', (Sum.inr.inj hu).symm, Or.inl rfl⟩
    · cases v with
      | inl _ => cases hv
      | inr j' => exact ⟨j', (Sum.inr.inj hv).symm, Or.inr rfl⟩
  | disj u v =>
    rcases h with hu | hv
    · cases u with
      | inl _ => cases hu
      | inr j' => exact ⟨j', (Sum.inr.inj hu).symm, Or.inl rfl⟩
    · cases v with
      | inl _ => cases hv
      | inr j' => exact ⟨j', (Sum.inr.inj hv).symm, Or.inr rfl⟩
  | neg u =>
    cases u with
    | inl _ => cases h
    | inr j' => exact ⟨j', (Sum.inr.inj h).symm, rfl⟩

/-- Restrict a wire reference whose gate index is `< k` to `Fin b ⊕ Fin k`. -/
def restrictWire {b m k : ℕ} (u : Fin b ⊕ Fin m) (hu : ∀ j, u = Sum.inr j → j.val < k) :
    Fin b ⊕ Fin k :=
  match u with
  | Sum.inl r => Sum.inl r
  | Sum.inr j => Sum.inr ⟨j.val, hu j rfl⟩

/-- Restrict a gate whose internal references all have index `< k` to `Gate b k`. -/
def restrictGate {b m k : ℕ} (g : Gate b m) (hg : ∀ j, UsesGate g j → j.val < k) :
    Gate b k :=
  match g with
  | .conj u v =>
    .conj (restrictWire u (fun j hj => hg j (Or.inl hj)))
      (restrictWire v (fun j hj => hg j (Or.inr hj)))
  | .disj u v =>
    .disj (restrictWire u (fun j hj => hg j (Or.inl hj)))
      (restrictWire v (fun j hj => hg j (Or.inr hj)))
  | .neg u =>
    .neg (restrictWire u (fun j hj => hg j hj))

theorem usesGate_restrictGate {b m k : ℕ} {g : Gate b m}
    (hg : ∀ j, UsesGate g j → j.val < k) {j : Fin k} (hj : UsesGate (restrictGate g hg) j) :
    ∃ j' : Fin m, j'.val = j.val ∧ UsesGate g j' := by
  cases g with
  | conj u v =>
    rcases hj with hu | hv
    · cases u with
      | inl _ => cases hu
      | inr j' =>
        simp only [restrictWire, Sum.inr.injEq] at hu
        exact ⟨j', congrArg Fin.val hu, Or.inl rfl⟩
    · cases v with
      | inl _ => cases hv
      | inr j' =>
        simp only [restrictWire, Sum.inr.injEq] at hv
        exact ⟨j', congrArg Fin.val hv, Or.inr rfl⟩
  | disj u v =>
    rcases hj with hu | hv
    · cases u with
      | inl _ => cases hu
      | inr j' =>
        simp only [restrictWire, Sum.inr.injEq] at hu
        exact ⟨j', congrArg Fin.val hu, Or.inl rfl⟩
    · cases v with
      | inl _ => cases hv
      | inr j' =>
        simp only [restrictWire, Sum.inr.injEq] at hv
        exact ⟨j', congrArg Fin.val hv, Or.inr rfl⟩
  | neg u =>
    cases u with
    | inl _ => cases hj
    | inr j' =>
      dsimp only [UsesGate, restrictGate, restrictWire] at hj
      exact ⟨j', congrArg Fin.val (Sum.inr.inj hj), rfl⟩

theorem restrictGate_injective {b m k : ℕ} {g₁ g₂ : Gate b m}
    {h₁ : ∀ j, UsesGate g₁ j → j.val < k} {h₂ : ∀ j, UsesGate g₂ j → j.val < k}
    (heq : restrictGate g₁ h₁ = restrictGate g₂ h₂) : g₁ = g₂ := by
  have hwire : ∀ (u₁ u₂ : Fin b ⊕ Fin m) (hu₁ : ∀ j, u₁ = Sum.inr j → j.val < k)
      (hu₂ : ∀ j, u₂ = Sum.inr j → j.val < k),
      restrictWire u₁ hu₁ = restrictWire u₂ hu₂ → u₁ = u₂ := by
    intro u₁ u₂ hu₁ hu₂ h
    cases u₁ <;> cases u₂
    · exact congrArg Sum.inl (Sum.inl.inj h)
    · cases h
    · cases h
    · dsimp only [restrictWire] at h
      have h1 := Sum.inr.inj h
      exact congrArg Sum.inr (Fin.ext (congrArg (Fin.val : Fin k → ℕ) h1))
  cases g₁ <;> cases g₂ <;> simp only [restrictGate, Gate.conj.injEq, Gate.disj.injEq,
    Gate.neg.injEq, reduceCtorEq] at heq
  · exact congrArg₂ Gate.conj (hwire _ _ _ _ heq.1) (hwire _ _ _ _ heq.2)
  · exact congrArg₂ Gate.disj (hwire _ _ _ _ heq.1) (hwire _ _ _ _ heq.2)
  · exact congrArg Gate.neg (hwire _ _ _ _ heq)

/-- Every topologically ordered circuit has a consistent wire valuation. -/
theorem exists_isValuation_of_isTopo {b : ℕ} (inp : Fin b → Wire D) :
    ∀ {m : ℕ} (C : Fin m → Gate b m), IsTopo C →
      ∃ val : Fin b ⊕ Fin m → Wire D, IsValuation inp C val
  | 0, _, _ =>
    ⟨Sum.elim inp Fin.elim0, fun _ => rfl, fun i => Fin.elim0 i⟩
  | m + 1, C, htopo => by
    let C₀ : Fin m → Gate b m := fun i =>
      restrictGate (C i.castSucc) (fun j hj => (htopo i.castSucc j hj).trans i.isLt)
    have htopo₀ : IsTopo C₀ := by
      intro i j hj
      obtain ⟨j', hj'val, hj'use⟩ := usesGate_restrictGate _ hj
      have := htopo i.castSucc j' hj'use
      simpa [hj'val] using this
    obtain ⟨val₀, hval₀⟩ := exists_isValuation_of_isTopo inp C₀ htopo₀
    let gLast : Gate b m :=
      restrictGate (C (Fin.last m)) (fun j hj => htopo (Fin.last m) j hj)
    let fLast : Wire D := evalGate val₀ gLast
    let val : Fin b ⊕ Fin (m + 1) → Wire D :=
      Sum.elim inp (Fin.lastCases fLast (fun i => val₀ (Sum.inr i)))
    have hval_restrict : ∀ (u : Fin b ⊕ Fin (m + 1)) (hu : ∀ j, u = Sum.inr j → j.val < m),
        val u = val₀ (restrictWire u hu) := by
      intro u hu
      cases u with
      | inl r => exact (hval₀.1 r).symm
      | inr j =>
        have hlt : j.val < m := hu j rfl
        have hj : j = (⟨j.val, hlt⟩ : Fin m).castSucc := by ext; rfl
        dsimp only [val, Sum.elim_inr, restrictWire]
        conv_lhs => rw [hj]
        rw [Fin.lastCases_castSucc]
    have heval_restrict : ∀ (g : Gate b (m + 1)) (hg : ∀ j, UsesGate g j → j.val < m),
        evalGate val g = evalGate val₀ (restrictGate g hg) := by
      intro g hg
      cases g with
      | conj u v =>
        simp only [evalGate, restrictGate]
        rw [hval_restrict u _, hval_restrict v _]
      | disj u v =>
        simp only [evalGate, restrictGate]
        rw [hval_restrict u _, hval_restrict v _]
      | neg u =>
        simp only [evalGate, restrictGate]
        rw [hval_restrict u _]
    refine ⟨val, fun _ => rfl, fun i => ?_⟩
    refine Fin.lastCases ?_ ?_ i
    · simp only [val, Sum.elim_inr, Fin.lastCases_last]
      exact (heval_restrict (C (Fin.last m)) _).symm
    · intro i'
      simp only [val, Sum.elim_inr, Fin.lastCases_castSucc]
      rw [hval₀.2 i']
      exact (heval_restrict (C i'.castSucc) _).symm

/-- Every acyclic circuit has a consistent wire valuation. -/
theorem exists_isValuation_of_isAcyclic {b m : ℕ} (inp : Fin b → Wire D)
    {C : Fin m → Gate b m} (hacyc : IsAcyclic C) :
    ∃ val : Fin b ⊕ Fin m → Wire D, IsValuation inp C val := by
  obtain ⟨σ, hσ⟩ := hacyc
  obtain ⟨val, hval⟩ := exists_isValuation_of_isTopo inp (relabel σ C) hσ
  refine ⟨val ∘ Sum.map id σ, ?_⟩
  have h := isValuation_relabel σ⁻¹ hval
  rw [← relabel_mul, inv_mul_cancel, relabel_one] at h
  simpa [Equiv.Perm.inv_def] using h

/-- Canonical valuation of an acyclic circuit `C`. -/
def dagVal {b m : ℕ} (inp : Fin b → Wire D) (C : ValidDAG b m) : Fin b ⊕ Fin m → Wire D :=
  (exists_isValuation_of_isAcyclic inp C.2.1).choose

theorem dagVal_spec {b m : ℕ} (inp : Fin b → Wire D) (C : ValidDAG b m) :
    IsValuation inp C.1 (dagVal inp C) :=
  (exists_isValuation_of_isAcyclic inp C.2.1).choose_spec

theorem dagVal_eq_of_relabel {b m : ℕ} (inp : Fin b → Wire D)
    {C₁ C₂ : ValidDAG b m} {σ : Equiv.Perm (Fin m)} (hσ : relabel σ C₁.1 = C₂.1) :
    dagVal inp C₂ = dagVal inp C₁ ∘ Sum.map id σ.symm := by
  have hrel := isValuation_relabel σ (dagVal_spec inp C₁)
  rw [hσ] at hrel
  exact isValuation_unique C₂.2.1 (dagVal_spec inp C₂) hrel

/-- The set of all wires (inputs and internal gates) computed by a `DAGClass`. -/
def dagBank {b m : ℕ} (inp : Fin b → Wire D) : DAGClass b m → Bank D :=
  Quotient.lift (fun C : ValidDAG b m => Set.range (dagVal inp C)) (by
    intro C₁ C₂ ⟨σ, hσ⟩
    rw [dagVal_eq_of_relabel inp hσ]
    ext f
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨Sum.map id σ u, by cases u <;> simp⟩
    · rintro ⟨u, rfl⟩
      exact ⟨Sum.map id σ.symm u, rfl⟩)

/-- The finite set of internal gate outputs computed by a `DAGClass`. -/
def dagGateOutputs {b m : ℕ} (inp : Fin b → Wire D) : DAGClass b m → Finset (Wire D) :=
  Quotient.lift (fun C : ValidDAG b m => univ.image (fun i : Fin m => dagVal inp C (Sum.inr i))) (by
    intro C₁ C₂ ⟨σ, hσ⟩
    rw [dagVal_eq_of_relabel inp hσ]
    ext f
    simp only [mem_image, mem_univ, true_and, Function.comp_apply, Sum.map_inr]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨σ i, by simp⟩
    · rintro ⟨i, rfl⟩; exact ⟨σ.symm i, rfl⟩)

theorem mem_dagGateOutputs {b m : ℕ} (inp : Fin b → Wire D) (C : ValidDAG b m) (i : Fin m) :
    dagVal inp C (Sum.inr i) ∈ dagGateOutputs inp (Quotient.mk (dagSetoid b m) C) :=
  mem_image_of_mem _ (mem_univ i)

theorem card_dagGateOutputs_le {b m : ℕ} (inp : Fin b → Wire D) (q : DAGClass b m) :
    (dagGateOutputs inp q).card ≤ m := by
  induction q using Quotient.ind with
  | _ C =>
    change (univ.image (fun i : Fin m => dagVal inp C (Sum.inr i))).card ≤ m
    exact card_image_le.trans (by simp)

/-- Every straight-line build of length `m` from `Set.range inp` is captured by a
topologically ordered duplicate-free DAG of size `k ≤ m`. -/
theorem builds_to_topo_dag {b : ℕ} (inp : Fin b → Wire D) {m : ℕ} {V : Bank D}
    (h : Builds (Set.range inp) m V) :
    ∃ k ≤ m, ∃ C : Fin k → Gate b k, IsTopo C ∧ Function.Injective C ∧
      ∃ val : Fin b ⊕ Fin k → Wire D, IsValuation inp C val ∧ V ⊆ Set.range val := by
  induction h with
  | start =>
    refine ⟨0, le_rfl, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      Sum.elim inp Fin.elim0, ⟨fun _ => rfl, fun i => Fin.elim0 i⟩, ?_⟩
    rintro _ ⟨r, rfl⟩
    exact ⟨Sum.inl r, rfl⟩
  | @add m T f hbuild hstep ih =>
    obtain ⟨k, hkm, C, htopo, hinj, val, hval, hsub⟩ := ih
    have hex_gate : ∃ g : Gate b k, evalGate val g = f := by
      cases hstep with
      | conj ha hb =>
        obtain ⟨u, hu⟩ := hsub ha
        obtain ⟨v, hv⟩ := hsub hb
        exact ⟨.conj u v, by simp [evalGate, hu, hv]⟩
      | disj ha hb =>
        obtain ⟨u, hu⟩ := hsub ha
        obtain ⟨v, hv⟩ := hsub hb
        exact ⟨.disj u v, by simp [evalGate, hu, hv]⟩
      | neg ha =>
        obtain ⟨u, hu⟩ := hsub ha
        exact ⟨.neg u, by simp [evalGate, hu]⟩
    obtain ⟨g, hg⟩ := hex_gate
    by_cases hdup : ∃ i : Fin k, C i = g
    · obtain ⟨i, hi⟩ := hdup
      refine ⟨k, Nat.le_succ_of_le hkm, C, htopo, hinj, val, hval, ?_⟩
      refine Set.insert_subset ?_ hsub
      exact ⟨Sum.inr i, by rw [hval.2 i, hi, hg]⟩
    · push Not at hdup
      let C' : Fin (k + 1) → Gate b (k + 1) :=
        Fin.lastCases (liftGate g) (fun i => liftGate (C i))
      let val' : Fin b ⊕ Fin (k + 1) → Wire D :=
        Sum.elim inp (Fin.lastCases f (fun i => val (Sum.inr i)))
      have hval'_cast : ∀ u : Fin b ⊕ Fin k, val' (Sum.map id Fin.castSucc u) = val u := by
        intro u
        cases u with
        | inl r => exact (hval.1 r).symm
        | inr i => simp [val']
      have heval_lift : ∀ g₀ : Gate b k, evalGate val' (liftGate g₀) = evalGate val g₀ := by
        intro g₀
        cases g₀ with
        | conj u v => simp [evalGate, liftGate, hval'_cast]
        | disj u v => simp [evalGate, liftGate, hval'_cast]
        | neg u => simp [evalGate, liftGate, hval'_cast]
      have htopo' : IsTopo C' := by
        intro i j hj
        refine Fin.lastCases ?_ ?_ i hj
        · intro hjlast
          simp only [C', Fin.lastCases_last] at hjlast
          obtain ⟨j', rfl, _⟩ := usesGate_liftGate hjlast
          exact j'.isLt
        · intro i' hji'
          simp only [C', Fin.lastCases_castSucc] at hji'
          obtain ⟨j', rfl, hj'use⟩ := usesGate_liftGate hji'
          exact htopo i' j' hj'use
      have hinj' : Function.Injective C' := by
        intro i₁ i₂ heq
        revert heq
        refine Fin.lastCases ?_ ?_ i₁
        · refine Fin.lastCases (fun _ => rfl) (fun i₂' h => ?_) i₂
          simp only [C', Fin.lastCases_last, Fin.lastCases_castSucc] at h
          exact absurd (liftGate_injective h).symm (hdup i₂')
        · intro i₁'
          refine Fin.lastCases (fun h => ?_) (fun i₂' h => ?_) i₂
          · simp only [C', Fin.lastCases_last, Fin.lastCases_castSucc] at h
            exact absurd (liftGate_injective h) (hdup i₁')
          · simp only [C', Fin.lastCases_castSucc] at h
            exact congrArg Fin.castSucc (hinj (liftGate_injective h))
      have hval' : IsValuation inp C' val' := by
        refine ⟨fun _ => rfl, fun i => ?_⟩
        refine Fin.lastCases ?_ ?_ i
        · simp only [val', C', Sum.elim_inr, Fin.lastCases_last]
          rw [heval_lift, hg]
        · intro i'
          simp only [val', C', Sum.elim_inr, Fin.lastCases_castSucc]
          rw [heval_lift, hval.2 i']
      have hsub' : insert f T ⊆ Set.range val' := by
        refine Set.insert_subset ⟨Sum.inr (Fin.last k), by simp [val']⟩ ?_
        intro x hx
        obtain ⟨u, rfl⟩ := hsub hx
        exact ⟨Sum.map id Fin.castSucc u, hval'_cast u⟩
      exact ⟨k + 1, Nat.succ_le_succ hkm, C', htopo', hinj', val', hval', hsub'⟩

/-- Evaluating a topologically ordered DAG from gate `j` onward builds all remaining wires
in `m - j` steps. -/
theorem topo_dag_tail_builds {b m : ℕ} (inp : Fin b → Wire D) {C : Fin m → Gate b m}
    (htopo : IsTopo C) {val : Fin b ⊕ Fin m → Wire D} (hval : IsValuation inp C val)
    {j : ℕ} (hjm : j ≤ m) {U : Bank D}
    (hUinp : Set.range inp ⊆ U)
    (hUpref : ∀ i : Fin m, i.val < j → val (Sum.inr i) ∈ U) :
    ∃ V, Builds U (m - j) V ∧ Set.range val ⊆ V := by
  have step_aux : ∀ k : ℕ, j + k ≤ m →
      ∃ V, Builds U k V ∧ ∀ i : Fin m, i.val < j + k → val (Sum.inr i) ∈ V := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨U, .start, fun i hi => hUpref i (by simpa using hi)⟩
    | succ k ih =>
      intro hjk
      obtain ⟨V, hbuild, hV⟩ := ih (by omega)
      let i₀ : Fin m := ⟨j + k, by omega⟩
      have hmem_wire : ∀ u : Fin b ⊕ Fin m, (∀ r, u = Sum.inr r → UsesGate (C i₀) r) →
          val u ∈ V := by
        intro u hu
        cases u with
        | inl r =>
          rw [hval.1 r]
          exact hbuild.sub (hUinp ⟨r, rfl⟩)
        | inr r =>
          have hlt : r.val < j + k := htopo i₀ r (hu r rfl)
          exact hV r hlt
      have hstep : Step V (val (Sum.inr i₀)) := by
        rw [hval.2 i₀]
        cases hCi : C i₀ with
        | conj u v =>
          exact .conj
            (hmem_wire u (fun r hr => by rw [hCi]; exact Or.inl hr))
            (hmem_wire v (fun r hr => by rw [hCi]; exact Or.inr hr))
        | disj u v =>
          exact .disj
            (hmem_wire u (fun r hr => by rw [hCi]; exact Or.inl hr))
            (hmem_wire v (fun r hr => by rw [hCi]; exact Or.inr hr))
        | neg u =>
          exact .neg (hmem_wire u (fun r hr => by rw [hCi]; exact hr))
      refine ⟨insert (val (Sum.inr i₀)) V, .add hbuild hstep, fun i hi => ?_⟩
      by_cases heq : i.val = j + k
      · have : i = i₀ := Fin.ext heq
        rw [this]
        exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (hV i (by omega))
  obtain ⟨V, hbuild, hV⟩ := step_aux (m - j) (by omega)
  refine ⟨V, hbuild, ?_⟩
  rintro _ ⟨u, rfl⟩
  cases u with
  | inl r =>
    rw [hval.1 r]
    exact hbuild.sub (hUinp ⟨r, rfl⟩)
  | inr i =>
    exact hV i (by omega)

/-- Every `DAGClass b m` can be built from `Set.range inp` in at most `m` gates. -/
theorem dagBank_cost {b m : ℕ} (inp : Fin b → Wire D) (q : DAGClass b m) :
    Cost (Set.range inp) m (dagBank inp q) := by
  induction q using Quotient.ind with
  | _ C =>
    obtain ⟨σ, hσ⟩ := C.2.1
    let C' : ValidDAG b m := ⟨relabel σ C.1, isAcyclic_of_isTopo hσ, relabel_injective σ C.2.2⟩
    have hq : Quotient.mk (dagSetoid b m) C = Quotient.mk (dagSetoid b m) C' :=
      Quotient.sound ⟨σ, rfl⟩
    rw [hq]
    intro U hU
    obtain ⟨V, hbuild, hsub⟩ := topo_dag_tail_builds inp hσ (dagVal_spec inp C') (Nat.zero_le m)
      hU (fun i hi => absurd hi (Nat.not_lt_zero _))
    exact ⟨m, le_rfl, V, by simpa using hbuild, hsub⟩

/-! ## Section 4: Circuit Counting Upper Bound on `|A_a|` -/

/-- Sharp factorial-sum upper bound on the number of Boolean functions computable in
at most `a` gates from a finite initial bank `S`. -/
theorem circuit_count_le_sum [Fintype D] [DecidableEq D] (S : Finset (Wire D)) (a : ℕ) :
    Fintype.card {f : Wire D // Cost (S : Bank D) a {f}} ≤
      S.card + ∑ k ∈ Icc 1 a, k * ((3 * (S.card + k) ^ 2) ^ k / k.factorial) := by
  let b := S.card
  let eS : Fin b ≃ {w : Wire D // w ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let inp : Fin b → Wire D := fun r => (eS r).1
  have hinp : Set.range inp = (S : Bank D) := by
    ext w
    constructor
    · rintro ⟨r, rfl⟩; exact (eS r).2
    · intro hw; exact ⟨eS.symm ⟨w, hw⟩, by simp [inp]⟩
  let coverSet : Finset (Wire D) :=
    S ∪ (Icc 1 a).biUnion (fun k => (univ : Finset (DAGClass b k)).biUnion (dagGateOutputs inp))
  have hcover : ∀ f : Wire D, Cost (S : Bank D) a {f} → f ∈ coverSet := by
    intro f hf
    obtain ⟨m, hma, V, hbuild, hfv⟩ := hf (S : Bank D) Set.Subset.rfl
    rw [← hinp] at hbuild
    obtain ⟨k, hkm, C, htopo, hinj, val, hval, hsub⟩ := builds_to_topo_dag inp hbuild
    obtain ⟨u, hu⟩ := hsub (hfv rfl)
    cases u with
    | inl r =>
      apply mem_union_left
      rw [← hu, hval.1 r]
      exact (eS r).2
    | inr i =>
      apply mem_union_right
      have hkpos : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · exact Fin.elim0 i
        · exact hk
      have hka : k ≤ a := hkm.trans hma
      refine mem_biUnion.mpr ⟨k, mem_Icc.mpr ⟨hkpos, hka⟩, ?_⟩
      let Cdag : ValidDAG b k := ⟨C, isAcyclic_of_isTopo htopo, hinj⟩
      let q : DAGClass b k := Quotient.mk (dagSetoid b k) Cdag
      refine mem_biUnion.mpr ⟨q, mem_univ q, ?_⟩
      have huniq : dagVal inp Cdag = val := isValuation_unique Cdag.2.1 (dagVal_spec inp Cdag) hval
      rw [← hu, ← huniq]
      exact mem_dagGateOutputs inp Cdag i
  have hcard_le : Fintype.card {f : Wire D // Cost (S : Bank D) a {f}} ≤ coverSet.card := by
    let ι : {f : Wire D // Cost (S : Bank D) a {f}} → {f : Wire D // f ∈ coverSet} :=
      fun x => ⟨x.1, hcover x.1 x.2⟩
    have hι : Function.Injective ι := fun x y h =>
      Subtype.ext (by simpa [ι] using congrArg Subtype.val h)
    calc
      Fintype.card {f : Wire D // Cost (S : Bank D) a {f}}
        ≤ Fintype.card {f : Wire D // f ∈ coverSet} := Fintype.card_le_of_injective ι hι
      _ = coverSet.card := Fintype.card_coe coverSet
  refine hcard_le.trans ?_
  calc
    coverSet.card
      ≤ S.card + ((Icc 1 a).biUnion (fun k =>
          (univ : Finset (DAGClass b k)).biUnion (dagGateOutputs inp))).card := card_union_le _ _
    _ ≤ S.card + ∑ k ∈ Icc 1 a,
          ((univ : Finset (DAGClass b k)).biUnion (dagGateOutputs inp)).card :=
        Nat.add_le_add_left card_biUnion_le _
    _ ≤ S.card + ∑ k ∈ Icc 1 a, ∑ q : DAGClass b k, (dagGateOutputs inp q).card :=
        Nat.add_le_add_left (Finset.sum_le_sum fun k _ => card_biUnion_le) _
    _ ≤ S.card + ∑ k ∈ Icc 1 a, ∑ _q : DAGClass b k, k :=
        Nat.add_le_add_left (Finset.sum_le_sum fun k _ =>
          Finset.sum_le_sum fun q _ => card_dagGateOutputs_le inp q) _
    _ = S.card + ∑ k ∈ Icc 1 a, Fintype.card (DAGClass b k) * k := by
        simp [Finset.sum_const, smul_eq_mul]
    _ ≤ S.card + ∑ k ∈ Icc 1 a, k * ((3 * (b + k) ^ 2) ^ k / k.factorial) := by
        refine Nat.add_le_add_left (Finset.sum_le_sum fun k _ => ?_) _
        rw [mul_comm]
        exact Nat.mul_le_mul_left k (card_dagClass_le_div b k)

private theorem sum_nine_pow_Icc_le (a : ℕ) : ∑ k ∈ Icc 1 a, 9 ^ k ≤ 2 * 9 ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hsplit : Icc 1 (a + 1) = insert (a + 1) (Icc 1 a) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hsplit, sum_insert (by simp)]
    calc
      9 ^ (a + 1) + ∑ k ∈ Icc 1 a, 9 ^ k ≤ 9 ^ (a + 1) + 2 * 9 ^ a :=
        Nat.add_le_add_left ih _
      _ ≤ 2 * 9 ^ (a + 1) := by
        rw [pow_succ']
        omega

/-- Closed-form circuit counting upper bound on `|A_a|` for any finite bank `S` of size `b`:
`|A_a| ≤ 3 * 3 ^ b * 9 ^ a * (b + a) ^ (a + 1)`.
When `b ≤ a`, this gives `log |A_a| ≤ (a + 1) log(b + a) + O(a)` (Paper.typ Section 2). -/
theorem circuit_count_le [Fintype D] [DecidableEq D] (S : Finset (Wire D)) (a : ℕ) :
    Fintype.card {f : Wire D // Cost (S : Bank D) a {f}} ≤
      3 * 3 ^ S.card * 9 ^ a * (S.card + a) ^ (a + 1) := by
  let b := S.card
  rcases Nat.eq_zero_or_pos (b + a) with hba | hba
  · have hb0 : S.card = 0 := by omega
    have ha0 : a = 0 := by omega
    have hcard := circuit_count_le_sum S a
    simpa [ha0, hb0] using hcard
  · have hsum := circuit_count_le_sum S a
    have hterm : ∀ k ∈ Icc 1 a,
        k * ((3 * (b + k) ^ 2) ^ k / k.factorial) ≤
          3 ^ b * 9 ^ k * (b + a) ^ (a + 1) := by
      intro k hk
      simp only [mem_Icc] at hk
      have hdiv : (3 * (b + k) ^ 2) ^ k / k.factorial ≤ 3 ^ (b + 2 * k) * (b + k) ^ k := by
        rw [Nat.div_le_iff_le_mul_add_pred (Nat.factorial_pos k)]
        have hadd := add_pow_le_three_pow_mul b k hk.1
        have hfac := pow_self_le_three_pow_mul_factorial k
        have hle : (3 * (b + k) ^ 2) ^ k ≤ 3 ^ (b + 2 * k) * (b + k) ^ k * k.factorial := by
          calc
            (3 * (b + k) ^ 2) ^ k = 3 ^ k * (b + k) ^ k * (b + k) ^ k := by
              rw [mul_pow, sq, mul_pow, mul_assoc]
            _ ≤ 3 ^ k * (b + k) ^ k * (3 ^ b * k ^ k) := Nat.mul_le_mul_left _ hadd
            _ ≤ 3 ^ k * (b + k) ^ k * (3 ^ b * (3 ^ k * k.factorial)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hfac)
            _ = 3 ^ (b + 2 * k) * (b + k) ^ k * k.factorial := by
              have : 3 ^ k * 3 ^ b * 3 ^ k = 3 ^ (b + 2 * k) := by
                rw [← pow_add, ← pow_add]; congr 1; omega
              calc
                3 ^ k * (b + k) ^ k * (3 ^ b * (3 ^ k * k.factorial))
                  = (3 ^ k * 3 ^ b * 3 ^ k) * (b + k) ^ k * k.factorial := by ring
                _ = 3 ^ (b + 2 * k) * (b + k) ^ k * k.factorial := by rw [this]
        rw [mul_comm _ k.factorial] at hle
        exact hle.trans (Nat.le_add_right _ _)
      have hpow_le : (b + k) ^ k ≤ (b + a) ^ a := by
        calc
          (b + k) ^ k ≤ (b + a) ^ k := Nat.pow_le_pow_left (by omega) k
          _ ≤ (b + a) ^ a := Nat.pow_le_pow_right hba hk.2
      have h9 : 3 ^ (b + 2 * k) = 3 ^ b * 9 ^ k := by
        rw [pow_add, pow_mul]; norm_num
      calc
        k * ((3 * (b + k) ^ 2) ^ k / k.factorial)
          ≤ (b + a) * (3 ^ (b + 2 * k) * (b + k) ^ k) := Nat.mul_le_mul (by omega) hdiv
        _ ≤ (b + a) * (3 ^ (b + 2 * k) * (b + a) ^ a) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow_le)
        _ = 3 ^ b * 9 ^ k * (b + a) ^ (a + 1) := by rw [h9, pow_succ']; ring
    have hsum_bound :
        ∑ k ∈ Icc 1 a, k * ((3 * (b + k) ^ 2) ^ k / k.factorial) ≤
          2 * 3 ^ b * 9 ^ a * (b + a) ^ (a + 1) := by
      calc
        ∑ k ∈ Icc 1 a, k * ((3 * (b + k) ^ 2) ^ k / k.factorial)
          ≤ ∑ k ∈ Icc 1 a, 3 ^ b * 9 ^ k * (b + a) ^ (a + 1) := Finset.sum_le_sum hterm
        _ = (3 ^ b * (b + a) ^ (a + 1)) * ∑ k ∈ Icc 1 a, 9 ^ k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
        _ ≤ (3 ^ b * (b + a) ^ (a + 1)) * (2 * 9 ^ a) :=
            Nat.mul_le_mul_left _ (sum_nine_pow_Icc_le a)
        _ = 2 * 3 ^ b * 9 ^ a * (b + a) ^ (a + 1) := by ring
    have hb_le : b ≤ 3 ^ b * 9 ^ a * (b + a) ^ (a + 1) := by
      have h1 : 1 ≤ 3 ^ b * 9 ^ a := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
      have h2 : b ≤ (b + a) ^ (a + 1) := by
        calc
          b ≤ b + a := Nat.le_add_right b a
          _ = (b + a) ^ 1 := (pow_one _).symm
          _ ≤ (b + a) ^ (a + 1) := Nat.pow_le_pow_right hba (by omega)
      calc
        b = 1 * b := (one_mul b).symm
        _ ≤ (3 ^ b * 9 ^ a) * (b + a) ^ (a + 1) := Nat.mul_le_mul h1 h2
    calc
      Fintype.card {f : Wire D // Cost (S : Bank D) a {f}}
        ≤ b + 2 * 3 ^ b * 9 ^ a * (b + a) ^ (a + 1) := hsum.trans (Nat.add_le_add_left hsum_bound b)
      _ ≤ 3 ^ b * 9 ^ a * (b + a) ^ (a + 1) + 2 * 3 ^ b * 9 ^ a * (b + a) ^ (a + 1) :=
          Nat.add_le_add_right hb_le _
      _ = 3 * 3 ^ b * 9 ^ a * (b + a) ^ (a + 1) := by ring

/-- When `S.card ≤ a` (the regime `a ≥ n` of Paper.typ Section 2), `|A_a| ≤ 3 * 27^a * (b + a)^(a + 1)`. -/
theorem circuit_count_le_of_le [Fintype D] [DecidableEq D] (S : Finset (Wire D)) (a : ℕ) (hba : S.card ≤ a) :
    Fintype.card {f : Wire D // Cost (S : Bank D) a {f}} ≤
      3 * 27 ^ a * (S.card + a) ^ (a + 1) := by
  refine (circuit_count_le S a).trans ?_
  have h3 : 3 ^ S.card * 9 ^ a ≤ 27 ^ a := by
    calc
      3 ^ S.card * 9 ^ a ≤ 3 ^ a * 9 ^ a := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hba)
      _ = 27 ^ a := by rw [← mul_pow]; norm_num
  calc
    3 * 3 ^ S.card * 9 ^ a * (S.card + a) ^ (a + 1)
      = 3 * (3 ^ S.card * 9 ^ a) * (S.card + a) ^ (a + 1) := by ring
    _ ≤ 3 * 27 ^ a * (S.card + a) ^ (a + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 h3)

/-- `addressBank X Y w u P` is a finite bank of cardinality at most `w + u + 2`. -/
theorem addressBank_finset (X Y w u : ℕ) (P : Type) :
    ∃ S : Finset (Wire (Address X Y P)),
      (S : Bank (Address X Y P)) = addressBank X Y w u P ∧ S.card ≤ w + u + 2 := by
  let S : Finset (Wire (Address X Y P)) :=
    {fun _ => false, fun _ => true} ∪
      (univ.image (fun i : Fin w => fun x : Address X Y P => x.1.1.val.testBit i.val) ∪
       univ.image (fun i : Fin u => fun x : Address X Y P => x.1.2.val.testBit i.val))
  refine ⟨S, ?_, ?_⟩
  · ext f
    simp only [S, addressBank, coe_union, coe_insert, coe_singleton, coe_image, coe_univ,
      Set.image_univ, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  · have h1 : ({fun _ => false, fun _ => true} : Finset (Wire (Address X Y P))).card ≤ 2 :=
      card_le_two
    have h2 : (univ.image (fun i : Fin w =>
        fun x : Address X Y P => x.1.1.val.testBit i.val)).card ≤ w :=
      card_image_le.trans (by simp)
    have h3 : (univ.image (fun i : Fin u =>
        fun x : Address X Y P => x.1.2.val.testBit i.val)).card ≤ u :=
      card_image_le.trans (by simp)
    calc
      S.card ≤ ({fun _ => false, fun _ => true} : Finset (Wire (Address X Y P))).card +
          (univ.image (fun i : Fin w =>
              fun x : Address X Y P => x.1.1.val.testBit i.val) ∪
           univ.image (fun i : Fin u =>
              fun x : Address X Y P => x.1.2.val.testBit i.val)).card := card_union_le _ _
      _ ≤ 2 + (w + u) := Nat.add_le_add h1 ((card_union_le _ _).trans (Nat.add_le_add h2 h3))
      _ = w + u + 2 := by omega

/-- Specialization of the circuit counting upper bound to `addressBank X Y w u P`. -/
theorem circuit_count_addressBank_le (X Y w u a : ℕ) (P : Type) [Fintype P] :
    Fintype.card {f : Wire (Address X Y P) // Cost (addressBank X Y w u P) a {f}} ≤
      3 * 3 ^ (w + u + 2) * 9 ^ a * (w + u + 2 + a) ^ (a + 1) := by
  obtain ⟨S, hS, hcard⟩ := addressBank_finset X Y w u P
  have hle := circuit_count_le S a
  let ι : {f : Wire (Address X Y P) // Cost (addressBank X Y w u P) a {f}} →
      {f : Wire (Address X Y P) // Cost (S : Bank (Address X Y P)) a {f}} :=
    fun x => ⟨x.1, hS.symm ▸ x.2⟩
  have hι : Function.Injective ι := fun x y h =>
    Subtype.ext (by simpa [ι] using congrArg Subtype.val h)
  have hle' : Fintype.card {f : Wire (Address X Y P) // Cost (addressBank X Y w u P) a {f}} ≤
      3 * 3 ^ S.card * 9 ^ a * (S.card + a) ^ (a + 1) :=
    (@Fintype.card_le_of_injective _ _ _ _ ι hι).trans hle
  refine hle'.trans ?_
  have h1 : 3 ^ S.card ≤ 3 ^ (w + u + 2) := Nat.pow_le_pow_right (by decide) hcard
  have h2 : (S.card + a) ^ (a + 1) ≤ (w + u + 2 + a) ^ (a + 1) :=
    Nat.pow_le_pow_left (by omega) _
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 h1)) h2

/-! ## Section 5: Shared-Prefix `p`-Box Upper Bound (Paper.typ Section 2) -/

/-- Splitting a topologically ordered duplicate-free DAG of size `m ≥ j` at its first `j` gates:
its prefix defines a `DAGClass b j` from which all remaining wires can be built in `m - j` gates. -/
theorem topo_dag_split {b m j : ℕ} (inp : Fin b → Wire D) {C : Fin m → Gate b m}
    (htopo : IsTopo C) (hinj : Function.Injective C)
    {val : Fin b ⊕ Fin m → Wire D} (hval : IsValuation inp C val) (hjm : j ≤ m) :
    ∃ q : DAGClass b j, Cost (dagBank inp q) (m - j) (Set.range val) := by
  let Cpref : Fin j → Gate b j := fun i =>
    restrictGate (C ⟨i.val, lt_of_lt_of_le i.isLt hjm⟩)
      (fun r hr => (htopo ⟨i.val, lt_of_lt_of_le i.isLt hjm⟩ r hr).trans i.isLt)
  have htopo_pref : IsTopo Cpref := by
    intro i r hr
    obtain ⟨r', hr'val, hr'use⟩ := usesGate_restrictGate _ hr
    have := htopo ⟨i.val, lt_of_lt_of_le i.isLt hjm⟩ r' hr'use
    simpa [hr'val] using this
  have hinj_pref : Function.Injective Cpref := by
    intro i₁ i₂ heq
    have hgate := restrictGate_injective heq
    have hidx := hinj hgate
    exact Fin.ext (by simpa using congrArg Fin.val hidx)
  let valPref : Fin b ⊕ Fin j → Wire D :=
    Sum.elim inp (fun i => val (Sum.inr ⟨i.val, lt_of_lt_of_le i.isLt hjm⟩))
  have harg : ∀ (u : Fin b ⊕ Fin m) (hu : ∀ r, u = Sum.inr r → r.val < j),
      val u = valPref (restrictWire u hu) := by
    intro u hu
    cases u with
    | inl r => exact hval.1 r
    | inr r => simp [valPref, restrictWire]
  have heval_restrict : ∀ (g : Gate b m) (hg : ∀ r, UsesGate g r → r.val < j),
      evalGate val g = evalGate valPref (restrictGate g hg) := by
    intro g hg
    cases g with
    | conj u v =>
      simp only [evalGate, restrictGate]
      rw [harg u _, harg v _]
    | disj u v =>
      simp only [evalGate, restrictGate]
      rw [harg u _, harg v _]
    | neg u =>
      simp only [evalGate, restrictGate]
      rw [harg u _]
  have hval_pref : IsValuation inp Cpref valPref := by
    refine ⟨fun _ => rfl, fun i => ?_⟩
    simp only [valPref, Sum.elim_inr]
    rw [hval.2 ⟨i.val, lt_of_lt_of_le i.isLt hjm⟩]
    exact heval_restrict (C ⟨i.val, lt_of_lt_of_le i.isLt hjm⟩) _
  let Cdag : ValidDAG b j := ⟨Cpref, isAcyclic_of_isTopo htopo_pref, hinj_pref⟩
  let q : DAGClass b j := Quotient.mk (dagSetoid b j) Cdag
  refine ⟨q, ?_⟩
  have huniq : dagVal inp Cdag = valPref :=
    isValuation_unique Cdag.2.1 (dagVal_spec inp Cdag) hval_pref
  intro U hU
  have hU' : Set.range valPref ⊆ U := by
    simpa [q, dagBank, huniq] using hU
  have hUinp : Set.range inp ⊆ U := by
    rintro _ ⟨r, rfl⟩
    exact hU' ⟨Sum.inl r, rfl⟩
  have hUpref : ∀ i : Fin m, i.val < j → val (Sum.inr i) ∈ U := by
    intro i hi
    exact hU' ⟨Sum.inr ⟨i.val, hi⟩, rfl⟩
  obtain ⟨V, hbuild, hsub⟩ := topo_dag_tail_builds inp htopo hval hjm hUinp hUpref
  exact ⟨m - j, le_rfl, V, hbuild, hsub⟩

/-- Selector cost helper: if `false ∈ S` and each part indicator `decide (x ∈ part v)` has
cost at most `c_ind` from `S`, then splicing `V`-indexed wires along the partition costs at most
`Fintype.card V * c_ind + 2 * Fintype.card V` gates. -/
theorem selector_cost_of_indicators {V : Type} [Fintype D] [Fintype V]
    (S : Bank D) (hz : (fun _ => false) ∈ S)
    (part : V → Finset D)
    (disj : Pairwise (fun i j => Disjoint (part i) (part j)))
    (cover : univ.biUnion part = univ)
    (c_ind : ℕ)
    (hind : ∀ v : V, Cost S c_ind {fun x => decide (x ∈ part v)})
    (w : V → Wire D) :
    Cost (S ∪ Set.range w) (Fintype.card V * c_ind + 2 * Fintype.card V)
      {Box.splice ⟨part, disj, cover, fun _ => Set.univ⟩ w} := by
  let B : Box D V := ⟨part, disj, cover, fun _ => Set.univ⟩
  let ind : V → Wire D := fun v x => decide (x ∈ part v)
  have h1 : Cost (S ∪ Set.range w) (Fintype.card V * c_ind) (Set.range ind) :=
    (Cost.all ind hind).mono Set.subset_union_left le_rfl Set.Subset.rfl
  apply h1.keep.trans
  have hterm : ∀ v : V, Cost ((S ∪ Set.range w) ∪ Set.range ind) 1
      {fun x => ind v x && w v x} := by
    intro v
    exact (Step.conj
      (Or.inr (Set.mem_range_self v))
      (Or.inl (Or.inr (Set.mem_range_self v)))).cost
  have h2 : Cost ((S ∪ Set.range w) ∪ Set.range ind) (Fintype.card V * 1)
      (Set.range (fun v x => ind v x && w v x)) :=
    Cost.all (fun v x => ind v x && w v x) hterm
  rw [mul_one] at h2
  have hsum : Cost (((S ∪ Set.range w) ∪ Set.range ind) ∪ Set.range (fun v x => ind v x && w v x))
      (Fintype.card V) {B.splice w} := by
    have hfold : ∀ s : Finset V,
        Cost (((S ∪ Set.range w) ∪ Set.range ind) ∪ Set.range (fun v x => ind v x && w v x))
          s.card {fun x => decide (∃ v ∈ s, (ind v x && w v x) = true)} := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        apply Cost.free
        rw [Set.singleton_subset_iff]
        have hEq : (fun x : D => decide (∃ v ∈ (∅ : Finset V), (ind v x && w v x) = true)) =
            (fun _ => false) := by ext x; simp
        simpa [hEq] using Or.inl (Or.inl (Or.inl hz))
      | @insert v s hv ih =>
        rw [card_insert_of_notMem hv]
        apply ih.keep.trans
        have hstep : Step ((((S ∪ Set.range w) ∪ Set.range ind) ∪
            Set.range (fun v x => ind v x && w v x)) ∪
            {fun x => decide (∃ u ∈ s, (ind u x && w u x) = true)})
            (fun x => (ind v x && w v x) || decide (∃ u ∈ s, (ind u x && w u x) = true)) :=
          .disj (Or.inl (Or.inr (Set.mem_range_self v))) (Or.inr rfl)
        have hEq : (fun x => (ind v x && w v x) || decide (∃ u ∈ s, (ind u x && w u x) = true)) =
            (fun x => decide (∃ u ∈ insert v s, (ind u x && w u x) = true)) := by
          ext x
          by_cases h1 : (ind v x && w v x) = true
          · simp [h1]
          · simp [h1]
        rw [hEq] at hstep
        exact hstep.cost
    have huniv := hfold univ
    rw [card_univ] at huniv
    have hEq : (fun x : D => decide (∃ v ∈ (univ : Finset V), (ind v x && w v x) = true)) =
        B.splice w := by
      ext x
      have hx : x ∈ part (B.partOf x) := B.mem_partOf x
      have hiff : (∃ v ∈ (univ : Finset V), (ind v x && w v x) = true) ↔
          w (B.partOf x) x = true := by
        constructor
        · rintro ⟨v, _, hv⟩
          simp only [ind, Bool.and_eq_true, decide_eq_true_eq] at hv
          have : B.partOf x = v := B.partOf_eq hv.1
          rw [this]
          exact hv.2
        · intro hw
          refine ⟨B.partOf x, mem_univ _, ?_⟩
          simp [ind, hx, hw]
      rw [Box.splice]
      exact Bool.eq_iff_iff.mpr (by simpa [decide_eq_true_eq] using hiff)
    rw [hEq] at huniv
    exact huniv
  have hcomb := h2.keep.trans hsum
  have h2card : Fintype.card V + Fintype.card V = 2 * Fintype.card V := by ring
  rw [h2card] at hcomb
  exact hcomb

/-- Shared-prefix `p`-box cover upper bound (Paper.typ Section 2):
for any finite bank `S`, fixed partition `part` of `D` into `p = Fintype.card V ≥ 1` parts
with selector cost `c_p`, and prefix length `j ≤ s`, there is a cover of `A_s` by `p`-boxes
all using partition `part`, all contained in `A_{j + p * (s - j) + c_p}`, whose number of
boxes is at most `|DAGClass S.card j|` (for `j = 0`, just `1` box) plus the number of
short circuits of size `< j`. -/
theorem shared_prefix_box_cover {V : Type} [Fintype D] [Fintype V]
    (S : Finset (Wire D))
    (part : V → Finset D)
    (disj : Pairwise (fun i j => Disjoint (part i) (part j)))
    (cover : univ.biUnion part = univ)
    (c_p : ℕ)
    (hSel : ∀ w : V → Wire D,
      Cost ((S : Bank D) ∪ Set.range w) c_p
        {Box.splice ⟨part, disj, cover, fun _ => Set.univ⟩ w})
    (s j : ℕ) :
    ∃ (G : Type) (_ : Fintype G) (boxes : G → Box D V),
      (∀ g, (boxes g).part = part) ∧
      (∀ f, Cost (S : Bank D) s {f} → ∃ g, (boxes g).mem f) ∧
      (∀ g f, (boxes g).mem f → Cost (S : Bank D) (j + Fintype.card V * (s - j) + c_p) {f}) ∧
      Fintype.card G ≤
        (3 * (S.card + j) ^ 2) ^ j / j.factorial +
          if j = 0 then 0 else 3 * 3 ^ S.card * 9 ^ (j - 1) * (S.card + (j - 1)) ^ j := by
  let b := S.card
  let eS : Fin b ≃ {w : Wire D // w ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let inp : Fin b → Wire D := fun r => (eS r).1
  have hinp : Set.range inp = (S : Bank D) := by
    ext w
    constructor
    · rintro ⟨r, rfl⟩; exact (eS r).2
    · intro hw; exact ⟨eS.symm ⟨w, hw⟩, by simp [inp]⟩
  let Short := {f : Wire D // ∃ k < j, Cost (S : Bank D) k {f}}
  let G := DAGClass b j ⊕ Short
  let boxes : G → Box D V
    | Sum.inl q =>
      { part := part
        disj := disj
        cover := cover
        side := fun _ => {g : Wire D | Cost (dagBank inp q) (s - j) {g}} }
    | Sum.inr f =>
      { part := part
        disj := disj
        cover := cover
        side := fun _ => {f.1} }
  refine ⟨G, inferInstance, boxes, ?_, ?_, ?_, ?_⟩
  · intro g; cases g <;> rfl
  · intro f hf
    obtain ⟨m, hms, V₀, hbuild, hfv⟩ := hf (S : Bank D) Set.Subset.rfl
    rw [← hinp] at hbuild
    obtain ⟨k, hkm, C, htopo, hinj, val, hval, hsub⟩ := builds_to_topo_dag inp hbuild
    by_cases hkj : k < j
    · have hfk : Cost (S : Bank D) k {f} := by
        intro U hU
        rw [← hinp] at hU
        obtain ⟨V₁, hbuild₁, hsub₁⟩ := topo_dag_tail_builds inp htopo hval (Nat.zero_le k)
          hU (fun i hi => absurd hi (Nat.not_lt_zero _))
        exact ⟨k, le_rfl, V₁, by simpa using hbuild₁,
          Set.singleton_subset_iff.mpr (hsub₁ (hsub (hfv rfl)))⟩
      refine ⟨Sum.inr ⟨f, k, hkj, hfk⟩, fun v => ⟨f, rfl, fun _ _ => rfl⟩⟩
    · have hjk : j ≤ k := Nat.le_of_not_lt hkj
      obtain ⟨q, hqcost⟩ := topo_dag_split inp htopo hinj hval hjk
      have hks : k - j ≤ s - j := Nat.sub_le_sub_right (hkm.trans hms) j
      have hf_side : Cost (dagBank inp q) (s - j) {f} :=
        hqcost.mono Set.Subset.rfl hks (Set.singleton_subset_iff.mpr (hsub (hfv rfl)))
      exact ⟨Sum.inl q, fun v => ⟨f, hf_side, fun _ _ => rfl⟩⟩
  · intro g f hmem
    cases g with
    | inl q =>
      let w : V → Wire D := fun v => (hmem v).choose
      have hw_side : ∀ v, Cost (dagBank inp q) (s - j) {w v} :=
        fun v => (hmem v).choose_spec.1
      have hw_agree : ∀ v, ∀ x ∈ part v, f x = w v x :=
        fun v => (hmem v).choose_spec.2
      have hsplice : f = Box.splice ⟨part, disj, cover, fun _ => Set.univ⟩ w := by
        ext x
        let B₀ : Box D V := ⟨part, disj, cover, fun _ => Set.univ⟩
        exact hw_agree _ x (B₀.mem_partOf x)
      have hpref : Cost (S : Bank D) j (dagBank inp q) := by
        rw [← hinp]
        exact dagBank_cost inp q
      have htails : Cost (dagBank inp q) (Fintype.card V * (s - j)) (Set.range w) :=
        Cost.all w hw_side
      have hcomb : Cost (S : Bank D) (j + Fintype.card V * (s - j))
          ((S : Bank D) ∪ Set.range w) := by
        apply hpref.keep.trans
        have htails' : Cost ((S : Bank D) ∪ dagBank inp q) (Fintype.card V * (s - j))
            (Set.range w) :=
          htails.mono Set.subset_union_right le_rfl Set.Subset.rfl
        exact htails'.keep.mono Set.Subset.rfl le_rfl
          (Set.union_subset_union Set.subset_union_left Set.Subset.rfl)
      rw [hsplice]
      exact hcomb.trans (hSel w)
    | inr f₀ =>
      have heq : f = f₀.1 := by
        ext x
        let B₀ : Box D V := ⟨part, disj, cover, fun _ => Set.univ⟩
        have hx : x ∈ part (B₀.partOf x) := B₀.mem_partOf x
        obtain ⟨g₀, hg₀, hagree⟩ := hmem (B₀.partOf x)
        have : g₀ = f₀.1 := hg₀
        rw [← this]
        exact hagree x hx
      rw [heq]
      obtain ⟨k, hkj, hfk⟩ := f₀.2
      have hle : k ≤ j + Fintype.card V * (s - j) + c_p := by omega
      exact hfk.mono Set.Subset.rfl hle Set.Subset.rfl
  · rw [Fintype.card_sum]
    apply Nat.add_le_add (card_dagClass_le_div b j)
    split_ifs with hj0
    · subst hj0
      have : IsEmpty Short := ⟨fun ⟨_, k, hk, _⟩ => absurd hk (Nat.not_lt_zero k)⟩
      simp [Fintype.card_eq_zero]
    · have hjpos : 1 ≤ j := Nat.pos_of_ne_zero hj0
      let ι : Short → {f : Wire D // Cost (S : Bank D) (j - 1) {f}} :=
        fun x => ⟨x.1, by
          obtain ⟨k, hkj, hfk⟩ := x.2
          exact hfk.mono Set.Subset.rfl (by omega) Set.Subset.rfl⟩
      have hι : Function.Injective ι := fun x y h =>
        Subtype.ext (by simpa [ι] using congrArg Subtype.val h)
      have hle := (Fintype.card_le_of_injective ι hι).trans (circuit_count_le S (j - 1))
      have hsub : j - 1 + 1 = j := Nat.sub_add_cancel hjpos
      simpa [hsub] using hle

#check card_dagClass_mul_factorial_le
#check card_dagClass_le_div
#check card_dagClass_le_exp
#check circuit_count_le_sum
#check circuit_count_le
#check circuit_count_le_of_le
#check circuit_count_addressBank_le
#check selector_cost_of_indicators
#check shared_prefix_box_cover
#print axioms card_dagClass_mul_factorial_le
#print axioms circuit_count_le
#print axioms circuit_count_addressBank_le
#print axioms shared_prefix_box_cover
end
end AdaptiveMCSP
