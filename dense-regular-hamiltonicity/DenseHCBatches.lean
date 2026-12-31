module

public import DenseHCBins

@[expose] public section

namespace DenseHC.Factor.Approx
open scoped Classical
open Finset

variable {n m : ℕ} {θ : ℝ}

def bucket (n : ℕ) (hm : 0 < m) (i : Fin n) : Fin m := ⟨i.val % m,Nat.mod_lt _ hm⟩

theorem bucket_size (hm : 0 < m) (le : m ≤ n) (width : 32 ≤ θ * m) (a : Fin m) :
    size (fun i => bucket n hm i = a) ≤ θ * n / 4 := by
  let B := {i : Fin n // bucket n hm i = a}
  let f : B → Fin (n / m + 1) := fun i =>
    ⟨i.val.val / m,Nat.lt_succ_of_le (Nat.div_le_div_right i.val.isLt.le)⟩
  have inj : Function.Injective f := by
    intro i j eq
    have e : i.val.val / m = j.val.val / m := congrArg Fin.val eq
    have mod : i.val.val % m = j.val.val % m := congrArg Fin.val (i.2.trans j.2.symm)
    apply Subtype.ext
    apply Fin.ext
    exact (Nat.mod_add_div i.val.val m).symm.trans (by rw [mod,e,Nat.mod_add_div])
  have card := Nat.card_le_card_of_injective f inj
  rw [Nat.card_eq_fintype_card (α := Fin _),Fintype.card_fin] at card
  have cap : (Nat.card B : ℝ) * m ≤ 2 * n := by
    exact_mod_cast (show Nat.card B * m ≤ 2 * n by
      have g := Nat.mul_le_mul_right m card
      rw [Nat.add_mul,Nat.one_mul] at g
      have d := Nat.div_mul_le_self n m
      omega)
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < m by positivity)
  change (Nat.card B : ℝ) * m ≤ _
  linarith [mul_le_mul_of_nonneg_right width (Nat.cast_nonneg n),Nat.cast_nonneg (α := ℝ) n]

variable {V : Type} [Fintype V]

/-- Constant many rectangular batches replace offsets. Within a batch each
copy meets at most one bucket. Only the order determines this partition. -/
def block (f : V → Fin m) (E : DGraph V) (t : Fin m × Fin m) : DGraph V :=
  fun i j => E i j ∧ (f i,f j) = t

theorem partition_sum (f : V → Fin m) (E : DGraph V) :
    ∑ t, entries (block f E t) = entries E := by
  simp_rw [entries_pair,size_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  by_cases h : E e.1 e.2 <;> simp [ind,block,h]

def popular (θ : ℝ) (f : V → Fin m) (E : DGraph V) (t : Fin m × Fin m) :=
  θ * (Nat.card V : ℝ) ^ 2 / (4 * (m : ℝ) ^ 2) ≤ entries (block f E t)

theorem exists_popular (hm : 0 < m) (f : V → Fin m) {E : DGraph V}
    (large : θ * (Nat.card V : ℝ) ^ 2 / 4 < entries E) : ∃ t, popular θ f E t := by
  by_contra hn
  have upper := sum_le_sum (s := univ) fun t _ => le_of_not_ge
    (show ¬ popular θ f E t from fun h => hn ⟨t,h⟩)
  rw [partition_sum,sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Fintype.card_fin,
    Nat.cast_mul,← pow_two] at upper
  have eq : (m : ℝ) ^ 2 * (θ * (Nat.card V : ℝ) ^ 2 / (4 * (m : ℝ) ^ 2)) =
      θ * (Nat.card V : ℝ) ^ 2 / 4 := by
    rw [← mul_div_assoc,div_eq_iff (show (4 : ℝ) * (m : ℝ) ^ 2 ≠ 0 by positivity)]
    ring
  exact (not_lt.mpr (upper.trans_eq eq)) large

/-- A fixed truth table on the vector of popular-block indicators. -/
noncomputable def pick (x : Fin m × Fin m → Bool) : Option (Fin m × Fin m) :=
  if h : ∃ t, x t = true then some (Classical.choose h) else none

noncomputable def choice (θ : ℝ) (f : V → Fin m) (E : DGraph V) :=
  pick (fun t => decide (popular θ f E t))

noncomputable def selected (θ : ℝ) (f : V → Fin m) (E : DGraph V) : DGraph V :=
  fun i j => E i j ∧ choice θ f E = some (f i,f j)

theorem selected_many (hm : 0 < m) (f : V → Fin m) {E : DGraph V}
    (large : θ * (Nat.card V : ℝ) ^ 2 / 4 < entries E) :
    θ * (Nat.card V : ℝ) ^ 2 / (4 * (m : ℝ) ^ 2) ≤ entries (selected θ f E) := by
  obtain ⟨t,ht⟩ := exists_popular hm f large
  have ex : ∃ u, decide (popular θ f E u) = true := ⟨t,decide_eq_true ht⟩
  let u := Classical.choose ex
  have hu : popular θ f E u := of_decide_eq_true (Classical.choose_spec ex)
  have eq : choice θ f E = some u := by rw [choice,pick,dite_eq_left ex]
  refine le_trans hu (entries_mono ?_)
  exact fun i j he => ⟨he.1,eq.trans (congrArg some he.2.symm)⟩

theorem selected_degree {f : V → Fin m} (cap : ∀ a, size (fun i => f i = a) ≤ θ * Nat.card V / 4)
    (E : DGraph V) :
    (∀ i, size (selected θ f E i) ≤ θ * Nat.card V / 4) ∧
    (∀ j, size (fun i => selected θ f E i j) ≤ θ * Nat.card V / 4) := by
  cases e : choice θ f E with
  | none =>
    have z : size (fun _ : V => False) = 0 := by rw [size_sum]; simp [ind]
    have nonneg : ∀ _i : V, 0 ≤ θ * Nat.card V / 4 := fun i =>
      (size_nonneg _).trans (cap (f i))
    constructor
    · intro i
      change size (fun j => selected θ f E i j) ≤ _
      simpa [selected,e,z] using nonneg i
    · intro i
      simpa [selected,e,z] using nonneg i
  | some t =>
    constructor
    · intro i
      refine le_trans (size_mono ?_) (cap t.2)
      intro j h
      exact congrArg Prod.snd (Option.some.inj (h.2.symm.trans e))
    · intro j
      refine le_trans (size_mono ?_) (cap t.1)
      intro i h
      exact congrArg Prod.fst (Option.some.inj (h.2.symm.trans e))

end DenseHC.Factor.Approx
