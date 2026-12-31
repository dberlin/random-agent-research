module

public import BasisRecovery
public import TariffMachine

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.RowBasis.Build
open RecoveryBound ParityPrice ParityPrice.Tariff LocalRead Finset
open scoped Classical
variable {N : ℕ}

/-- A stage starting at t has its signal at 2t+23. The singleton stage
    has the smallest input width among schedules with that first stage. -/
def used (N i : ℕ) : Prop :=
  (i = 0 ∧ 1 < labels N) ∨ (23 ≤ i ∧ i%2 = 1 ∧ bits N+i+1 < labels N)

theorem used_iff (N i : ℕ) : used N i ↔ ∃ l, inputs N l < 2^labels N ∧ target l = i := by
  constructor
  · rintro (⟨rfl,h⟩|⟨lo,odd,h⟩)
    · exact ⟨[],by simpa only [inputs,pow_one] using Nat.pow_lt_pow_right (by decide : 1 < 2) h,rfl⟩
    refine ⟨[(i-23)/2],?_,?_⟩
    · rw [inputs,weight,one_mul,groups,alphabet,← pow_add]
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    · rw [target]; omega
  rintro ⟨l,h,rfl⟩
  cases l with
  | nil =>
    refine Or.inl ⟨rfl,(Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp ?_⟩
    rw [pow_one]; exact h
  | cons t l =>
    rw [inputs,weight_dyadic,groups,alphabet,← pow_add,← pow_add] at h
    have p := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h
    rw [target]
    exact Or.inr ⟨by omega,by omega,by omega⟩

/-- One prefix test on the packed mask, not enumeration of its submasks. -/
def accepts {m : ℕ} (i : Fin m) (u : Tariff.Bits m) : Prop :=
  u i = true ∧ ∀ j : Fin m, j.val < i.val → u j = false

lemma accepts_iff (i : Fin (labels N)) (u : Address N) :
    accepts i u ↔ Leading (N:=N) i.val (decode u) := by
  constructor
  · rintro ⟨hi,hj⟩ x low
    change (∏ j ∈ univ.filter (fun a => u a), -sgn (x.testBit j.val)) = _
    rw [prod_eq_single i]
    · cases x.testBit i.val <;> norm_num [sgn]
    · intro j h ne
      have lt : i.val < j.val := by
        rcases lt_trichotomy i.val j.val with a|a|a
        · exact a
        · exact (ne (Fin.ext a.symm)).elim
        · exact (Bool.false_ne_true ((hj j a).symm.trans (mem_filter.mp h).2)).elim
      norm_num [low _ lt,sgn]
    · exact fun h => (h (mem_filter.mpr ⟨mem_univ _,hi⟩)).elim
  intro h
  have each (j : Fin (labels N)) (le : j.val ≤ i.val) : u j = decide (j.val = i.val) := by
    have low : Low i.val (2^j.val) := fun k hk => by rw [Nat.testBit_two_pow,decide_eq_false (by omega)]
    apply (tag_eq _ _).mp
    rw [← at_position,h _ low,Nat.testBit_two_pow]
    rfl
  exact ⟨by simpa using each i le_rfl,fun j lt => by rw [each j lt.le,decide_eq_false lt.ne]⟩

def pureRow {m : ℕ} (i : Fin m) : Tariff.Bits m := fun j => decide (i = j)

lemma pure_eq {m : ℕ} (i : Fin m) : decode (pureRow i) = ParityPrice.single i.val i.isLt := by
  apply mask_ext
  intro j
  rw [at_position]
  simp only [pureRow,ParityPrice.single,Nat.testBit_two_pow,tag,Fin.ext_iff,eq_comm]

end PartialComposition.Secret.Linear.RowBasis.Build
