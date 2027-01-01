module

public import PromiseSharpLaw

@[expose] public section
noncomputable section
namespace PartialComposition.Sharp
open Finset Suffix ProductLaw Unbounded.PromiseCode MajoritySeed
open scoped Classical
variable {R I : Type} [Fintype R] {m : R → ℕ}

abbrev Payload (m : R → ℕ) := (r : R) → Message (m r)
abbrev Matrix (m : R → ℕ) (I : Type) := (r : R) → I → Column (m r)
abbrev Target (m : R → ℕ) := (r : R) → Column (m r)

def hidden (b : Target m) (x : Payload m) := decide ((∏ r, walsh (b r) (x r)) = 1)

def Factors (A : Matrix m I) (c : Payload m → Cube I) :=
  ∀ x i, bit i (c x) = ∏ r, walsh (A r i) (x r)

lemma hidden_eq (b : Target m) (x : Payload m) :
    sgn (hidden b x) = ∏ r, walsh (b r) (x r) := by
  have a : |∏ r, walsh (b r) (x r)| = |(1:ℝ)| := by simp [abs_prod,abs_walsh]
  rcases eq_or_eq_neg_of_abs_eq a with h|h <;> norm_num [hidden,sgn,h]

lemma factor_moment {A : Matrix m I} {c : Payload m → Cube I} (h : Factors A c)
    (S : Finset I) (x : Payload m) :
    walsh S (c x) = ∏ r, walsh (freq (A r) S) (x r) := by
  unfold walsh
  simp_rw [h x]
  rw [prod_comm]
  apply prod_congr rfl
  intro r _
  change _ = walsh (freq (A r) S) (x r)
  rw [← freq_eq,walsh]
  exact prod_congr rfl fun i _ => (read_value (A r i) (x r)).symm

private lemma resummation {α : Type} {s : Fintype α} (t : Fintype α) (p : α → ℝ)
    (source : ∑ x ∈ @univ α s, p x = 0) : ∑ x ∈ @univ α t, p x = 0 := by
  rw [Subsingleton.elim t s]
  exact source

lemma orthogonal {d : ℕ} {a b : Column d} (ne : b ≠ a) :
    (∑ x : Message d, walsh b x * walsh a x) = 0 := by
  have h := walsh_orthog b a
  rw [ite_eq_right ne,unifAvg,smul_eq_mul,mul_eq_zero] at h
  have zero := h.resolve_left (inv_ne_zero (card_cube_pos _).ne')
  exact resummation (α:=Message d) inferInstance (fun x => walsh b x * walsh a x) zero

/-- A factor that does not use the current block of message bits drops
out before the target count. This applies to genuinely absent columns. -/
lemma trim {d : ℕ} {B : I → Column d} {T : Finset I} (off : ∀ i ∉ T, B i = ∅)
    (S : Finset I) (x : Message d) : walsh (freq B S) x = walsh (freq B (S ∩ T)) x := by
  rw [← freq_eq,← freq_eq,walsh,walsh]
  symm
  apply prod_subset inter_subset_left
  intro i hi miss
  have no : i ∉ T := fun h => miss (mem_inter.mpr ⟨hi,h⟩)
  change sgn (readSign (B i) x) = 1
  rw [read_value,off i no]; simp [walsh]

variable [Fintype I]

lemma suffix_moment {A : Matrix m I} {c : Payload m → Cube I} (h : Factors A c)
    (inj : Function.Injective c) (b : Target m) (r : R) (T : Finset I) (K : ℕ)
    (off : ∀ i ∉ T, A r i = ∅) (sep : Separated (A r) (b r) (fun _ => 1) K) :
    Requires (dual c (hidden b)) T (K+1) := by
  intro S hit
  by_contra! low
  have cheap : (∑ _ ∈ S ∩ T, (1:ℕ)) ≤ K := by simpa using Nat.le_of_lt_succ low
  have van : (∑ y : Message (m r), walsh (b r) y * walsh (freq (A r) S) y) = 0 := by
    simp_rw [trim off S]
    exact orthogonal (sep _ cheap).symm
  apply hit
  rw [dual_eval inj]
  apply div_eq_zero_iff.mpr
  left
  simp only [hidden_eq,factor_moment h,← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ:=fun r => Message (m r))
    (fun r y => walsh (b r) y * walsh (freq (A r) S) y)]
  exact prod_eq_zero (mem_univ r) van

/-- Choose the target only after coherence has been fixed. One hidden
frequency per part suffices for every threshold, without a union bound
over target choices. -/
theorem simultaneous {A : Matrix m I} {c : Payload m → Cube I} (h : Factors A c)
    (inj : Function.Injective c) (T : R → Finset I) (K : R → ℕ)
    (off : ∀ r i, i ∉ T r → A r i = ∅) (B : ℕ)
    (wires : Fintype.card I ≤ 2^(2*B)) (room : ∀ r, 2+2*B*K r < m r) :
    ∃ b : Target m, Aligned (outer c (hidden b)) (dual c (hidden b)) ∧
      ∀ r, Requires (dual c (hidden b)) (T r) (K r + 1) := by
  have charge : ∑ _ : I, ticket B 1 ≤ 1 := by
    rw [sum_const,card_univ,nsmul_eq_mul,ticket,mul_one,one_div,inv_pow,← div_eq_mul_inv,
      div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast wires
  choose b good using fun r => hidden_exists (A r) (fun _ => 1) B (K r) 1
    (by simpa using charge) (by simpa using room r)
  exact ⟨b,aligned inj _,fun r => suffix_moment h inj b r (T r) (K r) (off r) (good r)⟩

end PartialComposition.Sharp
