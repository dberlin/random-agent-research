module

public import PromiseSharpRate

@[expose] public section
noncomputable section
namespace PartialComposition.Sharp
open Finset ParityReset
open scoped Classical
variable {G q : ℕ} {k : Fin G → ℕ}

def n (G q : ℕ) := Fintype.card (Signs G q)
def copies (G q : ℕ) := n G q ^ 4

lemma n_eq : n G q = (G+1)*(2^q)^100 := by
  simp only [n,Signs,Class,Index,Fintype.card_prod,Fintype.card_fin,Fintype.card_option]

lemma n_low : (2^q)^100 ≤ n G q := by
  rw [n_eq]
  exact Nat.le_mul_of_pos_left _ (by omega)

lemma n_pos : 0 < n G q := lt_of_lt_of_le (by positivity) n_low

lemma n_high (bins : G ≤ q) : n G q ≤ (2^q)^101 := by
  rw [n_eq,pow_succ ((2:ℕ)^q),mul_comm (G+1)]
  exact Nat.mul_le_mul_left _ ((Nat.succ_le_succ bins).trans (Nat.lt_two_pow_self (n:=q)))

lemma d_le_n : 2^q ≤ n G q := by
  calc
    _ = (2^q)^1 := (pow_one _).symm
    _ ≤ (2^q)^100 := Nat.pow_le_pow_right (by positivity) (by decide)
    _ ≤ _ := n_low

lemma capacity (bins : G ≤ q) (a : Signs G q) : Fintype.card (bundle a) ≤ 2^q := by
  rw [Fintype.card_fin]
  rcases a with ⟨_|i,j⟩
  · exact Nat.pow_le_pow_right (by decide : 0 < 2) (show G-1 ≤ q by omega)
  exact (MajoritySeed.width_le (by positivity : 0 < (2:ℕ)^i.val)).trans
    (Nat.pow_le_pow_right (by decide) (by omega))

lemma seed_size (bins : G ≤ q) : Fintype.card (Σ a : Signs G q, bundle a) ≤ n G q ^ 2 := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _a : Signs G q, n G q := sum_le_sum fun a _ => (capacity bins a).trans d_le_n
    _ = _ := by rw [sum_const,card_univ,smul_eq_mul,sq]; rfl

/-- Before amplification there are at most n·d physical wires. After
amplification the total number is at most d^506. -/
theorem arity_bound (bins : G ≤ q) :
    Fintype.card (Σ a : Fin (copies G q) × Signs G q, bundle a.2) ≤ (2^q)^506 := by
  rw [Fintype.card_sigma,Fintype.sum_prod_type]
  calc
    _ ≤ ∑ _ : Fin (copies G q), ∑ _ : Signs G q, 2^q := by
      apply sum_le_sum
      intro j _
      exact sum_le_sum fun a _ => capacity bins a
    _ = n G q ^ 5 * 2^q := by
      simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
      change n G q ^ 4 * (n G q * 2^q) = _
      ring
    _ ≤ ((2^q)^101)^5*2^q := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (n_high bins) _)
    _ = _ := by rw [← pow_mul,← pow_succ]

/-- Both the all-total witness and its price lower bound specialize at
the polynomial copy count, without a positivity side condition on W. -/
theorem polynomial_example (h : 0 < G) :
    ∃ E : Example (100*G) (counts (G:=G)),
      let m := copies G (100*G)
      (∀ z, ∃ b, E.finalOuter m z = some b) ∧
      Defined (repeatInner m (gate (G:=G) (q:=100*G))) ∧
      Fintype.card (Σ a : Fin m × Signs G (100*G), bundle a.2) ≤ (2^(100*G))^506 ∧
      (m:ℝ)*2^(100*G)*Real.sqrt G ≤ 2304000*(E.W m:ℝ) := by
  obtain ⟨E,cost⟩ := sharp_floor h
  exact ⟨E,E.final_total _,gate_defined.repeat,arity_bound (by omega),cost _⟩

end PartialComposition.Sharp
