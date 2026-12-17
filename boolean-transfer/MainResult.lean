module
public import Deadline

@[expose] public section
namespace BooleanTransfer
open Finset
open scoped Classical
variable {n k M N T : ℕ}

/-- The integer form of the exact log-size plus density lower bound.
Taking binary logs gives `log N + log(1/ρ) ≥ n / (2 * rate k)` with
`ρ = accepted.card / 2^n`. No positivity assumption on ρ is needed here. -/
theorem quantitative (h : RectangleInput M) (hn : 70 ≤ n) (hm : 70 * max M 65536 ≤ n)
    (hk : 1 ≤ k) (P : FullProgram n N) (ht : T ≤ k*n) (c : Bit)
    (hs : ∀ x, P.accepts T (wireEquiv _ _ _ x) → largeFamily hn x = c) :
    2^n * (P.accepted T).card^(2*rate k) ≤ (N*2^n)^(2*rate k) := by
  obtain ⟨_,hb,hsize⟩ := asymptotic h.extract hn hm
  have basic : (P.accepted T).card * 2 ≤ N*2^n := by
    have inj : (P.accepted T).card ≤ (univ.filter fun x => largeFamily hn x = c).card := by
      let e := wireEquiv (n/70) (width (n/70)) (padding n)
      have sub : (P.accepted T).image e.symm ⊆ univ.filter fun x => largeFamily hn x = c := by
        intro x hx; obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
        refine mem_filter.mpr ⟨mem_univ _,hs _ ?_⟩
        change P.accepts T (e (e.symm y)); rw [Equiv.apply_symm_apply]
        exact (mem_filter.mp hy).2
      rw [← card_image_of_injective _ e.symm.injective]; exact card_le_card sub
    exact (Nat.mul_le_mul_right _ inj).trans ((hb c).le.trans (Nat.le_mul_of_pos_left _ P.source.pos))
  let a := max 1 (n/rate k)
  have hd : (P.accepted T).card * 2^a ≤ N * 2^n := by
    unfold a; rcases le_total 1 (n/rate k) with he|he
    · rw [max_eq_right he]; exact hsize k hk P ht c hs
    · rw [max_eq_left he,pow_one]; exact basic
  have hr : n ≤ a*(2*rate k) := by
    have h₁ : n/rate k < a+1 := Nat.lt_succ_of_le (le_max_right _ _)
    have h₂ := (Nat.div_lt_iff_lt_mul (rate_pos k)).mp h₁
    rw [← mul_assoc]
    exact h₂.le.trans (Nat.mul_le_mul_right _ (by have : 1 ≤ a := le_max_left _ _; omega))
  refine le_trans ?_ (Nat.pow_le_pow_left hd (2*rate k))
  rw [mul_pow, ← pow_mul, mul_comm (2^n)]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hr)

namespace Program
variable {I : Type} [Fintype I] [DecidableEq I] (P : Program I N)

/-- Per-bit read counts of one consistent witness, including zero-cost
edges. Other consistent paths may have arbitrarily different counts. -/
inductive Reads (x : I → Bit) : Fin N → Fin N → (I → ℕ) → Prop
  | nil (u) : Reads x u u 0
  | free {u v w f} : P.free u v → Reads x v w f → Reads x u w f
  | query {u v w f} (i : I) : P.test u v i (x i) → Reads x v w f →
      Reads x u w (f + Pi.single i 1)

theorem Reads.path {P : Program I N} {x : I → Bit} {u v : Fin N} {f : I → ℕ}
    (r : P.Reads x u v f) : P.Path x u v (∑ i, f i) := by
  induction r with
  | nil => simp; exact .nil _
  | free h _ ih => exact .free h ih
  | query i h _ ih =>
    simp only [Pi.add_apply, sum_add_distrib, Pi.single_apply, sum_ite_eq', mem_univ, ite_true]
    exact .query ⟨i,h⟩ ih

end Program

theorem semantic_read_size (h : RectangleInput M) (hn : 70 ≤ n) (hm : 70 * max M 65536 ≤ n)
    (hk : 1 ≤ k) (P : FullProgram n N) (c : Bit)
    (sound : ∀ x t, P.Path (wireEquiv _ _ _ x) P.source P.sink t → largeFamily hn x = c)
    (complete : ∀ x, largeFamily hn x = c →
      ∃ f, P.Reads (wireEquiv _ _ _ x) P.source P.sink f ∧ ∀ i, f i ≤ k) :
    2^(n/rate k) ≤ 2*N := by
  refine bounded_witness_size h hn hm hk P c sound ?_
  intro x hx; obtain ⟨f,hr,hf⟩ := complete x hx
  refine ⟨_,?_,hr.path⟩
  have hw : Fintype.card (Wires (n/70) (width (n/70)) (padding n)) = n := by
    simp only [Wires,Extra,Fintype.card_sum,Fintype.card_fin, ← add_assoc]
    have he := (layout hn).2.2.2
    omega
  refine (sum_le_sum fun i _ => hf i).trans_eq ?_
  rw [sum_const,card_univ,hw,smul_eq_mul,mul_comm]

#print axioms quantitative
#print axioms semantic_read_size
end BooleanTransfer
