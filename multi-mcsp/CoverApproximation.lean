module

public import CoverWriter
public import CloneLabels

@[expose] public section
noncomputable section
namespace Multi.CoverScan
open Exec Finset Classical OrderReversal
attribute [local instance high] columnEq
variable {n : ℕ} {E : Finset (Finset (Fin n))}

lemma cubic_bound (hn : 2 ≤ n) (he : Graph E) (cubic : ∀ v, #{e ∈ E | v ∈ e} = 3) :
    base E + coverPrice E he ≤ 1030 * coverPrice E he := by
  obtain ⟨C,hc,econ⟩ := (coverPrice_spec he _).mpr (le_refl (coverPrice E he))
  have edges : E.card ≤ 3*C.card := by
    let touched := fun v => E.filter fun e => v ∈ e
    have sub : E ⊆ C.biUnion touched := by
      intro e mem
      obtain ⟨v,hv,hit⟩ := hc e mem
      exact mem_biUnion.mpr ⟨v,hit,mem_filter.mpr ⟨mem,hv⟩⟩
    refine (card_le_card sub).trans ((card_biUnion_le).trans ?_)
    rw [sum_congr rfl fun v _ => show (touched v).card = 3 from cubic v,sum_const,smul_eq_mul,mul_comm]
  have count := Clone.cubic_size he cubic
  have bound := (aux_spec hn).2
  unfold base
  omega

/-- The physical representation uses time polynomial in graph size plus
    gate count, including the entire explicit reduction cube. -/
lemma tape_size (hn : 2 ≤ n) (he : Graph E) (cubic : ∀ v, #{e ∈ E | v ∈ e} = 3)
    (l : List (Table (CodeBit n))) :
    (matrix (code n) (aux n) E l).tape.length ≤
      515*n + l.length + 5 + 2*n*n + (1+514*n+l.length)*(2*(2*n)^128) := by
  have count := Clone.cubic_size he cubic
  have bound := (aux_spec hn).2
  have hh := code_rows_le hn
  rw [MatrixInput.tape_length]
  let h := rows (CodeBit n)
  change n+(aux n).card+E.card+l.length+h+5+E.card*n+E.card*h+(aux n).card*h+l.length*h ≤ _
  calc
    _ = n+(aux n).card+E.card+l.length+5+E.card*n+(1+E.card+(aux n).card+l.length)*h := by ring
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ (by omega)))
      (Nat.mul_le_mul (by omega) hh)

/-- Theorem 4, approximation consequence for the explicit verifier
    certificate model. No hardness assumption on cubic cover is needed
    to prove the transfer itself. -/
theorem approximation : ∃ w : Writer, TM.Prints (TM.emitted w) ∧ Charged w ∧
    ∀ {n : ℕ} (E : Finset (Finset (Fin n))) (he : Graph E), 2 ≤ n →
      (∀ v, #{e ∈ E | v ∈ e} = 3) → ∀ l : List (Table (CodeBit n)), Program l →
      (∀ f ∈ targets (code n) (aux n) E, Has l.toFinset f) →
      let J := base E + coverPrice E he
      ∃ C : Finset (Fin n), TM.emitted w (matrix (code n) (aux n) E l).tape =
        List.ofFn (fun i : Fin n => decide (i ∈ C)) ∧ Cover E C ∧
        base E + C.card ≤ l.length ∧ ∀ ε : ℝ, 0 ≤ ε → (l.length:ℝ) ≤ (1+ε)*J →
          (C.card:ℝ) ≤ coverPrice E he + ε*J ∧ (C.card:ℝ) ≤ (1+1030*ε)*coverPrice E he := by
  obtain ⟨w,time,cost,recover⟩ := extractor
  refine ⟨w,time,cost,?_⟩
  intro n E he hn cubic l legal read J
  obtain ⟨C,output,hc,size⟩ := recover (code_separates n) he (aux_spec hn).1 legal read
  refine ⟨C,output,hc,size,fun ε hε close => ?_⟩
  have h : (J:ℝ) ≤ 1030 * (coverPrice E he:ℝ) := by exact_mod_cast cubic_bound hn he cubic
  have hs : (base E:ℝ) + C.card ≤ l.length := by exact_mod_cast (show base E + C.card ≤ l.length from size)
  have hj : (J:ℝ) = base E + (coverPrice E he:ℝ) := Nat.cast_add ..
  constructor <;> linarith only [close,hs,hj,mul_le_mul_of_nonneg_left h hε]

end Multi.CoverScan
