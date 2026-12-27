module

public import NOFFarkas
public import NOFPartition

@[expose] public section
noncomputable section
namespace NOF.LP
open Finset
variable {I K : Type} [Fintype I] [Fintype K]

theorem weak (A : I → K → ℝ) (b : I → ℝ) (w : K → ℝ) (y : I → ℝ) (s t : ℝ)
    (hw : ∀ k, 0 ≤ w k) (hy : ∀ i, 0 ≤ y i)
    (pr : ∀ i, s * b i ≤ ∑ k, w k * A i k) (du : ∀ k, ∑ i, y i * A i k ≤ t) :
    s * (∑ i, y i * b i) ≤ t * (∑ k, w k) := by
  calc
    _ = ∑ i, y i * (s * b i) := by simp only [mul_sum,mul_left_comm]
    _ ≤ ∑ i, y i * (∑ k, w k * A i k) := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (pr i) (hy i)
    _ = ∑ k, (∑ i, y i * A i k) * w k := by
      simp only [sum_mul,mul_sum]; rw [sum_comm]
      apply sum_congr rfl; intro k _; apply sum_congr rfl; intro i _; ring
    _ ≤ _ := by rw [mul_sum]; exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (du k) (hw k)

/-- Apply the alternative once to the simultaneous system consisting of
the primal inequalities, the dual inequalities and a reversed duality gap. -/
theorem strong (A : I → K → ℝ) (b : I → ℝ)
    (w₀ : K → ℝ) (hp : ∀ k, 0 ≤ w₀ k) (hf : ∀ i, b i ≤ ∑ k, w₀ k * A i k) :
    ∃ (w : K → ℝ) (y : I → ℝ), (∀ k, 0 ≤ w k) ∧ (∀ i, b i ≤ ∑ k, w k * A i k) ∧
      (∀ i, 0 ≤ y i) ∧ (∀ k, ∑ i, y i * A i k ≤ 1) ∧ (∑ k, w k) = ∑ i, y i * b i := by
  let G : I ⊕ K ⊕ Unit → K ⊕ I → ℝ := Sum.elim
    (fun i => Sum.elim (A i) (fun _ => 0))
    (Sum.elim (fun k => Sum.elim (fun _ => 0) (fun i => -A i k))
      (fun _ => Sum.elim (fun _ => -1) b))
  let v : I ⊕ K ⊕ Unit → ℝ := Sum.elim b (Sum.elim (fun _ => -1) (fun _ => 0))
  obtain ⟨z,hz,hg⟩ := farkas G v (by
    intro u hu h
    let y := fun i => u (.inl i)
    let w := fun k => u (.inr (.inl k))
    let s := u (.inr (.inr ()))
    have hy (i) : 0 ≤ y i := hu _
    have hw (k) : 0 ≤ w k := hu _
    have h1 (k) : ∑ i, y i * A i k ≤ s := by
      have he := h (.inl k)
      simp [G,Fintype.sum_sum_type] at he
      simpa [y,s,sub_nonpos,← sub_eq_add_neg] using he
    have h2 (i) : s * b i ≤ ∑ k, w k * A i k := by
      have he := h (.inr i)
      simp [G,Fintype.sum_sum_type] at he
      unfold s w; linarith
    have he : ∑ i, y i * b i ≤ ∑ k, w k := by
      rcases (show 0 ≤ s from hu _).eq_or_lt with hs|hs
      · have h0 := weak A b w₀ y 1 s hp hy (by simpa) h1
        rw [← hs,one_mul,zero_mul] at h0
        exact h0.trans (sum_nonneg fun k _ => hw k)
      · exact le_of_mul_le_mul_left (weak A b w y s s hw hy h2 h1) hs
    simp [v,Fintype.sum_sum_type]
    unfold y w at he; linarith)
  let w := fun k => z (.inl k)
  let y := fun i => z (.inr i)
  have hw (k) : 0 ≤ w k := hz _
  have hy (i) : 0 ≤ y i := hz _
  have h1 (i) : b i ≤ ∑ k, w k * A i k := by
    simpa [G,v,Fintype.sum_sum_type,w] using hg (.inl i)
  have h2 (k) : ∑ i, y i * A i k ≤ 1 := by
    simpa [G,v,Fintype.sum_sum_type,y] using hg (.inr (.inl k))
  refine ⟨w,y,hw,h1,hy,h2,le_antisymm ?_ ?_⟩
  · have he := hg (.inr (.inr ()))
    simp [G,v,Fintype.sum_sum_type] at he
    unfold w y; linarith
  · simpa using weak A b w y 1 1 hw hy (by simpa) h2

/-- Equality rows are pairs of opposite inequalities, so the corresponding
multipliers are differences of nonnegative variables. -/
theorem duality : FiniteLPDuality := by
  intro I J K _ _ _ A B b feasible hh
  obtain ⟨w₀,hp,h1,h2⟩ := hh
  let C : I ⊕ I ⊕ J → K → ℝ := Sum.elim A (Sum.elim (fun i k => -A i k) B)
  let t : I ⊕ I ⊕ J → ℝ := Sum.elim (fun _ => 1) (Sum.elim (fun _ => -1) b)
  obtain ⟨w,y,hw,hf,hy,hd,he⟩ := strong C t w₀ hp (by
    rintro (i|i|j)
    · exact (h1 i).ge
    · simp [C,t,h1]
    · exact h2 j)
  refine ⟨w,fun i => y (.inl i) - y (.inr (.inl i)),fun j => y (.inr (.inr j)),
    ⟨hw,fun i => le_antisymm ?_ (hf (.inl i)),fun j => hf (.inr (.inr j))⟩,fun _ => hy _,?_,?_⟩
  · simpa [C,t] using hf (.inr (.inl i))
  · intro k
    simpa only [C,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,mul_neg,sum_neg_distrib,
      add_mul,neg_mul,sum_add_distrib,sub_eq_add_neg,add_assoc] using hd k
  · simpa [t,Fintype.sum_sum_type,sum_add_distrib,sub_eq_add_neg,add_assoc] using he
end NOF.LP
