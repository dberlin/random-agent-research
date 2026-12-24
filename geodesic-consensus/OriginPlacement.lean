module

public import OriginSplice

@[expose] public section

namespace GeodesicConsensus.Origins.Erasure
open Finset
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

private def hits (H : Finset (Finset I)) (X : Finset I) :=
  ∑ σ : Equiv.Perm I, if X.image σ ∈ H then 1 else (0 : ℕ)

private lemma equal_hits (H : Finset (Finset I)) {X Y : Finset I} (eq : X.card = Y.card) :
    hits H X = hits H Y := by
  obtain ⟨σ,hσ⟩ := permuted_word (x := word X) (y := word Y) (by simpa using eq)
  have rel : Y.image σ = X := by
    ext j
    obtain ⟨i,rfl⟩ := σ.surjective j
    have h : σ i ∈ X ↔ i ∈ Y := by simpa [word] using congrFun hσ i
    simpa [mem_image,σ.injective.eq_iff] using h.symm
  let shift : Equiv.Perm (Equiv.Perm I) :=
    ⟨fun τ => σ.trans τ,fun τ => σ.symm.trans τ,
      fun τ => by ext; simp,fun τ => by ext; simp⟩
  change _ = ∑ τ : Equiv.Perm I, if Y.image τ ∈ H then 1 else (0 : ℕ)
  rw [← Equiv.sum_comp shift]
  apply sum_congr rfl; intro τ _
  have e : Y.image (shift τ) = X.image τ := by rw [← rel,image_image]; rfl
  rw [e]

private lemma volume (H : Finset (Finset I)) {r : ℕ} {X : Finset I} (hx : X.card = r) :
    (slice I r).card * hits H X ≤ Fintype.card (Equiv.Perm I) * H.card := by
  calc
    _ = ∑ Y ∈ slice I r, hits H Y := by
      rw [← smul_eq_mul,← sum_const]
      exact sum_congr rfl fun Y hY => equal_hits H (hx.trans (mem_powersetCard.mp hY).2.symm)
    _ ≤ ∑ _σ : Equiv.Perm I, H.card := by
      unfold hits; rw [sum_comm]
      refine sum_le_sum fun σ _ => ?_
      rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
      apply card_le_card_of_injOn (fun Y => Y.image σ)
      · exact fun Y h => (mem_filter.mp h).2
      · exact (image_injective σ.injective).injOn
    _ = _ := by simp

/-- A random relabelling of the whole board suffices. The sampled cells
need not be independent, and holes off the layer do not cause problems. -/
theorem place {α : Type} (H : Finset (Finset I)) (T : Finset α) (v : α → Finset I)
    {r b : ℕ} (weight : ∀ a ∈ T, (v a).card = r)
    (small : T.card * H.card < (slice I r).card * b) :
    ∃ σ : Equiv.Perm I, (T.filter fun a => (v a).image σ ∈ H).card < b := by
  let n := Fintype.card (Equiv.Perm I)
  let q := (slice I r).card
  have upper : q * (∑ a ∈ T, hits H (v a)) ≤ T.card * (n * H.card) := by
    rw [show T.card * (n * H.card) = ∑ _a ∈ T, n * H.card by simp,mul_sum]
    exact sum_le_sum fun a ha => volume H (weight a ha)
  have strict : T.card * (n * H.card) < q * (n * b) := by
    rw [mul_left_comm,mul_left_comm q]
    exact Nat.mul_lt_mul_of_pos_left small Fintype.card_pos
  by_contra! bad
  have lower : n * b ≤ ∑ a ∈ T, hits H (v a) := by
    unfold hits; rw [sum_comm]
    calc
      _ = ∑ _σ : Equiv.Perm I, b := by simp [n]
      _ ≤ _ := by
        refine sum_le_sum fun σ _ => ?_
        rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
        exact bad σ
  exact (not_lt_of_ge (Nat.mul_le_mul_left q lower)) (upper.trans_lt strict)

end
end GeodesicConsensus.Origins.Erasure
