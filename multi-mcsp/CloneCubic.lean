module

public import CloneSize

@[expose] public section
noncomputable section
namespace Multi.Clone
open Finset Classical Lookup OrderReversal Filter

/-- The cubic example after Theorem 5, uniformly in graph and budget.
    The accepted selector uses the concrete shortest names and tags of
    `edge_section` and `aux_section` and has `unused_zero` off those sections. -/
theorem cubic_example : ∀ᶠ n : ℕ in atTop, ∀ E : Finset (Finset (Fin n)), ∀ he : Graph E,
    (∀ v, #{e ∈ E | v ∈ e} = 3) → ∃ G : Edges (Fin n) E,
      (∀ C, Blocks G C ↔ Cover E C) ∧
      (requested G).card = (aux (n^2)).card + (3*n/2)*n^2 ∧
      n^3 ≤ (requested G).card ∧ (requested G).card + coverPrice E he * n ≤ 515*n^3 ∧
      (∀ s, Fits (requested G) s ↔ (requested G).card + coverPrice E he * n ≤ s) ∧
      2^(1+Fintype.card (Payload E)) ≤ ((2*n)^210)^2 ∧
      Fits {scalar G} (220000*Nat.clog 2 n*n^2) ∧
      ∀ k, Fits {scalar G} ((requested G).card+n*k) ∧
        (Fits (requested G) ((requested G).card+n*k) ↔ ∃ C, Cover E C ∧ C.card ≤ k) := by
  filter_upwards [eventually_ge_atTop 2,eventually_small 220000] with n hn cheap
  intro E he cubic
  have hn' : 2 ≤ n^2 := by nlinarith
  have size := cubic_size he cubic
  have upper : E.card ≤ 2*n := by omega
  have cover : coverPrice E he ≤ n := by
    apply (coverPrice_spec he n).mp
    refine ⟨univ,?_,by simp⟩
    intro e mem
    obtain ⟨x,hx⟩ := card_pos.mp (by rw [he e mem]; decide : 0 < e.card)
    exact ⟨x,hx,mem_univ _⟩
  obtain ⟨G,hG⟩ := orient he
  have low : n^3 ≤ (requested G).card := by
    rw [requested_card,pow_succ' n 2]
    exact (Nat.mul_le_mul_right _ (by omega : n ≤ E.card)).trans (Nat.le_add_left _ _)
  have high : (requested G).card + coverPrice E he * n ≤ 515*n^3 := by
    rw [requested_card]
    have tt : n^2 ≤ n^3 := Nat.pow_le_pow_right (by omega) (by decide)
    have ee := Nat.mul_le_mul_right (n^2) upper
    have cc := Nat.mul_le_mul_right n cover
    rw [show 2*n*n^2 = 2*n^3 by ring] at ee
    rw [← sq] at cc
    have auxBound := (aux_spec hn').2
    omega
  have fits := scalar_size hn upper G
  have price := clone_price hn' he G hG
  refine ⟨G,hG,by rw [requested_card,show E.card = 3*n/2 by omega],low,high,price,
    polynomial_table hn upper,fits,fun k => ⟨?_,?_⟩⟩
  · obtain ⟨l,hl,len,read⟩ := fits
    exact ⟨l,hl,len.trans (cheap.trans (low.trans (Nat.le_add_right _ _))),read⟩
  · rw [price,Nat.add_le_add_iff_left,coverPrice_spec,mul_comm n k]
    exact Nat.mul_le_mul_right_iff (by omega : 0 < n)

end Multi.Clone
