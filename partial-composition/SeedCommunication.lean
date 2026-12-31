module

public import ToeplitzLift

@[expose] public section
noncomputable section
namespace PartialComposition.Isolation.Seed
open Filter
open scoped Classical

/-- Proposition `upcc` on both of the DNF-derived lists of Theorem 2.
    The first witnesses are sublists of the original input. The second
    are the four-word finite-field lists. The polynomially generated
    five-word alternative has the separate theorem `seeded_lift`. -/
theorem communication {ε A : ℝ} (he : ε < 1) (ha : 0 < A) (k w : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ M, 0 < M → M ≤ n^k → ∀ F : Fin M → Finset (Fin n × Bool),
      (∀ i, (F i).card ≤ w) → Hard F (A*(n:ℝ)^(1-ε)) →
      let m := levels M
      let D := A/4*(n:ℝ)^(1-ε)
      (∃ s σ, Lifted n k w D (colored (live F) s σ)) ∧
      m ≤ 1+Nat.clog 2 n*k ∧
      ∃ (L : Type) (_ : Fintype L) (P : L → Finset ((Fin n ⊕ Fin (4*m)) × Bool)) (c : Cube L),
        Fintype.card L ≤ (4*M)^4*M ∧ (∀ i, (P i).card ≤ w+4*m) ∧
        Lifted n ((2+k)*5+k) (w+5+5*k) D (colored (live P) (fun _ => true) c) := by
  have a : 0 < A/4 := by positivity
  filter_upwards [eventually_ge_atTop 2,large_degree he ha w k,
    lift_selected he a k w,lift_selected he a ((2+k)*5+k) (w+5+5*k)] with n hn large fixed seed
  intro M hM many F width hard m D
  have primary := both F
    (by simpa only [Fintype.card_fin] using hM) width (k:=k)
    (by simpa only [Fintype.card_fin] using many) (by simpa only [Fintype.card_fin] using large.1)
    large.2 hard
  rw [Fintype.card_fin M,Fintype.card_fin n] at primary
  obtain ⟨⟨s,σ,bound⟩,size,L,ft,P,c,count,wide,price⟩ := primary
  have eq : D = A*(n:ℝ)^(1-ε)/4 := by unfold D; ring
  have many' := count.trans ((Nat.mul_le_mul_right M (Nat.pow_le_pow_right
    (show 0 < 4*M by positivity) (show 4 ≤ 5 by decide))).trans (Toeplitz.polynomial_terms hn many))
  refine ⟨⟨s,σ,fixed _ _ F s σ (by simpa using many) ?_ (eq.le.trans bound)⟩,
    size,?_⟩
  · have b : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by decide) hn
    exact fun i => (width i).trans (by simpa only [one_mul] using Nat.mul_le_mul_right w b)
  · refine ⟨L,ft,P,c,count,wide,seed _ _ P (fun _ => true) c many' (fun i => (wide i).trans ?_) (eq.le.trans price)⟩
    exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right m (by decide : 4 ≤ 5)) w)
      (Toeplitz.logarithmic_width hn many w)

end PartialComposition.Isolation.Seed
