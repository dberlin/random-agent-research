module

public import SeedLift
public import ToeplitzRun

@[expose] public section
noncomputable section
namespace PartialComposition.Isolation.Toeplitz
open Filter
open scoped Classical
variable {n M w k : ℕ}

/-- One choice of exponents works for both seed counts (4m and 5m). -/
lemma polynomial_terms (hn : 2 ≤ n) (many : M ≤ n^k) :
    (4*M)^5*M ≤ n^((2+k)*5+k) := by
  rw [pow_add, pow_mul, pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left
    (Nat.mul_le_mul (Nat.pow_le_pow_left hn 2) many) _) many

lemma logarithmic_width (hn : 2 ≤ n) (many : M ≤ n^k) (w : ℕ) :
    w+5*levels M ≤ Nat.clog 2 n*(w+5+5*k) := by
  have h : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by decide) hn
  have e := Seed.scale_bound many
  have a := Nat.mul_le_mul_right w h
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm _ 5 k]
  omega

/-- Every instance uses exactly the printed occurrence order and all
    seed cells, so the 2n' input count is for the unshortened lift. -/
theorem seeded_lift {ε A : ℝ} (he : ε < 1) (ha : 0 < A) (k w : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ M, 0 < M → M ≤ n^k → ∀ F : Bank n M,
      (∀ i : Fin M, F[i.val].length ≤ w) → Seed.Hard (input F) (A*(n:ℝ)^(1-ε)) →
      let g := task (input F)
      let m := levels M
      (∀ x b, g x = some b ↔ matched (run F w).1 x b) ∧
      Fintype.card (Fin n ⊕ Fin (width m)) = n+5*m ∧
      Seed.Lifted n ((2+k)*5+k) (w+5+5*k) (A/4*(n:ℝ)^(1-ε)) g := by
  filter_upwards [eventually_ge_atTop 2,uniform_list he ha k w,
    Seed.lift_selected he (show 0 < A/4 by positivity) ((2+k)*5+k) (w+5+5*k)] with n hn gen lift
  intro M hM many F bound hard g m
  obtain ⟨_,_,_,_,_,ok,low,_⟩ := gen _ hM many F bound hard
  rw [run_eq]
  refine ⟨ok,by rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,five],?_⟩
  refine lift _ (Index M) (terms (input F)) (fun _ => true) color
    ((count hM).trans (polynomial_terms hn many)) ?_ low
  intro e
  have hw (i : Fin M) : (input F i).card ≤ w := F[i.val].toFinset_card_le.trans (bound i)
  have l := Seed.width hw (pick (names (fit M))) (pack _) e
  exact l.trans ((Nat.add_le_add_left (five m).le _).trans (logarithmic_width hn many w))

end PartialComposition.Isolation.Toeplitz
