module

public import ToeplitzPromise
public import ToeplitzBudget

@[expose] public section
noncomputable section
namespace PartialComposition.Isolation.Toeplitz
open Filter
open scoped Classical
variable {n M w k : ℕ}

lemma raw_width (F : Bank n M) (hw : ∀ i : Fin M, F[i.val].length ≤ w) :
    ∀ C ∈ generate F, C.2.length ≤ w+5*levels M := by
  rw [generated]
  intro C h
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
  simp only [record,List.length_append,List.length_map,List.length_ofFn,five]
  exact Nat.add_le_add_right (hw x.2) _

lemma budget_mono (n w : ℕ) {M L : ℕ} (h : M ≤ L) : budget n M w ≤ budget n L w := by
  unfold budget setup ticket operations slot wordSize width
  gcongr

/-- A single transformation of every input vector. The height of the
    cutoff depends only on the external hardness and size parameters.
    No advice about successful selections or colors is supplied. -/
theorem uniform_list {ε A : ℝ} (he : ε < 1) (ha : 0 < A) (k w : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ M, 0 < M → M ≤ n^k → ∀ F : Bank n M,
      (∀ i : Fin M, F[i.val].length ≤ w) → Seed.Hard (input F) (A*(n:ℝ)^(1-ε)) →
      let m := levels M
      let g := task (input F)
      width m = 5*m ∧ m ≤ 1+Nat.clog 2 n*k ∧
      clock F w ≤ budget n (n^k) w ∧ (generate F).length ≤ (4*n^k)^5*n^k ∧
      (∀ C ∈ generate F, C.2.length ≤ w+5*m) ∧
      (∀ x b, g x = some b ↔ matched (generate F) x b) ∧
      A/4*(n:ℝ)^(1-ε) ≤ (bdeg g:ℝ) ∧
      ∃ p, Deg (ordinary _).coord (w+5*m) p ∧ ∀ x b, g x = some b → p x = sgn b := by
  filter_upwards [Seed.large_degree he ha w k] with n large
  intro M hM many F hw hard m g
  have widthF (i : Fin M) : (input F i).card ≤ w := F[i.val].toFinset_card_le.trans (hw i)
  obtain ⟨_,_,_,_,low,exactDeg,exactOn⟩ := list hM widthF many large.1 large.2 hard
  refine ⟨five _,Seed.scale_bound many,(polynomial F hM hw).trans (budget_mono _ _ many),
    (generated_size F hM).trans ?_,raw_width F hw,legal F,?_,_,
    exactDeg.mono (Nat.add_le_add_left (five m).le _),exactOn⟩
  · exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul_left 4 many) _) many
  · rw [show A/4*(n:ℝ)^(1-ε) = A*(n:ℝ)^(1-ε)/4 by ring]
    exact low

end PartialComposition.Isolation.Toeplitz
