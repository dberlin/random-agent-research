module

public import RankUndo
public import RankEdgeBox

@[expose] public section
noncomputable section
namespace PartitionRank
open Classical GraphWitness Coins Finset

universe w
variable {I E X F σ : Type*} [Field F] [Fintype E] [Fintype I] [Fintype X] [Fintype σ]

def threshold (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | m+1, d => Chart.price (d-1) (m+1) * (threshold b m (d+1) * liftSize d b)

def Miss (l r : E → I) (T : (I → X) → MvPolynomial σ F) (n p : ℕ) (c : E → X → Bool) :=
  ∃ (K : Type w) (_ : Field K) (_ : Infinite K) (ψ : MvPolynomial σ F →+* K),
    Fits (ψ ∘ T) (sample l r c) n ∧ ¬ Completes l r (ψ ∘ T) p

omit [Fintype I] [Fintype E] [Fintype X] [Fintype σ] [Field F] in
theorem prior_eq (l r : E → I) (e : E) (c : Other e → X → Bool) :
    sample (reduced l e) (reduced r e) c = fun t => Option.elim t Set.univ (prior l r e c) := by
  funext i
  cases i with
  | none => ext; simp [sample,reduced]
  | some => rfl

omit [Fintype I] [Fintype X] [Fintype σ] [Field F] in
theorem card_other (e : E) : Fintype.card (Other e) = Fintype.card E - 1 := by
  have h : univ.filter (fun a => a ≠ e) = univ.erase e := by ext; simp
  rw [Fintype.card_subtype,h,card_erase_of_mem (mem_univ e),card_univ]

omit [Fintype I] [Fintype σ] [Field F] in
theorem pair_draw (e : E) {p : (Other e → X → Bool) → Prop}
    {q : (Other e → X → Bool) → (X → Bool) → Prop} {δ ε : ℝ}
    {a : Fintype (Other e → X → Bool)} (hp : @Rare _ a p δ)
    (hq : ∀ c, Rare (q c) ε) :
    Rare (fun c : E → X → Bool => p (fun j => c j.val) ∨ q (fun j => c j.val) (c e)) (δ+ε) := by
  have hp' : Rare p δ := by
    exact (Subsingleton.elim a (inferInstance : Fintype (Other e → X → Bool))) ▸ hp
  exact Rare.pair (splitDraw e X) hp' hq

/-- Uniform in the evaluation and coefficient extension, with no
independence assumed between the evaluations and the random cut. -/
theorem one_threshold [Nontrivial I] (l r : E → I) (ne : ∀ e, l e ≠ r e)
    (T : (I → X) → MvPolynomial σ F) (b n m : ℕ)
    (hd : ∀ x, (T x).totalDegree ≤ b) (hn : Fintype.card σ + 1 ≤ n)
    (hm : Fintype.card E = m) :
    Rare (Miss.{w} l r T n (threshold b m (Fintype.card I) * n))
      (m * Real.exp (-(n:ℝ))) := by
  induction m generalizing E I n with
  | zero =>
    have empty := Fintype.card_eq_zero_iff.mp hm
    have no (c : E → X → Bool) : ¬ Miss.{w} l r T n (threshold b 0 (Fintype.card I) * n) c := by
      rintro ⟨K,_,_,ψ,⟨U,hu,eq⟩,bad⟩
      simp only [threshold,one_mul] at bad
      exact bad ⟨_,hu,fun x _ => eq x (fun _ e => isEmptyElim e)⟩
    simp [Rare,bit,no]
  | succ m ih =>
    cases isEmpty_or_nonempty X with
    | inl emp =>
      have no (c : E → X → Bool) :
          ¬ Miss.{w} l r T n (threshold b (m+1) (Fintype.card I) * n) c := by
        rintro ⟨K,_,_,ψ,_,bad⟩
        exact bad ⟨0,Cost.zero.mono (Nat.zero_le _),fun x _ => isEmptyElim (x (Classical.arbitrary I))⟩
      simp only [Rare,bit,no,↓reduceIte,sum_const_zero]; positivity
    | inr hx =>
      obtain ⟨e⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card E by omega)
      let d := Fintype.card I
      let t := liftSize d b * n
      have nt : n ≤ t := Nat.le_mul_of_pos_left n (by unfold liftSize; positivity)
      have edge : Fintype.card (Other e) = m := by rw [card_other,hm]; omega
      have rem := ih (reduced l e) (reduced r e) (fun j he => ne j.val (Option.some.inj he))
        (liftTable (l e) (r e) T) t (lift_degree _ _ T b hd) (hn.trans nt) edge
      let q := fun c => BoxFailure.{w} (l e) (r e) T (prior l r e c) b n
      have test (c) : Rare (q c) (Real.exp (-(n:ℝ))) :=
        edge_box.{w} hx.some (l e) (r e) (ne e) T (prior l r e c) b n hd hn
      have both := pair_draw e (q := q) rem test
      apply both.mono
      · rintro c ⟨K,_,_,ψ,fit,bad⟩
        let a := fun j : Other e => c j.val
        by_cases fail : BoxFailure.{w} (l e) (r e) T (prior l r e a) b n (c e)
        · exact Or.inr fail
        have eq : sample l r c = fun i => prior l r e a i ∩ cut (l e) (r e) (c e) i :=
          funext (sample_split l r e c)
        rw [eq] at fit
        have lift : Fits (selector (l e) (r e) (ψ ∘ T))
            (fun i => Option.elim i Set.univ (prior l r e a)) t := by
          by_contra h
          exact fail ⟨K,inferInstance,inferInstance,ψ,fit,h⟩
        left
        refine ⟨K,inferInstance,inferInstance,ψ,?_,?_⟩
        · rw [selector_map,prior_eq]; exact lift
        · rw [selector_map]
          intro comp
          apply bad
          have ret := undo e (ne e) comp
          rw [threshold]
          simpa only [Fintype.card_option,hm,t,d,Nat.mul_assoc] using ret
      · rw [Nat.cast_succ,add_mul,one_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (neg_le_neg (by exact_mod_cast nt))) (Nat.cast_nonneg m)) le_rfl

end PartitionRank
end
