module

public import RankDraw
public import RankRelabel
public import RankEdge

@[expose] public section
noncomputable section
namespace PartitionRank
open Classical GraphWitness Coins Contract MvPolynomial

universe w
variable {I X F σ : Type*} [Field F] [Fintype I] [Fintype σ] [Fintype X]

def liftSize (d b : ℕ) := 2 * (Center.loss (d-2) b + 1)

def BoxFailure (i j : I) (T : (I → X) → MvPolynomial σ F) (A : I → Set X)
    (b n : ℕ) (c : X → Bool) :=
  ∃ (K : Type w) (_ : Field K) (_ : Infinite K) (ψ : MvPolynomial σ F →+* K),
    Fits (ψ ∘ T) (fun t => A t ∩ cut i j c t) n ∧
      ¬ Fits (selector i j (ψ ∘ T)) (fun t => Option.elim t Set.univ A)
        (liftSize (Fintype.card I) b * n)

omit [Fintype I] [Fintype σ] [Fintype X] in
theorem selector_relabel {J : Type*} (e : I ≃ J) (i j : I) (T : (I → X) → F) :
    selector (e i) (e j) (fun x => T (x ∘ e)) = fun y => selector i j T (y ∘ e.optionCongr) := by
  ext y; simp [selector,mark,Function.comp_def]

def liftTable (i j : I) (T : (I → X) → MvPolynomial σ F) (y : Option I → X) :=
  (if y none = y (some i) then T (y ∘ some) else 0) -
  (if y none = y (some j) then T (y ∘ some) else 0)

omit [Fintype I] [Fintype σ] [Fintype X] in
theorem lift_degree (i j : I) (T : (I → X) → MvPolynomial σ F) (b : ℕ)
    (hd : ∀ x, (T x).totalDegree ≤ b) (y : Option I → X) : (liftTable i j T y).totalDegree ≤ b := by
  unfold liftTable
  apply (totalDegree_sub _ _).trans
  apply max_le <;> split <;> first | exact hd _ | simp

omit [Fintype I] [Fintype σ] [Fintype X] in
theorem selector_map {K : Type*} [Field K] (ψ : MvPolynomial σ F →+* K)
    (i j : I) (T : (I → X) → MvPolynomial σ F) :
    ψ ∘ liftTable i j T = selector i j (ψ ∘ T) := by
  funext y
  simp only [Function.comp_apply,liftTable,selector,mark,Pi.sub_apply,map_sub,apply_ite ψ,
    ite_mul,map_zero,zero_mul,one_mul]

/-- A cut chosen after all the other edges only sees the surviving box.
The selector side remains the full label universe. -/
theorem edge_box [Nontrivial I] (o : X) (i j : I) (ne : i ≠ j)
    (T : (I → X) → MvPolynomial σ F) (A : I → Set X) (b n : ℕ)
    (hd : ∀ x, (T x).totalDegree ≤ b) (hn : Fintype.card σ + 1 ≤ n) :
    Rare (BoxFailure.{w} i j T A b n) (Real.exp (-(n:ℝ))) := by
  let k := Fintype.card I - 2
  have card : Fintype.card I = Fintype.card (Slot (Fin k)) := by
    have h := Fintype.one_lt_card (α := I)
    simp only [Slot,Fintype.card_option,Fintype.card_fin,k]; omega
  obtain ⟨e,ei,ej⟩ := label_pair card ne (show (none : Slot (Fin k)) ≠ some none by simp)
  let U := fun x => pad A T (x ∘ e)
  have deg (x) : (U x).totalDegree ≤ b := by
    unfold U pad; split; exact hd _; simp
  apply (Center.one_edge.{w} o U b n deg hn).mono _ le_rfl
  rintro c ⟨K,_,_,ψ,hcut,hbad⟩
  have eq : ψ ∘ U = fun x => pad A (ψ ∘ T) (x ∘ e) := by
    funext x; by_cases h : Accepts A (x ∘ e) <;> simp [U,pad,h]
  refine ⟨K,inferInstance,inferInstance,ψ,?_,?_⟩
  · rw [eq]
    apply (hcut.pad.relabel e).restrict
    intro t x hx
    constructor
    · intro h
      have h' := congrArg e h
      rw [e.apply_symm_apply,ei] at h'
      subst t; exact hx
    · intro h
      have h' := congrArg e h
      rw [e.apply_symm_apply,ej] at h'
      subst t; exact hx
  · intro h
    apply hbad
    rw [eq,← ei,← ej,selector_relabel] at h
    have hc := h.relabel e.optionCongr.symm
    have he : (fun x => selector i j (pad A (ψ ∘ T)) ((x ∘ e.optionCongr.symm) ∘ e.optionCongr)) =
        selector i j (pad A (ψ ∘ T)) := by
      funext x
      exact congrArg _ (show (x ∘ e.optionCongr.symm) ∘ e.optionCongr = x by
        funext t; simp only [Function.comp_apply,Equiv.symm_apply_apply])
    rw [he] at hc
    refine ⟨_,hc.mono ?_,?_⟩
    · unfold liftSize k
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_succ _))
    · intro x hx
      have ha : Accepts A (x ∘ some) := fun t => hx (some t)
      simp only [selector,mark,Pi.sub_apply,pad,ha,↓reduceIte]

end PartitionRank
end
