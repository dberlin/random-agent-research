module

public import Exposure
public import Band
public import Expectation

@[expose] public section
namespace GeodesicConsensus.Exposure
open Finset Equiv Real
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

private lemma iter (P : Finset I) (F : Perm I → ℝ) {d : ℝ}
    (lip : ∀ (α σ : Perm I) (a b : I), |F (α * swap a b * σ) - F (α * σ)| ≤ d) :
    (∑ σ, exp (avg P F σ)) ≤ (∑ σ, exp (avg ∅ F σ)) * exp (P.card * (d^2/2)) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert i P hi ih =>
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,exp_add,← mul_assoc]
    exact (step P i hi F lip).trans (mul_le_mul_of_nonneg_right ih (exp_pos _).le)

omit [Fintype I] in
private lemma conjugate (σ : Perm I) (a b : I) :
    swap a b * σ = σ * swap (σ.symm a) (σ.symm b) := by
  ext i
  change swap a b (σ i) = σ (swap (σ.symm a) (σ.symm b) i)
  by_cases x : i = σ.symm a
  · subst i; simp
  by_cases y : i = σ.symm b
  · subst i; simp
  rw [swap_apply_of_ne_of_ne x y,swap_apply_of_ne_of_ne (fun e => x (σ.eq_symm_apply.mpr e))
    (fun e => y (σ.eq_symm_apply.mpr e))]

omit [DecidableEq I] in
private lemma small_class (S : Word I) : ∃ b : Bool,
    (univ.filter fun i => S i = b).card = min (ones S) (Fintype.card I - ones S) := by
  have yes : (univ.filter fun i => S i = true).card = ones S := by rw [ones_card,Fintype.card_subtype]
  have no : (univ.filter fun i => S i = false).card = ones (antipode S) := by
    rw [ones_card,Fintype.card_subtype]; simp [antipode]
  have e := ones_opposite S
  rcases le_total (ones S) (Fintype.card I - ones S) with h|h
  · exact ⟨true,yes.trans (min_eq_left h).symm⟩
  · exact ⟨false,by omega⟩

private lemma complete (S : Word I) (b : Bool) (g : Word I → ℝ) (σ : Perm I) :
    avg (univ.filter fun i => S i = b) (fun τ => g (S ∘ τ)) σ = g (S ∘ σ) := by
  let P := univ.filter fun i => S i = b
  have keep (τ : Perm I) (ht : τ ∈ fixes P) : g (S ∘ (τ * σ)) = g (S ∘ σ) := by
    apply congrArg g; funext i
    change S (τ (σ i)) = S (σ i)
    by_cases h : S (σ i) = b
    · rw [mem_fixes.mp ht (σ i) (mem_filter.mpr ⟨mem_univ _,h⟩)]
    by_cases e : S (τ (σ i)) = b
    · have fixed := mem_fixes.mp ht (τ (σ i)) (mem_filter.mpr ⟨mem_univ _,e⟩)
      exact absurd (by rwa [τ.injective fixed] at e : S (σ i) = b) h
    cases b <;> simp at e h <;> rw [e,h]
  unfold avg; rw [sum_congr rfl keep,sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ (fixes_pos P).ne']

private lemma initial (S : Word I) (g : Word I → ℝ) (σ : Perm I) :
    avg ∅ (fun τ => g (S ∘ τ)) σ = layerMean (ones S) g := by
  have all : fixes (∅ : Finset I) = univ := by ext; simp
  rw [avg,all,card_univ]
  have shift : ∑ τ : Perm I, g (S ∘ (τ*σ)) = orbitSum g S :=
    Equiv.sum_comp (Equiv.mulRight σ) (fun τ => g (S ∘ τ))
  rw [shift]
  exact (div_eq_iff (by positivity : (Fintype.card (Perm I) : ℝ) ≠ 0)).mpr
    ((orbit_identity g (x := S) rfl).trans (mul_comm _ _))

/-- Expose only the smaller class. The statistic need only be Lipschitz
on the layer in question. The empty and full layers have zero cost. -/
theorem split_mgf (g : Word I → ℝ) {k : ℕ} (hk : k ≤ Fintype.card I) {d : ℝ}
    (lip : ∀ x ∈ layer I k, ∀ a b : I, |g (x ∘ swap a b) - g x| ≤ d) (t : ℝ) :
    layerMean k (fun x => exp (t * (g x - layerMean k g))) ≤
      exp ((min k (Fintype.card I-k) : ℕ) * ((|t| * d)^2/2)) := by
  obtain ⟨S,hs⟩ := layer_nonempty (J := I) hk
  have wt := mem_layer.mp hs
  obtain ⟨b,hb⟩ := small_class S
  let P := univ.filter fun i => S i = b
  let u := fun x => t * (g x - layerMean k g)
  have zero : layerMean k u = 0 := by
    have pos : (0:ℝ) < (layer I k).card := Nat.cast_pos.mpr (card_pos.mpr ⟨S,hs⟩)
    unfold u layerMean
    rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_div_cancel₀ _ pos.ne',sub_self,mul_zero,zero_div]
  have h := iter P (fun σ => u (S ∘ σ)) (d := |t| * d) (by
    intro α σ a c
    rw [mul_assoc,conjugate,← mul_assoc]
    let x := S ∘ (α * σ)
    have hx : x ∈ layer I k := by
      apply mem_layer.mpr
      exact (Equiv.sum_comp (α*σ) (fun i => (S i).toNat)).trans wt
    change |t * (g (x ∘ swap (σ.symm a) (σ.symm c)) - layerMean k g) - t * (g x - layerMean k g)| ≤ _
    rw [← mul_sub,sub_sub_sub_cancel_right,abs_mul]
    exact mul_le_mul_of_nonneg_left (lip x hx _ _) (abs_nonneg _))
  unfold P at h
  simp only [complete,initial,hb,wt,zero,exp_zero,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  have total : (∑ σ : Perm I, exp (u (S ∘ σ))) =
      (Fintype.card (Perm I) : ℝ) * layerMean k (fun x => exp (u x)) :=
    orbit_identity (fun x => exp (u x)) wt
  rw [total] at h
  exact le_of_mul_le_mul_left h (by positivity)

end
end GeodesicConsensus.Exposure
