module

public import PromisePriceAccounting

@[expose] public section
noncomputable section
namespace PartialComposition.PriceDensity
open Finset BinExtraction Spectral Weighted ParityReset
open scoped Classical
variable {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]
    {g : ∀ i, Promise (Cube (J i))} {f : Promise (Cube I)} {D j q : ℕ} {S : Finset ℕ}

/-- Before sweeping the zero-price bin this quantifier still includes it. -/
def legalRest (g : ∀ i, Promise (Cube (J i))) (D : ℕ) (S : Finset ℕ) (z : Cube I) (x : Blocks J) :=
  ∀ i, bucket D (actual g i) ∉ S → g i (x i) = some (z i)

omit [Fintype I] in
lemma legal_plug {z : Cube I} {x : Blocks J} (out : legalRest g D (insert j S) z x)
    {y : Blocks (Group J D (actual g) j)}
    (inside : complete (localInner g D j) y (restrictSigns z)) : legalRest g D S z (plug x y) := by
  intro i hi
  by_cases fit : bucket D (actual g i) = j
  · simpa only [plug,dite_eq_left fit] using! inside ⟨i,fit⟩
  have miss : bucket D (actual g i) ∉ insert j S := by simp [fit,hi]
  simpa only [plug,dite_eq_right fit] using out i miss

structure Stage (q D : ℕ) (g : ∀ i, Promise (Cube (J i))) (f : Promise (Cube I))
    (S : Finset ℕ) (p : Cube I → Blocks J → ℝ) : Prop where
  mix : Mix (actual g) J q D (funds q D (actual g) S) p
  cap : ∀ z x, |p z x| ≤ 1 + noise D S
  valid : ∀ z b, f z = some b → ∀ x, legalRest g D S z x → 1/3-noise D S ≤ sgn b*p z x

lemma start_stage {p : Blocks J → ℝ} (h : Approx (blocks J) (composition f g) D p (1/3)) :
    Stage q D g f ∅ (fun _ => p) := by
  constructor
  · simpa only [one_mul] using (Mix.term (Budget.const (w:=actual g) (x:=bit) 1) h.1 le_rfl
      (show q^2*0 + rate q*D ≤ funds q D (actual g) ∅ by simp [funds]))
  · intro _ x; simpa [noise] using h.2.1 x
  intro z b hz x hx
  have e : complete g x z := fun i => hx i (notMem_empty _)
  simpa [noise] using h.2.2 x b ((complete_value f e).trans hz)

lemma next_stage {p} (h : Stage q D g f S p) (inside : S ⊆ range (topBin D+1)) (fresh : j ∉ S)
    {K : Kernel (Group J D (actual g) j)} (safe : Safe (localInner g D j) D (topBin D-j) K)
    (cost : Efficient q D j (actual g) K) : Stage q D g f (insert j S) (process K p) := by
  have near : 1 + noise D S ≤ 2 := by linarith only [noise_bound S inside]
  have step : noise D (insert j S) = noise D S + toll (topBin D-j) := by
    rw [noise,noise,sum_insert fresh,add_comm]
  constructor
  · rw [show funds q D (actual g) (insert j S) = funds q D (actual g) S + extra q D (actual g) j by
      rw [funds,funds,sum_insert fresh]; omega]
    exact h.mix.advance cost
  · intro z x
    rw [step,← add_assoc]
    exact safe.cap (plug_inside (h.mix.raw z) x) (fun _ => h.cap z _) near (restrictSigns z)
  intro z b hb x hx
  rw [step,← sub_sub]
  exact safe.floor _ (plug_inside (h.mix.raw z) x) (fun _ => (h.cap z _).trans near) _ _ b
    (fun _ hy => h.valid z b hb _ (legal_plug hx hy))

lemma sweep_stages (both : ∀ i, Unbounded.Nonconstant (g i)) (hq : 0 < q) (dp : 0 < D)
    {p : Blocks J → ℝ} (h : Approx (blocks J) (composition f g) D p (1/3))
    (S : Finset ℕ) (sub : S ⊆ range (topBin D+1)) : ∃ a, Stage q D g f S a := by
  induction S using Finset.induction_on with
  | empty => exact ⟨_,start_stage h⟩
  | @insert j T fresh ih =>
    obtain ⟨hj,hs⟩ := insert_subset_iff.mp sub
    obtain ⟨a,e⟩ := ih hs
    obtain ⟨K,u,v⟩ := local_transfer both hq dp (Nat.le_of_lt_succ (mem_range.mp hj))
    exact ⟨_,next_stage e hs fresh u v⟩

/-- Parametric form; `q` can be chosen after the physical approximant. -/
theorem extraction (both : ∀ i, Unbounded.Nonconstant (g i)) (hq : 0 < q) (dp : 0 < D)
    {p : Blocks J → ℝ} (h : Approx (blocks J) (composition f g) D p (1/3)) :
    q^2 * price (actual g) f ≤ 3*charge * (12*q^3*D + ∑ i, actual g i) := by
  let S := range (topBin D+1)
  obtain ⟨a,e⟩ := sweep_stages both hq dp h S (Subset.refl _)
  let x : Blocks J := fun _ _ => true
  have valid (z : Cube I) : legalRest g D S z x := fun i hi =>
    (hi (mem_range.mpr (Nat.lt_succ_of_le (min_le_right ..)))).elim
  have b := noise_bound (D:=D) S (Subset.refl _)
  have endCost : price (actual g) f ≤ 3*(funds q D (actual g) S / q^2) := by
    apply restore (q:=fun z => a z x) (e.mix.finish hq x)
    · intro z; exact (e.cap z x).trans (by linarith only [b])
    intro z c hz
    exact le_trans (by linarith only [b]) (e.valid z c hz x (valid z))
  apply (Nat.mul_le_mul_left _ endCost).trans
  rw [mul_left_comm,Nat.mul_assoc 3 charge]
  exact Nat.mul_le_mul_left _ ((Nat.mul_div_le _ _).trans (funds_limit _ hq dp))

end PartialComposition.PriceDensity
