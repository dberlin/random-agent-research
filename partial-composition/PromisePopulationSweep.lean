module

public import PromisePopulationTensor
public import PromiseQuotientSweep

@[expose] public section
noncomputable section
namespace PartialComposition.Population
open Finset PriceDensity BinExtraction Weighted ParityReset
open scoped Classical
variable {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]
    {g : ∀ i, Promise (Cube (J i))} {f : Promise (Cube I)}
    {D h j : ℕ} {c : I → Fin h} {S : Finset ℕ}

def billAt (D h : ℕ) (S : Finset ℕ) := rate 8*D + ∑ j ∈ S, fee D h j

/-- Blindness is distinct from the weighted degree bound. It permits
varying the signs of a not-yet-read bin without changing the current
polynomial, even if the actual inner functions are pairwise different. -/
structure State (D h : ℕ) (g : ∀ i, Promise (Cube (J i))) (f : Promise (Cube I))
    (S : Finset ℕ) (p : Cube I → Blocks J → ℝ) : Prop where
  mix : Mix (actual g) J 8 D (billAt D h S) p
  blind : ∀ z y, (∀ i, bucket D (actual g i) ∈ S → z i = y i) → p z = p y
  cap : ∀ z x, |p z x| ≤ 1 + 2*noise D S
  valid : ∀ z b, f z = some b → ∀ x, legalRest g D S z x → 3/4-2*noise D S ≤ sgn b*p z x

lemma first {p : Blocks J → ℝ} (a : Approx (blocks J) (composition f g) D p (3/4)) :
    State D h g f ∅ (fun _ => p) := by
  constructor
  · simpa only [one_mul] using (Mix.term (Budget.const (w:=actual g) (x:=bit) 1) a.1 le_rfl
      (show 8^2*0 + rate 8*D ≤ billAt D h ∅ by simp [billAt]))
  · exact fun _ _ _ => rfl
  · intro _ x; simpa [noise] using a.2.1 x
  intro z b hz x hx
  have e : complete g x z := fun i => hx i (notMem_empty _)
  simpa [noise] using a.2.2 x b ((Spectral.complete_value f e).trans hz)

lemma push_bin {p} (s : State D h g f S p) (inside : S ⊆ range (topBin D+1)) (fresh : j ∉ S)
    (sym : Symmetric (actual g) f c) {K : Kernel (Group J D (actual g) j)}
    (safe : floorAt (localInner g D j) D j (localColor c D (actual g) j) K)
    (cost : efficient D h j (actual g) K) : State D h g f (insert j S) (process K p) := by
  have near : 1+2*noise D S ≤ 2 := by linarith only [noise_bound S inside]
  have changeNoise : 2*noise D (insert j S) = 2*noise D S + 2*toll (topBin D-j) := by
    rw [noise,noise,sum_insert fresh,add_comm,mul_add]
  constructor
  · rw [show billAt D h (insert j S) = billAt D h S + fee D h j by
      rw [billAt,billAt,sum_insert fresh]; omega]
    exact advance cost s.mix
  · intro z y eq
    have prior := s.blind z y (fun i hi => eq i (mem_insert_of_mem hi))
    have here : restrictSigns (D:=D) (w:=actual g) (j:=j) z = restrictSigns y :=
      funext fun i => eq i.val (mem_insert.mpr (Or.inl i.property))
    funext x
    unfold process
    rw [prior,here]
  · intro z x
    rw [changeNoise,← add_assoc]
    exact floor_cap safe (PriceQuotient.plug_raw (D:=D) (w:=actual g) (j:=j) (s.mix.raw z) x) (fun _ => s.cap z _) near (restrictSigns z)
  intro z b hb x hx
  rw [changeNoise,← sub_sub]
  apply safe _ (PriceQuotient.plug_raw (D:=D) (w:=actual g) (j:=j) (s.mix.raw z) x) (fun _ => (s.cap z _).trans near) _ _ b
  intro e edge u legal
  obtain ⟨y,fy,out,insideY⟩ := lift_rotation sym e edge z
  have eq : p z = p y := s.blind z y fun i hi => (out i (fun a => fresh (a ▸ hi))).symm
  rw [eq]
  apply s.valid y b (fy.trans hb) _
  apply legal_plug (j:=j)
  · intro i hi
    rw [out i (fun a => hi (mem_insert.mpr (.inl a)))]
    exact hx i hi
  rw [insideY]
  exact legal

theorem sweep (both : ∀ i, Unbounded.Nonconstant (g i)) (dp : 0 < D)
    (sym : Symmetric (actual g) f c) {p : Blocks J → ℝ} (a : Approx (blocks J) (composition f g) D p (3/4))
    (S : Finset ℕ) (sub : S ⊆ range (topBin D+1)) : ∃ u, State D h g f S u := by
  induction S using Finset.induction_on with
  | empty => exact ⟨_,first a⟩
  | @insert j T fresh ih =>
    obtain ⟨hj,hs⟩ := insert_subset_iff.mp sub
    obtain ⟨u,s⟩ := ih hs
    have jle := Nat.le_of_lt_succ (mem_range.mp hj)
    obtain ⟨K,v,cost⟩ := transfer both dp jle (localColor c D (actual g) j)
    exact ⟨_,push_bin s hs fresh sym v cost⟩

end PartialComposition.Population
