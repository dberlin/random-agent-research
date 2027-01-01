module

public import PromiseExtractionStart

@[expose] public section
noncomputable section
namespace PartialComposition.BinExtraction
open Finset
open scoped Classical
open Weighted

open Spectral ParityReset
variable {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]
    {g : ∀ i, Promise (Cube (J i))} {f : Promise (Cube I)} {D j : ℕ} {S : Finset ℕ}

omit [Fintype I] in
lemma ready_plug {z : Cube I} {x : Blocks J} (out : ready g D (insert j S) z x)
    {y : Blocks (Group J D (actual g) j)}
    (inside : complete (localInner g D j) y (restrictSigns z)) : ready g D S z (plug x y) := by
  intro i e hi
  by_cases fit : bucket D (actual g i) = j
  · simpa only [plug,dite_eq_left fit] using! inside ⟨i,fit⟩
  have miss : bucket D (actual g i) ∉ insert j S := by simp [fit,hi]
  simpa only [plug,dite_eq_right fit] using out i e miss

lemma State.advance {q : Cube I → Blocks J → ℝ} (h : State g f D S q)
    (sub : S ⊆ stages D (actual g)) (fresh : j ∉ S)
    (P : System (localInner g D j) (16384*2^j)) : State g f D (insert j S) (sweep P q) := by
  have err (z : Cube I) (x : Blocks J) :
      |avg P (fun y => q z (plug x y)) (restrictSigns z) - sweep P q z x| ≤ toll (depth D j) := by
    apply deviation P (n:=2^j) (by positivity) le_rfl _ (plug_inside (h.raw z) x)
    intro y
    exact (h.cap z _).trans (by linarith only [bill_limit S sub])
  have next : bill D (insert j S) = toll (depth D j) + bill D S := by simp only [bill,sum_insert fresh]
  constructor
  · intro z
    exact sweep_raw P z (h.raw z)
  · intro x
    rw [card_insert_of_notMem fresh,Nat.add_mul (S.card+1) 1,one_mul,Nat.add_comm _ (D*charge)]
    exact sweep_signs P x h.price
  · intro z x
    have a := abs_le.mp (avg_cap P (fun y => q z (plug x y)) (restrictSigns z)
      (1+bill D S) (fun _ => h.cap z _))
    have b := abs_le.mp (err z x)
    rw [next,abs_le]
    constructor <;> linarith only [a,b]
  · intro z b hb x hx
    have low := avg_floor P (fun y => q z (plug x y)) (restrictSigns z) (1/3 - bill D S) (sgn b)
      (fun _ hy => h.valid z b hb _ (ready_plug hx hy))
    have a := abs_le.mp (err z x)
    rw [next]
    cases b <;> simp only [sgn,Bool.false_eq_true,ite_true,ite_false,one_mul,neg_one_mul] at low ⊢ <;>
      linarith only [low,a]

theorem sweep_all (both : ∀ i, Unbounded.Nonconstant (g i)) {p : Blocks J → ℝ}
    (h : Approx (blocks J) (composition f g) D p (1/3)) :
    ∃ q, State g f D (stages D (actual g)) q := by
  have pos (i) : 0 < actual g i := Unbounded.bdeg_pos (both i)
  suffices all : ∀ T ⊆ stages D (actual g), ∃ q, State g f D T q from all _ (Subset.refl _)
  intro T
  induction T using Finset.induction_on with
  | empty => exact fun _ => start both h
  | @insert i T fresh ih =>
    intro sub
    obtain ⟨hi,hs⟩ := insert_subset_iff.mp sub
    obtain ⟨q,a⟩ := ih hs
    exact ⟨_,a.advance hs fresh (samples g D (stage_pos hi) pos)⟩

end PartialComposition.BinExtraction
