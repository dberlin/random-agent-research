module

public import PromiseExtractionSweep

@[expose] public section
noncomputable section
namespace PartialComposition.BinExtraction
open Finset
open scoped Classical
open Weighted

open Spectral ParityReset
variable {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]
    {g : ∀ i, Promise (Cube (J i))} {f : Promise (Cube I)} {D j : ℕ} {S : Finset ℕ}

open Round

omit [Fintype I] in
lemma cubic_cost {w : I → ℕ} {q : Cube I → ℝ} (d : Budget w bit D q) :
    Budget w bit (3*D) (fun z => cubic (q z)) := by
  have sqr := (d.mul d).mul d
  rw [show D+D+D = 3*D by omega] at sqr
  convert (((d.smul 3).mono (show D ≤ 3*D by omega)).sub sqr).smul (1/2) using 1
  funext z
  unfold cubic
  ring

omit [Fintype I] in
lemma restore {w : I → ℕ} {q : Cube I → ℝ} (d : Budget w bit D q)
    (cap : ∀ z, |q z| ≤ 1+2/31)
    (hit : ∀ z b, f z = some b → 1/3-2/31 ≤ sgn b*q z) : price w f ≤ 3*D := by
  let y (z : Cube I) := (31/33)*q z
  have h (z) : |y z| ≤ 1 := by
    rw [show y z = 31/33*q z from rfl,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<31/33)]
    linarith only [cap z]
  apply Nat.sInf_le (s:=costs w f)
  refine ⟨_,cubic_cost (d.smul (31/33)),fun z => preserves (h z) 1,?_⟩
  intro z b hz
  have lo : 1/4 ≤ sgn b*y z := by unfold y; linarith only [hit z b hz]
  have hi : sgn b*y z ≤ 1 := (le_abs_self _).trans (by rw [abs_mul,abs_sgn,one_mul]; exact h z)
  have a := amplify_quarter lo hi
  change 1/3 ≤ sgn b*iter 1 (y z)
  change 1/3 ≤ iter 1 (sgn b*y z) at a
  cases b <;> simpa only [sgn,Bool.false_eq_true,ite_false,ite_true,neg_one_mul,one_mul,Round.odd] using a

lemma exhausted (D : ℕ) (z : Cube I) (x : Blocks J) : ready g D (stages D (actual g)) z x := by
  intro i ne no
  exact (no (mem_erase.mpr ⟨ne,mem_image.mpr ⟨i,mem_univ i,rfl⟩⟩)).elim

theorem extracted (both : ∀ i, Unbounded.Nonconstant (g i)) {p : Blocks J → ℝ}
    (h : Approx (blocks J) (composition f g) D p (1/3)) :
    price (actual g) f ≤ 3*((stages D (actual g)).card+1)*(D*charge) := by
  obtain ⟨q,a⟩ := sweep_all both h
  let x : Blocks J := fun _ _ => true
  have b := bill_limit (D:=D) (w:=actual g) _ (Subset.refl _)
  rw [Nat.mul_assoc]
  apply restore (q:=fun z => q z x) (a.price x)
  · intro z
    exact (a.cap z x).trans (by linarith only [b])
  · intro z c hz
    exact le_trans (by linarith only [b]) (a.valid z c hz x (exhausted D z x))

end PartialComposition.BinExtraction
