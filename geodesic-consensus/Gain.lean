module

public import MaskVariance
public import Probe

@[expose] public section

namespace GeodesicConsensus
open Finset
open scoped Classical
noncomputable section
variable {I : Type} [DecidableEq I] [Fintype I]

lemma fair_sub (f g : Word I → ℝ) : fair (fun x => f x - g x) = fair f - fair g := by
  unfold fair; rw [sum_sub_distrib,mul_sub]

lemma fair_comm (f : Word I → Word I → ℝ) :
    fair (fun x => fair (f x)) = fair (fun y => fair fun x => f x y) := by
  unfold fair; rw [← mul_sum,← mul_sum,sum_comm]

lemma fair_positive {f : Word I → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ fair f := by
  rw [← fair_const (I := I) 0]; exact fair_mono h

/-- Average over the indicated coordinates, leaving the exterior fixed. -/
def smooth (S : Finset I) (f : Word I → ℝ) (x : Word I) := fair fun z => f (pin S z x)

lemma fair_smooth (S : Finset I) (f : Word I → ℝ) : fair (smooth S f) = fair f := by
  unfold smooth; rw [fair_comm]; exact fair_pin S f

lemma smooth_sub (S : Finset I) (f g : Word I → ℝ) :
    smooth S (fun x => f x - g x) = fun x => smooth S f x - smooth S g x := by
  funext; exact fair_sub _ _

lemma smooth_union (S T : Finset I) (f : Word I → ℝ) :
    smooth T (smooth S f) = smooth (S ∪ T) f := by
  funext x
  unfold smooth; rw [fair_comm,← fair_pin S (fun a => f (pin (S ∪ T) a x))]
  congr 1; funext z; congr 1; funext w
  congr 1; funext i; by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp [pin,hs,ht]

lemma smooth_absorb {S T : Finset I} (sub : S ⊆ T) (f g : Word I → ℝ) :
    fair (fun x => smooth T f x*g x) = fair (fun x => smooth T f x*smooth S g x) := by
  rw [← fair_smooth S (fun x => smooth T f x*g x)]
  congr 1; funext x
  change fair (fun z => smooth T f (pin S z x)*g (pin S z x)) = _
  unfold smooth
  rw [← fair_mul]
  congr 1; funext z
  have e (w) : pin T w (pin S z x) = pin T w x := by
    funext i
    by_cases hs : i ∈ S
    · simp [pin,sub hs]
    · simp [pin,hs]
  simp only [e]

lemma orthogonal {S T : Finset I} (sub : S ⊆ T) (f : Word I → ℝ) :
    fair (fun x => (smooth S f x)^2) - fair (fun x => (smooth T f x)^2) =
      fair (fun x => (smooth S f x - smooth T f x)^2) := by
  have cross := (smooth_absorb sub f f).symm.trans (smooth_absorb (Subset.refl T) f f)
  simp only [← sq] at cross
  have e : (fun x => (smooth S f x-smooth T f x)^2) = (fun x =>
      (smooth S f x)^2 - 2*(smooth T f x*smooth S f x) + (smooth T f x)^2) := by funext; ring
  rw [e,fair_add,fair_sub,fair_mul,cross]; ring

@[simp] lemma smooth_empty (f : Word I → ℝ) : smooth ∅ f = f := by
  funext x
  have e (z : Word I) : pin ∅ z x = x := by funext; simp [pin]
  simp [smooth,e]

lemma contract_square (S : Finset I) (f : Word I → ℝ) :
    fair (fun x => (smooth S f x)^2) ≤ fair (fun x => f x^2) := by
  have e := orthogonal (empty_subset S) f
  rw [smooth_empty] at e
  exact sub_nonneg.mp (e.symm ▸ fair_positive (fun x => sq_nonneg (f x - smooth S f x)))

def gain (f : Word I → ℝ) (S : Finset I) := fair (fun x => f x^2) - fair (fun x => (smooth S f x)^2)

@[simp] lemma gain_empty (f : Word I → ℝ) : gain f ∅ = 0 := by simp [gain]

lemma gain_diminishing (f : Word I → ℝ) : Diminishing (gain f) := by
  intro S U sub i
  have delta (T : Finset I) : gain f (insert i T) - gain f T =
      fair (fun x => (smooth T f x-smooth (insert i T) f x)^2) := by
    unfold gain; rw [← orthogonal (subset_insert _ _)]; ring
  rw [delta,delta]
  refine ⟨fair_positive (fun _ => sq_nonneg _),?_⟩
  have e := contract_square U (fun x => smooth S f x - smooth (insert i S) f x)
  rw [smooth_sub,smooth_union,smooth_union,insert_union,union_eq_right.mpr sub] at e
  exact e

def event (H : Set (Word I)) := fun x => bit (x ∈ H)

def spread (S : Finset I) (H : Set (Word I)) : Set (Word I) := {x | ∃ z, pin S z x ∈ H}

lemma gain_event (H : Set (Word I)) (S : Finset I) :
    gain (event H) S = density H - fair (fun x => event H x * smooth S (event H) x) := by
  have e := smooth_absorb (Subset.refl S) (event H) (event H)
  have one : (fun x => event H x^2) = event H := by
    funext; unfold event bit; split <;> norm_num
  have comm (x) : event H x*smooth S (event H) x = smooth S (event H) x*event H x := mul_comm _ _
  unfold gain
  rw [one]; simp_rw [comm,e,← sq]
  rfl

lemma gain_spread (H : Set (Word I)) (S : Finset I) :
    density H + gain (event H) S ≤ density (spread S H) := by
  rw [gain_event]
  have eq : density H = fair (smooth S (event H)) := (fair_smooth S (event H)).symm
  conv_lhs => enter [2,1]; rw [eq]
  unfold density
  rw [← fair_sub,← fair_add]
  apply fair_mono; intro x
  have self : pin S x x = x := by funext; simp [pin]
  by_cases hx : x ∈ H
  · have he : x ∈ spread S H := ⟨x,self.symm ▸ hx⟩
    simp [hx,he,event]
  · have e : event H x = 0 := bit_false hx
    rw [bit_false hx,e,zero_mul,sub_zero,zero_add]
    conv_rhs => rw [← fair_const (I := I) (bit _)]
    exact fair_mono fun z => bit_mono fun g => ⟨z,g⟩

lemma mean_gain (H : Set (Word I)) {t : ℝ} (ht : t ∈ Set.Ico (0:ℝ) 1) :
    density H - density H^(2/(2-t)) ≤ toss univ t (gain (event H)) := by
  have bound := noise_bound H ht
  have e (x : Word I) :
      toss univ t (fun R => toss R (1/2) fun Z => bit (resample x R Z ∈ H)) =
      toss univ t (fun R => smooth R (event H) x) := by
    have q := frozen_fair t ∅ x H
    have empty (y : Word I) : pin ∅ x y = y := by funext; simp [pin]
    simpa only [frozen,empty,sdiff_empty,smooth,event] using q
  simp_rw [e,← toss_mul] at bound
  have eq : gain (event H) = fun S => density H - fair (fun x => event H x * smooth S (event H) x) :=
    funext (gain_event H)
  rw [eq,toss_sub,toss_const,toss_fair]
  exact sub_le_sub_left bound _

lemma gain_compl (H : Set (Word I)) : gain (event Hᶜ) = gain (event H) := by
  have residual (f : Word I → ℝ) (S : Finset I) :
      gain f S = fair (fun x => (f x - smooth S f x)^2) := by
    simpa only [smooth_empty,gain] using orthogonal (empty_subset S) f
  have e : event Hᶜ = fun x => 1-event H x := by
    funext x; by_cases hx : x ∈ H <;> simp [event,hx]
  funext S
  rw [residual,residual,e,smooth_sub]
  have one : smooth S (fun _ => (1:ℝ)) = fun _ => 1 := by funext; simp [smooth]
  rw [one]; congr 1; funext; ring

lemma density_compl (H : Set (Word I)) : density Hᶜ = 1-density H := by
  have e : (fun x => bit (x ∈ Hᶜ)) = fun x => 1-bit (x ∈ H) := by
    funext x; by_cases hx : x ∈ H <;> simp [hx]
  unfold density; rw [e,fair_sub,fair_const]

def rare (H : Set (Word I)) := min (density H) (1-density H)

lemma rare_gain (H : Set (Word I)) {t : ℝ} (ht : t ∈ Set.Ico (0:ℝ) 1) :
    rare H - rare H^(2/(2-t)) ≤ toss univ t (gain (event H)) := by
  unfold rare
  rcases le_total (density H) (1-density H) with le | le
  · rw [min_eq_left le]; exact mean_gain H ht
  · rw [min_eq_right le,← density_compl,← gain_compl H]
    exact mean_gain _ ht

end
end GeodesicConsensus
