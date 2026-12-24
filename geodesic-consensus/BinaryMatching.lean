module

public import Geodesic
public import TagTransport

@[expose] public section
namespace GeodesicConsensus.Reference.Binary
open Finset Transport
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X]

def flag (T : Finset X) (x : X) : ℝ := if x ∈ T then 1 else 0

def tagged (T : Finset X) (f : X → Bool) (a : Bool) (x : X) : ℝ :=
  if a = f x then flag T x else 0

omit [Fintype X] in
private lemma nonneg (T : Finset X) (f : X → Bool) (a : Bool) (x : X) : 0 ≤ tagged T f a x := by
  unfold tagged flag; split_ifs <;> norm_num

private lemma total (T : Finset X) (f : X → Bool) : ∑ a, marginal (tagged T f) a = T.card := by
  unfold marginal; rw [sum_comm]
  simp [tagged,flag]

private lemma red (T : Finset X) (f : X → Bool) :
    marginal (tagged T f) true = ∑ x ∈ T, ((f x).toNat : ℝ) := by
  unfold marginal
  conv_rhs => rw [← show univ.filter (fun x => x ∈ T) = T by ext; simp, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  cases h : f x <;> simp [tagged,flag,h]

def matrix (T : Finset X) (f g : X → Bool) (x y : X) :=
  joint (tagged T f) (tagged T g) (f x) x (g y) y

private lemma entry (T : Finset X) (f g : X → Bool) (a : Bool) (x : X) (b : Bool) (y : X) :
    joint (tagged T f) (tagged T g) a x b y =
      if a = f x then (if b = g y then matrix T f g x y else 0) else 0 := by
  by_cases ha : a = f x
  · subst a
    by_cases hb : b = g y
    · subst b; simp [matrix]
    · simp [joint,spread,tagged,hb]
  · simp [joint,spread,tagged,ha]

private lemma difference (T : Finset X) (f g : X → Bool) :
    (∑ a, |marginal (tagged T f) a - marginal (tagged T g) a|) / 2 =
      |(∑ x ∈ T, ((f x).toNat : ℝ)) - (∑ x ∈ T, ((g x).toNat : ℝ))| := by
  have e := (total T f).trans (total T g).symm
  rw [Fintype.sum_bool,Fintype.sum_bool] at e
  have sub : marginal (tagged T f) false - marginal (tagged T g) false =
      -(marginal (tagged T f) true - marginal (tagged T g) true) := by linarith
  rw [Fintype.sum_bool,sub,abs_neg,red,red]; ring

/-- Two Boolean readings of a common finite population can be aligned at
    exactly the difference of their red counts, with both counting marginals. -/
theorem matching (T : Finset X) (f g : X → Bool) :
    (∀ x y, 0 ≤ matrix T f g x y) ∧
    (∀ x, ∑ y, matrix T f g x y = flag T x) ∧
    (∀ y, ∑ x, matrix T f g x y = flag T y) ∧
    (∑ x, ∑ y, matrix T f g x y * jump (f x) (g y)) =
      |(∑ x ∈ T, ((f x).toNat : ℝ)) - (∑ x ∈ T, ((g x).toNat : ℝ))| := by
  have hp := nonneg T f
  have hq := nonneg T g
  have mass := (total T f).trans (total T g).symm
  refine ⟨fun x y => joint_nonneg hp hq _ x _ y,?_,?_,?_⟩
  · intro x
    have eq := incoming hp hq mass (f x) x
    rw [sum_comm] at eq
    simp only [entry,ite_true,sum_ite_eq',mem_univ] at eq
    simpa [tagged] using eq
  · intro y
    have eq := outgoing hp hq mass (g y) y
    rw [sum_comm] at eq
    simp only [entry,ite_true,sum_ite_eq',mem_univ] at eq
    simpa [tagged] using eq
  · refine Eq.trans ?_ ((disagreement hp hq mass).trans (difference T f g))
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    conv_rhs => arg 2; ext a; rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    have step (a : Bool) : (∑ b ∈ @erase Bool (fun u v => Classical.propDecidable (u = v)) univ a,
        joint (tagged T f) (tagged T g) a x b y) =
        if a = f x then matrix T f g x y * jump (f x) (g y) else 0 := by
      by_cases h : a = f x
      · subst a
        by_cases e : f x = g y
        · simp [entry,jump,e]
        · simp [entry,jump,e,Ne.symm e]
      · simp [entry,h]
    symm
    refine (sum_congr rfl (fun a _ => step a)).trans ?_
    simp

end
end GeodesicConsensus.Reference.Binary
