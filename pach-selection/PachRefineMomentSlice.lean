module

public import PachRefineMomentRescale

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Matrix Real Finset WithLp
variable {d : ℕ} {κ : Fin d → Type*} {y : ∀ i, κ i → Vec d}

def Slice (y : ∀ i, κ i → Vec d) (x f credit : ℝ) : Prop :=
  ∃ (I : Finset (Fin d)) (Y : Fin d → Space d), I.card < d ∧ chosen y I Y ∧
    0 < (gramOn Y I).det ∧ paidLog y (exp (-x)) f + credit ≤
      log (√(gramOn Y I).det) + projectedLog (body y) x I (sp Y I)

lemma Slice.weaken {x f credit next : ℝ} (s : Slice y x f credit) (h : next ≤ credit) :
    Slice y x f next := by
  obtain ⟨I,Y,lt,pick,pos,pay⟩ := s
  exact ⟨I,Y,lt,pick,pos,(add_le_add le_rfl h).trans pay⟩

variable [∀ i, Fintype (κ i)]
  {Q : ∀ i, κ i → Mat d} {L : ∀ i, κ i → ℝ}
  {x f l τ a b s : ℝ} {H T M : Fin d → Mat d} {P : Fin d → Map d}

lemma Lists.slice (h : Lists Q y L (exp (-x))) (hd : 0 < d) (w : Window y x f l)
    (tiny : 10*exp (-x)^2 < 1) (tp : exp (-x) ≤ τ)
    (metric : ∀ i, BodyMetric (body y i) (exp (-x)) τ (H i) (T i) (M i) (P i))
    (sn : 0 ≤ s) (gap : s/2 ≤ b) (af : a ≤ f)
    {J I : Finset (Fin d)} {Y : Fin d → Space d} {p j : ℝ}
    (sub : narrow y (exp (-x)) a ⊆ J) (ij : I ⊆ J) (pick : chosen y I Y)
    (pos : 0 < (gramOn Y I).det) (pn : p = (narrow y (exp (-x)) a).card)
    (jn : 0 ≤ j) (count : (J.card:ℝ) = p+j) (size : x*J.card ≤ 344*d)
    (small : 2*J.card ≤ d) (miss : x*(J.card-I.card:ℕ) ≤ 3*p)
    (gain : (d:ℝ)*(-3*p)+j*(d*log (exp (-s*x)/2)-(-2*d*b*x)) ≤ potential P Y I) :
    Slice y x f (((a-s/2)*p+(b-s)*j)*x-400*(p+j)-d*exp (-s*x)) := by
  have card := card_le_card ij
  have lt : I.card < d := by omega
  have raw := sum_fibers (body_compact y) (fun i => ⟨0,h.body_zero tiny i⟩) h.body_unit
    hd lt (fun i => (metric i).dual.large) pos (fun i => (metric i).image)
  have price : paidLog y (exp (-x)) f + a*x*p-(p+j)-3*p ≤
      ∑ i ∈ univ \ I, log (radius y (exp (-x)) i) := by
    have o := w.omitted af sub ij
    rw [← pn,count] at o
    linarith only [o,miss]
  have debit := h.metric_remaining tp metric pick pos
    ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr card) w.xp.le).trans size)
  have cp : (I.card:ℝ) ≤ p+j := (Nat.cast_le.mpr card).trans_eq count
  have hp : 0 ≤ p := by rw [pn]; positivity
  have result := price_fibers hd (by omega : 2*I.card ≤ d) cp hp jn w.xp.le sn gap
    (w.remaining I) price gain debit raw
  refine ⟨I,Y,lt,pick,pos,?_⟩
  refine le_trans ?_ result
  exact le_of_eq (by ring)

end PachSelection.Refine
