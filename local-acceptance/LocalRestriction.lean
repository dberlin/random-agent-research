import LocalCuts
import LocalTransfer

namespace LocalAcceptance
open Finset
open scoped Classical
noncomputable section
variable {m K r q H L C d : ℕ} {G : Program m}

/-- All two-colorings of exactly these cuts. -/
def colorings (G : Program m) : List (Segment G) → Finset (List (Segment G))
  | [] => {[]}
  | s :: p => ((univ : Finset Bool) ×ˢ colorings G p).image fun z => {s with red := z.1} :: z.2

theorem coloring_count (p : List (Segment G)) : (colorings G p).card ≤ 2^p.length := by
  induction p with
  | nil => simp [colorings]
  | cons a p ih =>
    rw [colorings,List.length_cons,pow_succ,mul_comm]
    apply card_image_le.trans
    rw [card_product, card_univ, Fintype.card_bool]
    exact Nat.mul_le_mul_left _ ih

/-- Weight of a *particular* live set, not the total weight of the layer. -/
def retention (p : ℝ) (m M : ℕ) := p^M * (1-p)^(m-M)

theorem retention_total (p : ℝ) (m : ℕ) :
    (∑ M ∈ range (m+1), retention p m M * (m.choose M : ℝ)) = 1 := by
  unfold retention
  rw [← add_pow, show p + (1-p) = 1 by ring, one_pow]

/-- Passing from Bernoulli retention to one uniform-cardinality layer
loses no fraction of the successful trials. -/
theorem select_layer {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (ok : ℕ → Prop)
    (mass : ℕ → ℕ) (n : ℕ)
    (h : (n : ℝ) < q * ∑ M ∈ range (m+1), retention p m M *
      (if ok M then (mass M : ℝ) else 0)) :
    ∃ M ∈ range (m+1), ok M ∧ n * m.choose M < q * mass M := by
  by_contra! hn
  apply h.not_ge
  rw [mul_sum]
  calc
    _ ≤ ∑ M ∈ range (m+1), n * (retention p m M * (m.choose M : ℝ)) := by
      refine sum_le_sum fun M hm => ?_
      have hw : 0 ≤ retention p m M := mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _)
      by_cases ho : ok M
      · rw [ite_eq_left ho, mul_left_comm, mul_left_comm (n:ℝ)]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hn M hm ho) hw
      · rw [ite_eq_right ho, mul_zero, mul_zero]; positivity
    _ = _ := by rw [← mul_sum, retention_total, mul_one]

/-- Geometric and numerical constraints on a usable layer. They refer
only to sizes; there is no primality or column condition here. -/
def usable (s : Scale) (m d L H C q n M colors : ℕ) := s.M = M ∧ window m d C s ∧
  numeric s m L H colors ∧ 2*q*s.e ≤ n

def richPairs (s : Scale) (G : Program m) (p : List (Segment G)) (Y : Finset (Cube m)) :=
  ∑ y ∈ Y, ((live m s.M).filter (rich s G (colorings G p) y)).card

/-- The remaining decision-list/entropy input. No primality restriction
on Y: all that is used is its density and a fixed schedule of short
segments, each of which has a consistent realization at each y. -/
def SparseEstimate (G : Program m) (K r q L H d C : ℕ) :=
  ∀ p ∈ schedules G (width K m r) r, valid G p → ∀ Y : Finset (Cube m), Y.Nonempty →
    (∀ y ∈ Y, part G p false y ∅) →
    2^m ≤ (G.size*G.size*(width K m r + 1))^r * Y.card * 2^L →
    ∃ (θ : ℝ) (s : ℕ → Scale), 0 ≤ θ ∧ θ ≤ 1 ∧
      (Y.card : ℝ) < q * ∑ M ∈ range (m+1), retention θ m M *
        (if usable (s M) m d L H C q Y.card M (colorings G p).card
        then (richPairs (s M) G p Y : ℝ) else 0)

private theorem enough_pairs {n a z u e : ℕ} (hq : 0 < q) (hz : 2*q ≤ z)
    (he : 2*q*e ≤ n) (hu : n*a < q*u) : (n + e*z)*a ≤ u*z := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2*q)
  calc
    _ = 2*q*(n*a) + (2*q*e)*(z*a) := by ring
    _ ≤ z*(n*a) + n*(z*a) := Nat.add_le_add (Nat.mul_le_mul_right _ hz) (Nat.mul_le_mul_right _ he)
    _ = (n*a)*(2*z) := by ring
    _ ≤ (q*u)*(2*z) := Nat.mul_le_mul_right _ hu.le
    _ = _ := by ring

theorem sparse_to_restrictions (hr : 0 < r) (hq : 0 < q) (hh : 0 < H) (hm : 2*q ≤ m)
    (hl : Nat.clog 2 m ≤ L) (ht : G.deadline ≤ K*m) (h : SparseEstimate G K r q L H d C) :
    RestrictionEstimate G L H d C := by
  intro X hx hlarge
  have hp : X.Nonempty := by
    apply card_pos.mp
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0, zero_mul] at hlarge
    exact (Nat.two_pow_pos _).not_ge hlarge
  obtain ⟨p,Y,hp',hv,hY,hne,hseg,hsize⟩ := common_schedule (G := G) hr
    (ht.trans (width_covers K m hr)) hp (fun _ hy => (mem_filter.mp (hx hy)).2)
  obtain ⟨θ,s,hθ,hθ',htrial⟩ := h p hp' hv Y hne hseg (hlarge.trans (Nat.mul_le_mul_right _ hsize))
  obtain ⟨M,_,hgood,hmass⟩ := select_layer (m := m) (q := q) hθ hθ'
    (fun M => usable (s M) m d L H C q Y.card M (colorings G p).card)
    (fun M => richPairs (s M) G p Y) Y.card htrial
  obtain ⟨he,hw,hn,he'⟩ := hgood
  refine ⟨s M,colorings G p,Y,hY,hne,hw,hn,?_⟩
  apply enough_pairs hq _ he'
  · rw [he]; rwa [richPairs,he] at hmass
  · apply hm.trans
    rw [← Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
    exact hl.trans (Nat.le_mul_of_pos_left _ hh)

#print axioms select_layer
#print axioms sparse_to_restrictions
end
end LocalAcceptance
