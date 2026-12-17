module

public import BuildMasks
public import FourierReduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

@[expose] public section
noncomputable section
namespace GrowingBudget
open Real Finset Filter

/-- Total correlation in nats, times the number of marked points. Each
point has likelihood ratio `1 / reference` in its conditional cell. -/
def Law.totalCorrelation {m r w : ℕ} {L : Lists m r w} (μ : Law L) (R : Finset (Fin r)) :=
  ∑ x ∈ μ.X, -log (μ.reference R x)

/-- Quantitative parameters and restricted-law estimates used after a
restriction is chosen. These bounds do not ask for any masks, completions,
variation sets, products or accepting paths. -/
structure Profile {m r w : ℕ} (L : Lists m r w) (s : Scale) (E : Finset (Input m)) (K : ℝ) where
  μ : Law L
  live_pos : 0 < μ.live.card
  p : Partition r
  full : p.Full (depth K)
  root : p.leaves = univ
  G : Finset (Law.Pair m)
  nonempty : G.Nonempty
  sub : G ⊆ μ.X ×ˢ μ.live
  dense : μ.X.card * μ.live.card ≤ 2 * G.card
  regular : ∀ a ∈ G, μ.Regular a p (depth K) (D K)
  good : Finset (Input m)
  marked : good ⊆ μ.X
  outside : Disjoint good E
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  ℓ : ℕ
  anchors : ℕ
  eligible : ℕ
  t : ℝ
  tpos : 0 < t
  live : a ≤ μ.live.card
  fair_size : (a:ℝ) ≤ exp (-(cap K * log 2)) * ℓ
  enough : 2 * (r+1)^(D K) * ((eligible + (μ.X \ good).card) * μ.live.card + μ.X.card * ℓ) ≤
      μ.X.card * μ.live.card
  red : ∀ R : Finset (Fin r), R.card ≤ D K →
    ∀ x ∈ good, a + (μ.live ∩ R.biUnion (L.touched x)).card ≤ c
  entropy : ∀ R : Finset (Fin r), R.card ≤ D K →
    μ.totalCorrelation R + exp t * (μ.X.card * exp (-(1-log 2)*a) + d * (μ.X.card / (2:ℝ)^a)) ≤
      ((eligible:ℝ)-anchors)*t
  margins : Margins μ.live.card a b c d anchors
  lower : exp (-(3 * (s.H:ℝ) * log 2)) * s.p * m ≤ a
  order : a ≤ b
  upper : (b:ℝ) ≤ 2 * s.p * m
  ratio : b ≤ 2^17 * s.H * a

namespace Profile
variable {m r w : ℕ} {L : Lists m r w} {s : Scale} {E : Finset (Input m)} {K : ℝ}
    (W : Profile L s E K)

abbrev γ (K : ℝ) := exp (-(cap K * log 2))

def Y (R : Finset (Fin r)) := W.good.filter fun x => W.ℓ ≤ (W.μ.high R (γ K) x).card

/-- Convert the successful pair count to an input count, allowing loss of
all exceptional points and all long red witnesses. -/
theorem eligible_bound (R : Finset (Fin r)) (h : W.μ.X.card * W.μ.live.card ≤
    2 * (r+1)^(D K) * (W.μ.useful R (cap K)).card) : W.eligible ≤ (W.Y R).card := by
  classical
  let B := W.Y R ∪ (W.μ.X \ W.good)
  let hi := W.μ.high R (γ K)
  let thin := fun x => if (hi x).card < W.ℓ then hi x else ∅
  have sub : W.μ.useful R (cap K) ⊆
      B ×ˢ W.μ.live ∪ W.μ.X.biUnion (fun x => ({x} : Finset _) ×ˢ thin x) := by
    rintro ⟨x,j⟩ hx
    obtain ⟨hm,hp⟩ := mem_filter.mp hx
    obtain ⟨hx,hj⟩ := mem_product.mp hm
    have hc : j ∈ hi x := mem_filter.mpr ⟨hj,hp.le⟩
    by_cases hb : (hi x).card < W.ℓ
    · apply mem_union_right
      exact mem_biUnion.mpr ⟨x,hx,mem_product.mpr ⟨mem_singleton_self _,by simpa [thin,hb]⟩⟩
    · apply mem_union_left
      refine mem_product.mpr ⟨?_,hj⟩
      by_cases hg : x ∈ W.good
      · exact mem_union_left _ (mem_filter.mpr ⟨hg,not_lt.mp hb⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,hg⟩)
  have ht : (W.μ.X.biUnion fun x => ({x} : Finset _) ×ˢ thin x).card ≤ W.μ.X.card*W.ℓ := by
    apply card_biUnion_le.trans
    rw [← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro x _
    rw [card_product,card_singleton,one_mul]
    unfold thin
    split
    · omega
    · exact Nat.zero_le _
  have hb := (card_le_card sub).trans (card_union_le _ _)
  rw [card_product] at hb
  have hu := hb.trans (Nat.add_le_add (Nat.mul_le_mul_right _ (card_union_le _ _)) ht)
  have hh := W.enough.trans (h.trans (Nat.mul_le_mul_left _ hu))
  have hh' := Nat.le_of_mul_le_mul_left hh (by positivity)
  apply Nat.le_of_mul_le_mul_right _ W.live_pos
  simp only [Nat.add_mul] at hh'
  omega

def restricted : Restricted L s E K where
  law := W.μ
  tree := W.p
  full := W.full
  root := W.root
  G := W.G
  nonempty := W.nonempty
  sub := W.sub
  dense := W.dense
  regular := W.regular
  fair := by
    intro R hr h
    have ey := W.eligible_bound R h
    have sy : W.Y R ⊆ W.good := filter_subset _ _
    let U : Eligible W.μ R s E := {
      a := W.a, b := W.b, c := W.c, d := W.d, anchors := W.anchors
      γ := γ K, pos := exp_pos _, live := W.live, Y := W.Y R
      eligible := sy.trans W.marked, outside := W.outside.mono_left sy
      many := fun _ hx => W.fair_size.trans (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (mem_filter.mp hx).2) (exp_pos _).le)
      red := fun x hx => W.red R hr x (sy hx)
      t := W.t, tpos := W.tpos
      slack := (W.entropy R hr).trans (mul_le_mul_of_nonneg_right
        (sub_le_sub (Nat.cast_le.mpr ey) le_rfl) W.tpos.le)
      margins := W.margins, lower := W.lower, order := W.order, upper := W.upper, ratio := W.ratio }
    exact ⟨U.packing⟩
end Profile

/-- The simultaneous estimate proved in `FormalEntropy`: a low-correlation restriction,
local posterior merge and owner bounds on half the pairs, live width and
exceptional mass, with the numerical margins of the extraction. -/
def EntropyEstimate (m : ℕ) (K : ℝ) :=
  ∀ L : Lists m (segments K) (width K m), L.domain.Nonempty →
    log ((2:ℝ)^m / L.domain.card) ≤ log (K*m+1) +
      ((segments K:ℝ)+1) * ((m:ℝ) / tower K * log 2) →
    ∃ s : Scale, InRange K s ∧ ∀ E : Finset (Input m),
      (E.card:ℝ) ≤ (2:ℝ)^m * exp (-(s.rate*m*log 2)) → Nonempty (Profile L s E K)

theorem restriction_of_entropy {m : ℕ} {K : ℝ} (h : EntropyEstimate m K) : RestrictionEstimate m K := by
  intro L hl hd
  obtain ⟨s,hs,hE⟩ := h L hl hd
  refine ⟨s,hs,?_⟩
  intro E he
  obtain ⟨W⟩ := hE E he
  exact ⟨W.restricted⟩

/-- The uniform, exact double-exponential inequality at each deadline. -/
theorem finite_deadline
    (entropy : ∀ᶠ m : ℕ in atTop, ∀ K : ℝ, 1 ≤ K → tower K < m → EntropyEstimate m K)
    (fourier : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop, FourierEstimate C m) :
    ∀ᶠ m : ℕ in atTop, ∀ K : ℝ, 1 ≤ K → ∀ {N T : ℕ} (P : Program m N),
      (T:ℝ) ≤ K*m → P.Sound T → (P.accepted T).Nonempty → (m:ℝ) / tower K ≤ P.cost T := by
  obtain ⟨C,hc,hf⟩ := fourier
  filter_upwards [entropy,eventual_moments hc hf,eventually_ge_atTop 5] with m hL hM hm K hk N T P ht hs hn
  exact P.tradeoff hm ht hs hn (fun h => list_of_restriction hk
    (restriction_of_entropy (hL K hk h))) (hM K hk)

/-- The polynomial-size corollary for all sufficiently large full bit lengths.
`Superlinear` supplies both estimates independently of the program and deadline. -/
theorem deadline_bound
    (entropy : ∀ᶠ m : ℕ in atTop, ∀ K : ℝ, 1 ≤ K → tower K < m → EntropyEstimate m K)
    (fourier : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop, FourierEstimate C m) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {N T : ℕ} (P : Program n N),
      N ≤ n^d → P.TestsPrimes T →
      (1 / 10^14 : ℝ) * (n * log (log n) / (log (log (log n)))^2) ≤ T := by
  apply asymptotic_deadline _ fourier d
  filter_upwards [entropy] with m h K hk hm
  exact restriction_of_entropy (h K hk hm)

#print axioms Profile.restricted
#print axioms finite_deadline
#print axioms deadline_bound
end GrowingBudget
