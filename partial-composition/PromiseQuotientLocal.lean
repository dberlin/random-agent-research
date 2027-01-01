module

public import PromiseQuotientBins

@[expose] public section
noncomputable section
namespace PartialComposition.PriceQuotient
open Finset ProductLaw BinExtraction PriceDensity Spectral ParityReset
open scoped Classical
variable {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]
    {g : ∀ i, Promise (Cube (J i))} {D j q b : ℕ} {K : Finset (Finset I)}
    {r m L t : ℕ} {live : Finset I → Prop}

lemma local_accuracy (P : System g (16384*r)) (hr : 0 < r) (reach : t ≤ L/r) {A : Kernel J}
    (small : ∀ p, (∀ x, |p x| ≤ 2) → ∀ z, |slice P (L/r) p z - act A p z| ≤ toll t) :
    Accurate g L t A := by
  constructor
  intro p d cap z a sign hit
  have e := deviation P hr le_rfl p d cap z
  have l : toll (L/r) ≤ toll t := mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/32) (by norm_num) (Nat.succ_le_succ reach))
    (by norm_num)
  have h := abs_le.mp (e.trans l)
  have f := abs_le.mp (small p cap z)
  have lo := avg_floor P p z a (sgn sign) hit
  cases sign <;> norm_num [sgn] at lo ⊢ <;> linarith only [lo,h,f]

/-- Below the spectral starting scale take legal point representatives;
otherwise the canonical pretruncation suffices. No pointwise bound at
illegal outer labels is invoked. -/
lemma initial_map (both : ∀ i, Unbounded.Nonconstant (g i))
    (cap : ∀ i, actual g i ≤ D) (dp : 0 < D) (hj : j ∈ range (topBin D)) :
    ∃ A : Kernel (Group J D (tag (actual g)) j),
      Accurate (binInner g D (tag (actual g)) j) (3^6*D) (topBin D-j) A ∧
      ∀ p, Deg (blocks (Group J D (tag (actual g)) j)).coord (3^6*D) p →
        Deg bit (limit D j) (act A p) := by
  by_cases hi : 34 ≤ j
  · obtain ⟨P⟩ := samples_exist both cap hi
    let A : Kernel (Group J D (tag (actual g)) j) := fun z x => column P (limit D j) x z
    have eq (p) : act A p = slice P (limit D j) p := funext fun z => (slice_expand P _ p z).symm
    refine ⟨A,local_accuracy P (by unfold scale; positivity) (depth_high dp hj) ?_,?_⟩
    · intro p _ z
      rw [eq]
      change |slice P (limit D j) p z - slice P (limit D j) p z| ≤ _
      rw [sub_self,abs_zero]
      unfold toll
      positivity
    intro p _
    rw [eq]
    exact slice_degree ..
  choose a ha using (show ∀ i b, ∃ y, g i y = some b from both)
  let w := tag (actual g)
  let s (z : Cube (Band D w j)) : Blocks (Group J D w j) := fun i => a i.val (z i)
  let A : Kernel (Group J D w j) := fun z x => if s z = x then 1 else 0
  have eq (p : Blocks (Group J D w j) → ℝ) : act A p = fun z => p (s z) := by funext z; simp [act,A]
  refine ⟨A,⟨?_⟩,?_⟩
  · intro p _ _ z c b l
    rw [eq]
    exact (sub_le_self _ (by unfold toll; positivity)).trans (l _ (fun i => ha _ _))
  intro p d
  have one (u : Sigma (Group J D w j)) : Deg bit 1 (fun z => (blocks _).coord u (s z)) := by
    let v : Bool → ℝ := fun b => bit u.2 (a u.1.val b)
    convert (Deg.constant ((v true + v false)/2)).add
      ((Deg.var (x:=bit) u.1).smul ((v true-v false)/2)) using 1
    funext z
    change v (z u.1) = _
    unfold bit
    cases z u.1 <;> norm_num [sgn] <;> ring
  have e : limit D j = 3^6*D := by simp [limit,scale,show j-34=0 by omega]
  rw [e,eq]
  simpa only [Nat.mul_one] using d.subst s one

lemma stage_transfer (both : ∀ i, Unbounded.Nonconstant (g i))
    (cap : ∀ i, actual g i ≤ D) (dp : 0 < D) (hj : j ∈ range (topBin D)) (hq : 0 < q)
    (c : Closed K) {active : ∀ j, Finset (Band D (tag (actual g)) j) → Prop} {B : ℕ → ℕ}
    (H : Panel (localGroup K D (tag (actual g)) j) (active j) (B j)) :
    ∃ A : Kernel (Group J D (tag (actual g)) j),
      Accurate (binInner g D (tag (actual g)) j) (3^6*D) (topBin D-j) A ∧
      Supports (priceRule D q (actual g) K active B) (3^6*D) j A := by
  have cls := local_closed c D (tag (actual g)) j
  rcases lt_or_ge (scale j) (8*q) with low|hi
  · obtain ⟨A,a,h⟩ := initial_map both cap dp hj
    refine ⟨A,a,?_⟩
    intro d le p e T nz
    obtain ⟨k,m⟩ := minimum_exists cls T
    have bound : k ≤ limit D j := (m.le cls).trans (le_of_not_gt (fun bad =>
      nz (coeff_low (h p (e.mono le)) bad)))
    refine ⟨k,m,bound,fun _ => ?_⟩
    have l : k ≤ threshold D q j := by rw [threshold,ite_eq_left low]; exact bound.trans (Nat.le_add_left ..)
    apply le_trans _ (Nat.le_add_right _ _)
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ l)).trans (Nat.le_add_left _ _)
  have large : 34 ≤ j := by
    by_contra! bad
    rw [scale,show j-34=0 by omega,pow_zero] at hi
    omega
  obtain ⟨P⟩ := samples_exist both cap large
  let n := scale j/(8*q)
  have hn : 0 < n := Nat.div_pos hi (by positivity)
  have fit : 16384*(4*(2*q))*n ≤ 16384*scale j := by
    rw [show 4*(2*q) = 8*q by ring,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_div_le ..)
  obtain ⟨A,a,h⟩ := controlled P hn hq (topBin D-j) (limit D j) fit cls H
  exact ⟨A,local_accuracy P (by unfold scale; positivity) (depth_high dp hj) a,
    fun d _ p e T nz => price_of_layer hq hi (h d p e T nz)⟩

end PartialComposition.PriceQuotient
