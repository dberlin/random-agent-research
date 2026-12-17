import Projection
import Sampling

/-! Simultaneous amplification of all target layers by a deterministic OR.
Choose a subfamily minimizing weighted error. Testing the effect of adjoining
one more trial gives the same separation as independent repetitions. -/
namespace ModularFactorBounds
open Finset Real
open scoped Classical
noncomputable section
variable {m n p d k l C L : ℕ} {A : Type} {θ : ℝ}

private def vote (b : Bool) : ℝ := if b then 1 else 0
private theorem vote_nonneg (b : Bool) : 0 ≤ vote b := by cases b <;> simp [vote]
private def loss (y b : Bool) : ℝ := if y then 1 - vote b else 16 * vote b

private theorem cover [Fintype A] (a : A → Cube m → Bool) {B : ℝ} (hB : 0 < B)
    (hon : ∀ x, majority x = true → B ≤ ∑ i, vote (a i x))
    (hoff : ∀ x, majority x = false → 1024 * (∑ i, vote (a i x)) ≤ B) :
    ∃ s : Finset A, 8*(univ.filter (fun x =>
      anyBit (fun i : ↥s => a i.val x) ≠ majority x)).card ≤ 2^m := by
  let f (s : Finset A) (x) := anyBit (fun i : ↥s => a i.val x)
  let cost (s : Finset A) (x) := loss (majority x) (f s x)
  obtain ⟨s,_,hs⟩ := exists_min_image univ (fun s => ∑ x, cost s x) univ_nonempty
  let err (x) : ℝ := if f s x ≠ majority x then 1 else 0
  have ins (i x) : f (insert i s) x = (f s x || a i x) := by
    apply Bool.eq_iff_iff.mpr
    simp [f, anyBit]; exact or_comm
  have point (x : Cube m) : (∑ i, (cost (insert i s) x - cost s x)) ≤
      B*(1/64 + cost s x/16 - err x) := by
    have shift (i) : cost (insert i s) x - cost s x =
        (if f s x then 0 else if majority x then -1 else 16) * vote (a i x) := by
      unfold cost; rw [ins]; cases majority x <;> cases f s x <;> cases a i x <;> norm_num [loss, vote]
    simp only [shift, ← mul_sum, err, cost]
    have ht : vote true = 1 := rfl
    have hf : vote false = 0 := rfl
    cases hy : majority x <;> cases f s x <;> norm_num [loss,ht,hf] <;>
      first | linarith | linarith [hon x hy] | linarith [hoff x hy]
  have hpos : 0 ≤ ∑ x, ∑ i, (cost (insert i s) x - cost s x) := by
    rw [sum_comm]; apply sum_nonneg
    intro i _; rw [sum_sub_distrib]; exact sub_nonneg.mpr (hs _ (mem_univ _))
  have h := hpos.trans (sum_le_sum (s := univ) fun x _ => point x)
  rw [← mul_sum] at h
  have h' := nonneg_of_mul_nonneg_right h hB
  simp only [div_eq_mul_inv] at h'
  rw [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, card_univ,
    Fintype.card_finset, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, ← sum_mul] at h'
  norm_num at h'
  have hcost : ∑ x, cost s x ≤ (2:ℝ)^m := by
    apply (hs ∅ (mem_univ _)).trans
    have le (x) : cost ∅ x ≤ 1 := by unfold cost; cases majority x <;> simp [loss, vote, f, anyBit]
    simpa [Fintype.card_finset] using sum_le_sum (s := univ) (fun x _ => le x)
  have he : 8*(∑ x, err x) ≤ (2:ℝ)^m := by linarith [show (0:ℝ) ≤ 2^m by positivity]
  unfold err at he; rw [sum_boole] at he
  exact ⟨s,by exact_mod_cast he⟩

private theorem cover_degree [Fact p.Prime] [Fintype A] {a : A → Cube m → Bool}
    (hd : ∀ i, BDeg p coords d (a i)) (hm : Odd m) {B : ℝ} (hB : 0 < B)
    (hon : ∀ x, majority x = true → B ≤ ∑ i, vote (a i x))
    (hoff : ∀ x, majority x = false → 1024 * (∑ i, vote (a i x)) ≤ B) :
    m ≤ 128*(3*((p-1)*d))^2 := by
  obtain ⟨s,hs⟩ := cover a hB hon hoff
  obtain ⟨b,hb,_,he⟩ := approximate_or (a := fun i : ↥s => a i.val) (fun i => hd _) univ 3
  rw [card_univ,Fintype.card_finset,Fintype.card_fin] at he
  apply majority_degree hb hm
  let u (x) := anyBit (fun i : ↥s => a i.val x)
  have sub : (univ.filter fun x => b x ≠ majority x) ⊆ (univ.filter fun x => b x ≠ u x) ∪
      (univ.filter fun x => u x ≠ majority x) := by
    intro x hx
    simp only [mem_filter, mem_union, mem_univ, true_and] at hx ⊢; grind
  have h := (card_le_card sub).trans (card_union_le ..)
  unfold u at h; omega

abbrev Candidate (k : ℕ) := ↥(primes k)
local instance (r : Candidate k) : Fact r.val.Prime := ⟨(mem_primes r.property).2.2⟩

private theorem upper (r : Candidate k) : r.val ≤ 2^k := (mem_primes r.property).2.1.le
private theorem odd_prime (hk : 3 ≤ k) (r : Candidate k) : Odd r.val := by
  obtain ⟨h,_,hp⟩ := mem_primes r.property
  have := (Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) (show 2 ≤ k-1 by omega)).trans h
  exact hp.odd_of_ne_two (by omega)

abbrev Trials (m L C k : ℕ) := Fin (m+1) × (Σ r : Candidate k, Coin m L C r.val)

private def accepts (z : Positions l k) (θ : ℝ) (f : Fin l → Signal) (r N : ℕ) :=
  decide (errors (fun i => f i N) (target z r) ≤ θ*l)

private def trial (z : Positions l k) (θ : ℝ) (f : Fin l → Signal)
    (u : Trials m L C k) (x : Cube m) : Bool :=
  decide (m < 2*u.1.val) && accepts z θ f u.2.1
    (readBox (boxMap (upper u.2.1) u.1.val x u.2.2))

private theorem trial_degree {z : Positions l k} {f : Fin l → Signal}
    (hf : ∀ i, BDeg p (@digits n) d (f i)) (θ : ℝ) (u : Trials m L C k) :
    BDeg p coords (l*d) (trial z θ f u) := by
  let g (x : Cube m) := readBox (boxMap (upper u.2.1) u.1.val x u.2.2)
  have h (i) : BDeg p coords d (fun x => f i (g x)) :=
    Deg.comp (hf i) g (box_literal (upper u.2.1) _ _)
  have ht := BDeg.test h (fun a => decide (m < 2*u.1.val) &&
    decide (errors a (target z u.2.1) ≤ θ*l))
  rw [Fintype.card_fin] at ht
  exact ht

private theorem on_layer (hk : 3 ≤ k) (hsep : k+k < n) (hn : C*(2^L)^m = 2^n)
    (z : Positions l k) (θ : ℝ) (f : Fin l → Signal) (x : Cube m) (hx : majority x = true) :
    (2:ℝ)^(k-1) * (hits n z θ f).card ≤ ∑ u : Trials m L C k, vote (trial z θ f u x) := by
  let t : Fin (m+1) := ⟨x.card,Nat.lt_succ_of_le (by simpa using x.card_le_univ)⟩
  let U := hits n z θ f
  let V (r : ℕ) := U.filter (fun N => N.minFac = r)
  have hV : ∑ r : Candidate k, ((V r).card : ℝ) = (U.card : ℝ) := by
    have he := sum_fiberwise_of_maps_to (s := U) (t := primes k) (g := Nat.minFac)
      (fun N h => (promise_factor hsep (mem_filter.mp h).1).2.1) (fun _ => (1:ℝ))
    simp only [sum_const,nsmul_eq_mul,mul_one] at he
    rw [sum_subtype (primes k) (fun r => Iff.rfl)] at he
    exact he
  change (2:ℝ)^(k-1)*U.card ≤ _
  rw [Fintype.sum_prod_type]
  refine le_trans ?_ (single_le_sum (f := fun j => ∑ u, vote (trial z θ f (j,u) x))
    (fun _ _ => sum_nonneg fun _ _ => vote_nonneg _) (mem_univ t))
  rw [Fintype.sum_sigma, ← hV, mul_sum]
  apply sum_le_sum
  intro r _
  let A := ZMod r.val × ↥(V r)
  have find (a : A) : ∃ c : Coin m L C r.val, c.1.1 = a.1 ∧
      readBox (boxMap (upper r) t.val x c) = a.2.val := by
    obtain ⟨hN,hmin⟩ := mem_filter.mp a.2.property
    have hN' := (promise_factor hsep (mem_filter.mp hN).1).1
    apply box_covers (upper r) (odd_prime hk r) rfl (hn.symm ▸ hN')
    exact (show ∀ y s : ℕ, y.minFac = s → s ∣ y from fun y _ e => e ▸ Nat.minFac_dvd y) _ _ hmin
  choose c hc using find
  have inj : Function.Injective c := by
    intro a b he
    have h1 := hc a; rw [he] at h1
    exact Prod.ext (h1.1.symm.trans (hc b).1) (Subtype.ext (h1.2.symm.trans (hc b).2))
  calc
    _ ≤ ∑ _ : A, (1:ℝ) := by
      simp only [A, sum_const, card_univ, Fintype.card_prod, ZMod.card, Fintype.card_coe,
        nsmul_eq_mul, mul_one, Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_primes r.property).1) (by positivity)
    _ ≤ _ := by
      apply sum_le_sum_of_injOn c inj.injOn (subset_univ _) _ (fun _ _ _ => vote_nonneg _)
      intro a _
      obtain ⟨hN,hmin⟩ := mem_filter.mp a.2.property
      have hacc := (mem_filter.mp hN).2
      rw [hmin] at hacc
      have hmaj : m < 2*t.val := of_decide_eq_true hx
      simp only [trial, (hc a).2, decide_eq_true hmaj, accepts, hacc, decide_true, Bool.and_true, vote]
      norm_num

private theorem off_layer (hk : 3 ≤ k) (hm : m < 2^(k-1))
    (hsize : Fintype.card (Box m L C (2^k)) ≤ 2*2^n)
    (z : Positions l k) (hθ : 0 < θ) (hθ' : θ < 1/2) (f : Fin l → Signal)
    (x : Cube m) (hx : majority x = false) :
    (∑ u : Trials m L C k, vote (trial z θ f u x)) ≤
      (m+1:ℝ)*(2*2^n)*(2^k * exp (-(l*entropyGap θ))) := by
  let R := (2:ℝ)^k * exp (-(l*entropyGap θ))
  let B := Box m L C (2^k)
  let score (r : Candidate k) (u : B) := vote (accepts z θ f r.val (readBox u))
  have hs (u : B) : ∑ r : Candidate k, score r u ≤ R := by
    have h := false_hits hθ hθ' z (fun i => f i (readBox u))
    rw [← sum_boole, sum_subtype (primes k) (fun r => Iff.rfl)] at h
    simpa only [score, vote, accepts, decide_eq_true_eq] using h
  have hb : (∑ r : Candidate k, ∑ u : B, score r u) ≤ (2*2^n)*R := by
    rw [sum_comm]
    apply (sum_le_sum (s := univ) fun u _ => hs u).trans
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsize) (by unfold R; positivity)
  rw [Fintype.sum_prod_type, mul_assoc (m+1:ℝ)]
  apply le_trans (b := ∑ _ : Fin (m+1), (2*2^n)*R)
  · apply sum_le_sum
    intro t _; rw [Fintype.sum_sigma]
    by_cases ht : m < 2*t.val
    · apply le_trans _ hb
      apply sum_le_sum; intro r _
      have hne : x.card ≠ t.val := by simp [majority] at hx; omega
      have hi := box_injective (L := L) (C := C) (upper r) (odd_prime hk r)
        (hm.trans_le (mem_primes r.property).1) (Nat.le_of_lt_succ t.isLt) hne
      refine sum_le_sum_of_injOn _ hi.injOn (subset_univ _) ?_ (fun _ _ _ => vote_nonneg _)
      intro c _; simp [trial,ht,score]
    · simp only [trial,decide_eq_false ht,Bool.false_and,vote,Bool.false_eq_true,↓reduceIte,sum_const_zero]
      unfold R; positivity
  · simp [R]

/-- The finite majority reduction. All on-slice hits are actual semiprimes;
no assumption about other input words enters either sample estimate. -/
theorem projection_lower_bound [Fact p.Prime] (hk : 3 ≤ k) (hsep : k+k < n)
    (hn : C*(2^L)^m = 2^n) (hsize : Fintype.card (Box m L C (2^k)) ≤ 2*2^n)
    (hm : m < 2^(k-1)) (ho : Odd m) (hθ : 0 < θ) (hθ' : θ < 1/2)
    (z : Positions l k) {f : Fin l → Signal} (hf : ∀ i, BDeg p (@digits n) d (f i))
    (hgap : 1024*((m+1:ℝ)*(2*2^n)*(2^k * exp (-(l*entropyGap θ)))) ≤
      (2:ℝ)^(k-1) * (hits n z θ f).card) :
    m ≤ 128*(3*((p-1)*(l*d)))^2 := by
  apply cover_degree (fun u : Trials m L C k => trial_degree (z := z) hf θ u) ho
    (lt_of_lt_of_le (by positivity) hgap) (on_layer hk hsep hn z θ f)
  exact fun x hx => (mul_le_mul_of_nonneg_left (off_layer hk hm hsize z hθ hθ' f x hx)
    (by norm_num : (0:ℝ) ≤ 1024)).trans hgap

#print axioms projection_lower_bound
end
end ModularFactorBounds
