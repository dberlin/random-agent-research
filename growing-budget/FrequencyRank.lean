module
public import FrequencyPrivate

/-! Weighted frequency count in the four-cycle moment. Partition by
equality of the prime labels. Per part, one coordinate is paid for each
prime and one for each free numerator. A maximal safe row packing supplies
the rank saving without an assumption of independence after conditioning. -/
@[expose] public section
noncomputable section
namespace GrowingBudget.FreqModel
open Finset Real
open scoped Classical
variable {Q : Finset ℕ} {t h P a b : ℕ}

private def cost (a : ℕ) := exp ((1-(a:ℝ)/2)*log 2)
private def remainder (t h b : ℕ) := exp ((2*(t:ℝ)*h-(h:ℝ)*b/8)*log 2)
private def mass (gA gB : ℚ → ℝ) (x : Loc t h → Freq Q) :=
  (∏ r, gA (rowSum x r)) * ∏ j, gB (colSum x j)

private theorem layout_cost {q : Loc t h → ℕ} (L : Layout q) (hta : b ≤ t*a) :
    (P:ℝ)^L.rest.card * (((P:ℝ)*cost a)^L.A.card * ((P:ℝ)*cost b)^L.B.card) ≤
    (P:ℝ)^(4*t*h - (piv L.rep).card) * remainder t h b := by
  have he : (L.A.card:ℝ) + L.B.card ≤ 2*(t:ℝ)*h := by exact_mod_cast L.size
  have hm : (h:ℝ)*b ≤ 4*((L.A.card:ℝ)*a+L.B.card*(b:ℝ)) := by exact_mod_cast L.retained hta
  rw [mul_pow,mul_pow,mul_mul_mul_comm ((P:ℝ)^L.A.card),← pow_add,
    ← mul_assoc,← pow_add,L.rest_size]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold cost remainder
  rw [← exp_nat_mul,← exp_nat_mul,← exp_add,exp_le_exp]
  simp only [← mul_assoc,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith

private theorem layout_weight (hp : ∀ p ∈ Q, Nat.Prime p ∧ p ≤ P) {q : Loc t h → ℕ}
    (L : Layout q) (S : Finset (Loc t h → Freq Q)) (hq : ∀ i, q i ≤ P)
    (hs : ∀ x ∈ S, assign x = q ∧ delta x = 0) (gA gB : ℚ → ℝ)
    (gA0 : ∀ v, 0 ≤ gA v) (gA1 : ∀ v, gA v ≤ 1) (gB0 : ∀ v, 0 ≤ gB v) (gB1 : ∀ v, gB v ≤ 1)
    (hA : ∀ i, ∀ v : ℚ, (∑ k ∈ range (q i), gA (k/(q i:ℚ) + v)) ≤ (q i:ℝ) * cost a)
    (hB : ∀ i, ∀ v : ℚ, (∑ k ∈ range (q i), gB (k/(q i:ℚ) + v)) ≤ (q i:ℝ) * cost b)
    (hta : b ≤ t*a) :
    (∑ x ∈ S, mass gA gB x) ≤ (P:ℝ)^(4*t*h - (piv L.rep).card) * remainder t h b := by
  let R := fun (x : Loc t h → Freq Q) (i : ↥L.A) => rowSum x i.val
  let C := fun (x : Loc t h → Freq Q) (i : ↥L.B) => colSum x (i.val,false)
  let F := fun x => ∏ i, gB (C x i)
  have hR (x : Loc t h → Freq Q) : mass gA gB x ≤ (∏ i, gA (R x i))*F x := by
    refine mul_le_mul (keep_factors (fun r => gA (rowSum x r)) (fun _ => gA0 _) (fun _ => gA1 _)
      (fun i : ↥L.A => i.val) Subtype.val_injective) (keep_factors (fun j => gB (colSum x j))
      (fun _ => gB0 _) (fun _ => gB1 _) (fun i : ↥L.B => (i.val,false))
      (fun _ _ e => Subtype.ext (congrArg Prod.fst e))) (prod_nonneg fun _ _ => gB0 _)
        (prod_nonneg fun _ _ => gA0 _)
  have hn (x) (hx : x ∈ S) (i) : numOf (x i) < q i := by
    rw [← congrFun (hs x hx).1 i]; exact (x i).2.property.2
  let W := Fintype.piFinset (fun _ : ↥L.rest => range P)
  have hk (x) (hx : x ∈ S) : L.kode x ∈ W := Fintype.mem_piFinset.mpr
    (fun i => mem_range.mpr ((hn x hx i.val).trans_le (hq _)))
  refine (sum_le_sum (fun x _ => hR x)).trans (le_trans ?_ (layout_cost L hta))
  rw [← sum_fiberwise_of_maps_to hk]
  have hw : (W.card:ℝ) = (P:ℝ)^L.rest.card := by simp [W]
  rw [← hw,← nsmul_eq_mul]
  apply sum_le_card_nsmul; intro z _
  let T := S.filter fun x => L.kode x = z
  have ht (x) (hx : x ∈ T) := mem_filter.mp hx
  have hc (n : ℕ) : 0 ≤ cost n := (exp_pos _).le
  rw [← Fintype.card_coe L.A]
  refine private_axis T (fun i => q (L.ax i)) L.ak R gA F (cost a) _ gA0 (hc _)
    (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (hc _)) _) (fun i => hq _)
    (fun x hx i => hn x (ht x hx).1 _) (fun x hx y hy i =>
      L.a_shift (hs x (ht x hx).1).1 (hs y (ht y hy).1).1 ((ht x hx).2.trans (ht y hy).2.symm) i)
    (fun i => hA _) ?_
  intro w
  let U := T.filter fun x => L.ak x = w
  have hu (x) (hx : x ∈ U) : assign x = q ∧ delta x = 0 ∧ L.kode x = z ∧ L.ak x = w := by
    obtain ⟨hxt,he⟩ := mem_filter.mp hx
    obtain ⟨hxs,hk⟩ := ht x hxt
    exact ⟨(hs x hxs).1,(hs x hxs).2,hk,he⟩
  have he (x) (hx : x ∈ U) := (ht x (mem_filter.mp hx).1).1
  have hmass (v : ↥L.B → ℕ) : (∑ x ∈ U with L.bk x = v, (1:ℝ)) ≤ 1 := by
    have h1 : (U.filter (fun x => L.bk x = v)).card ≤ 1 := by
      apply card_le_one.mpr; intro x hx y hy
      obtain ⟨hx',hbx⟩ := mem_filter.mp hx; obtain ⟨hy',hby⟩ := mem_filter.mp hy
      obtain ⟨ex,dx,kx,ax⟩ := hu x hx'; obtain ⟨ey,dy,ky,ay⟩ := hu y hy'
      exact L.recover hp ex ey (dx.trans dy.symm) (kx.trans ky.symm) (ax.trans ay.symm) (hbx.trans hby.symm)
    simpa using h1
  have ht' := private_axis U (fun j => q (L.bx j)) L.bk C gB (fun _ => 1) (cost b) 1 gB0 (hc _)
    zero_le_one (fun j => hq _) (fun x hx j => hn x (he x hx) _) (by
      intro x hx y hy j
      obtain ⟨ex,dx,kx,ax⟩ := hu x hx; obtain ⟨ey,dy,ky,ay⟩ := hu y hy
      exact L.b_shift hp ex ey (dx.trans dy.symm) (kx.trans ky.symm) (ax.trans ay.symm) j)
    (fun j => hB _) hmass
  simpa only [Fintype.card_coe,mul_one] using ht'

/-- One equality pattern of the primes. The pivot set used for encoding
prime labels and the one chosen for the weight need not coincide; both
have cardinality equal to the number of distinct primes. -/
private theorem pattern_weight (hp : ∀ p ∈ Q, Nat.Prime p ∧ p ≤ P) (B : Finset ℕ)
    (r : Loc t h → Loc t h) (S : Finset (Loc t h → Freq Q))
    (hs : ∀ x ∈ S, Rep (assign x) r ∧ delta x = 0 ∧ ∀ i, assign x i ∉ B)
    (gA gB : ℚ → ℝ) (gA0 : ∀ v, 0 ≤ gA v) (gA1 : ∀ v, gA v ≤ 1)
    (gB0 : ∀ v, 0 ≤ gB v) (gB1 : ∀ v, gB v ≤ 1)
    (hA : ∀ p ∈ Q, p ∉ B → ∀ v : ℚ, (∑ k ∈ range p, gA (k/(p:ℚ) + v)) ≤ (p:ℝ) * cost a)
    (hB : ∀ p ∈ Q, p ∉ B → ∀ v : ℚ, (∑ k ∈ range p, gB (k/(p:ℚ) + v)) ≤ (p:ℝ) * cost b)
    (hta : b ≤ t*a) :
    (∑ x ∈ S, mass gA gB x) ≤ (P:ℝ)^(4*t*h) * remainder t h b := by
  let tag := fun (x : Loc t h → Freq Q) (i : ↥(piv r)) => assign x i.val
  let W := Fintype.piFinset fun _ : ↥(piv r) => Ioc 0 P
  have hk (x) (_ : x ∈ S) : tag x ∈ W := Fintype.mem_piFinset.mpr
    fun i => mem_Ioc.mpr ⟨(hp _ (x i.val).1.property).1.pos,(hp _ (x i.val).1.property).2⟩
  have hh : (piv r).card ≤ 4*t*h := by rw [← card_loc]; exact card_le_univ _
  have hw : (W.card:ℝ) = (P:ℝ)^(piv r).card := by simp [W]
  rw [← sum_fiberwise_of_maps_to hk]
  refine (sum_le_card_nsmul _ _ ((P:ℝ)^(4*t*h-(piv r).card) * remainder t h b) ?_).trans_eq ?_
  · intro v _
    let T := S.filter fun x => tag x = v
    rcases T.eq_empty_or_nonempty with h0|⟨y,hy⟩
    · rw [show S.filter (fun x => tag x = v) = ∅ from h0,sum_empty]; unfold remainder; positivity
    obtain ⟨hy',hey⟩ := mem_filter.mp hy
    obtain ⟨hr,hd,hg⟩ := hs y hy'
    obtain ⟨L⟩ := layout_exists (assign y) (no_singleton hp hd)
    have ht (x) (hx : x ∈ T) : assign x = assign y ∧ delta x = 0 := by
      obtain ⟨hx',hex⟩ := mem_filter.mp hx
      exact ⟨(hs x hx').1.recover hr (fun i hi => congrFun (hex.trans hey.symm) ⟨i,hi⟩),(hs x hx').2.1⟩
    rw [hr.head_count,← L.spec.head_count]
    exact layout_weight hp L T (fun i => (hp _ (y i).1.property).2) ht gA gB gA0 gA1 gB0 gB1
      (fun i => hA _ (y i).1.property (hg i)) (fun i => hB _ (y i).1.property (hg i)) hta
  · rw [nsmul_eq_mul,hw,← mul_assoc,← pow_add,Nat.add_sub_of_le hh]

theorem good_weight (hp : ∀ q ∈ Q, Nat.Prime q ∧ q ≤ P) (_hP : 0 < P) (B : Finset ℕ)
    {a b : ℕ} (hta : b ≤ t*a) (gA gB : ℚ → ℝ)
    (gA0 : ∀ v, 0 ≤ gA v) (gA1 : ∀ v, gA v ≤ 1) (gB0 : ∀ v, 0 ≤ gB v) (gB1 : ∀ v, gB v ≤ 1)
    (hA : ∀ q ∈ Q, q ∉ B → ∀ v : ℚ, (∑ k ∈ range q, gA (k/(q:ℚ) + v)) ≤ (q:ℝ) * exp ((1-(a:ℝ)/2)*log 2))
    (hB : ∀ q ∈ Q, q ∉ B → ∀ v : ℚ, (∑ k ∈ range q, gB (k/(q:ℚ) + v)) ≤ (q:ℝ) * exp ((1-(b:ℝ)/2)*log 2)) :
    (∑ x ∈ univ.filter (fun x : Loc t h → Freq Q => delta x = 0 ∧ ∀ i, (x i).1.val ∉ B),
      (∏ r, gA (rowSum x r)) * ∏ j, gB (colSum x j)) ≤
      ((4*t*h:ℕ):ℝ)^(4*t*h)*(P:ℝ)^(4*t*h)*exp ((2*(t:ℝ)*h-(h:ℝ)*b/8)*log 2) := by
  let S := univ.filter (fun x : Loc t h → Freq Q => delta x = 0 ∧ ∀ i, (x i).1.val ∉ B)
  let R := fun x : Loc t h → Freq Q => representative (assign x)
  have hcard : (univ : Finset (Loc t h → Loc t h)).card = (4*t*h)^(4*t*h) := by
    simp [show h*(2*t)*2 = 4*t*h by ring]
  change (∑ i ∈ S, mass gA gB i) ≤ _
  rw [← sum_fiberwise S R (mass gA gB)]
  refine (sum_le_card_nsmul _ _ ((P:ℝ)^(4*t*h) * remainder t h b) ?_).trans_eq ?_
  · intro r _
    refine pattern_weight hp B r _ ?_ gA gB gA0 gA1 gB0 gB1 hA hB hta
    intro x hx; obtain ⟨hx',he⟩ := mem_filter.mp hx
    exact ⟨he ▸ representative_spec (assign x),(mem_filter.mp hx').2⟩
  · rw [nsmul_eq_mul,hcard,Nat.cast_pow,← mul_assoc]; rfl

#print axioms good_weight
end GrowingBudget.FreqModel
