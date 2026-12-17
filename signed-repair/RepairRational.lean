module
public import RepairSupport
public import RepairCramer
@[expose] public section
noncomputable section
namespace SignedRepair.Cube
open Finset SignedRepair.Finite

/-- Rational-valued table on the same real coordinate space as `same`. -/
def Rational {X : Type} (p : X → ℝ) := ∀ x, ∃ r : ℚ, p x = (r:ℝ)

/-- Independent columns force rational coordinates even when the
    sparsification producing them was over the reals. -/
theorem rational_on_basis {X J : Type} [Fintype X] [DecidableEq X] [Fintype J]
    (A : X → J → ℤ) (ha : ∀ i j, |A i j| ≤ 1) (v : X → ℝ)
    (hl : LinearIndependent ℝ (fun i : supp v => fun j => (A i j:ℝ)))
    (u : J → ℤ) (h : Finite.image (fun i j => (A i j:ℝ)) v = fun j => (u j:ℝ)) : Rational v := by
  classical
  let b := ∑ j, (u j).natAbs
  have hb (j : J) : |u j| ≤ (2:ℤ)^b := by
    have he : (u j).natAbs ≤ b := single_le_sum (f := fun j => (u j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ j)
    rw [← Int.natCast_natAbs]; exact_mod_cast he.trans Nat.lt_two_pow_self.le
  have he (j) : (∑ i : supp v, v i * (A i j:ℝ)) = (u j:ℝ) := by
    have hh := congrFun h j
    unfold Finite.image dot at hh
    rw [sum_on (S := supp v) (by intro i hi; simp [show v i = 0 by simpa using hi])] at hh
    exact hh
  obtain ⟨d,w,hd,_,hw⟩ := integerize (fun i : supp v => A i) (fun i => v i) u (fun i => ha i) hb hl he
  intro x
  by_cases hx : x ∈ supp v
  · refine ⟨(w ⟨x,hx⟩ : ℚ) / d,?_⟩
    rw [Rat.cast_div,Rat.cast_intCast,Rat.cast_intCast,(hw ⟨x,hx⟩).2,
      mul_div_cancel_left₀ _ (by exact_mod_cast hd.ne' : (d:ℝ) ≠ 0)]
  · exact ⟨0,by simpa using hx⟩

variable {I : Type} [Fintype I] [DecidableEq I] {p : Weights I} {z : Finset I}

def rationalRepair (p : Weights I) := ∃ r, Rational r ∧ same p r ∧ ∀ x, 0 ≤ r x

theorem rationalUpper (hp : Rational p) (hz : oneNegative p z) (hr : repairable p) :
    ∃ q, Rational q ∧ improve p q ∧ (changed p q).card ≤ dimension (Fintype.card I) + 1 := by
  obtain ⟨r,he,hr⟩ := hr
  let A (x : Finset I) (i : Option (Mon I)) : ℤ := match i with
    | none => if z = x then 1 else 0
    | some j => entry x j
  let B (x : Finset I) (j : Option (Mon I)) := (A x j : ℝ)
  let v (x) := (r-p) x / (r z - p z)
  have hpos : 0 < r z - p z := sub_pos.mpr (hz.1.trans_le (hr _))
  obtain ⟨d,hd,_,hs,hl⟩ := sparse B v
  have dz : d z = 1 := by
    have hh := congrFun hd none
    simpa [Finite.image,dot,A,B,mul_ite,v,div_self hpos.ne'] using hh
  have h0 : Finite.image feature d = 0 := by
    funext j
    have h := congrFun hd (some j)
    change Finite.image feature d j = Finite.image feature v j at h
    have hh : Finite.image feature v j = Finite.image feature (r-p) j * (r z - p z)⁻¹ := by
      simp only [Finite.image,dot,v,div_eq_mul_inv,sum_mul,mul_right_comm _ _ (r z - p z)⁻¹]
    rw [h,hh,same_of_zero.mp he,Pi.zero_apply,zero_mul]
  have hrat : Rational d := by
    apply rational_on_basis A _ d hl (fun i => if i = none then 1 else 0)
    · funext j; cases j with
      | none => simp [Finite.image,dot,A,mul_ite,dz]
      | some j => simpa [Finite.image,dot,feature] using congrFun h0 j
    · intro x j; cases j <;> simp only [A,entry] <;> split <;> simp
  let p' (x) := if x = z then 0 else p x
  have ok (x) : 0 < p' x ∨ 0 ≤ d x ∧ 0 ≤ p' x := by
    by_cases hx : x = z
    · subst x; simp [p',dz]
    rw [show p' x = p x by simp [p',hx]]
    rcases (hz.2 x hx).eq_or_lt with h|h
    · exact .inr ⟨(hs x).1 (div_nonneg (by simp [← h,hr x]) hpos.le),h.le⟩
    · exact .inl h
  obtain ⟨a,ha,ht⟩ := step p' d ok
  obtain ⟨t,ht0,hta⟩ := exists_rat_btwn ha
  let q (x) := p x + (t:ℝ) * d x
  have hq (x) (hx : x ≠ z) : 0 ≤ q x := by simpa [q,p',hx] using ht t ht0.le hta.le x
  refine ⟨q,?_,⟨same_of_zero.mpr ?_,?_⟩,?_⟩
  · intro x; obtain ⟨u,hu⟩ := hp x; obtain ⟨w,hw⟩ := hrat x
    exact ⟨u + t*w,by simp [q,hu,hw]⟩
  · funext j
    have h : Finite.image feature (q-p) j = t * Finite.image feature d j := by
      simp only [Finite.image,dot,q,Pi.sub_apply,add_sub_cancel_left,mul_sum,mul_assoc]
    rw [h,h0,Pi.zero_apply,mul_zero]
  · rw [hz.debt]; unfold negative
    rw [sum_eq_single z (fun x _ hx => max_eq_right (neg_nonpos.mpr (hq x hx))) (by simp)]
    exact max_lt (neg_lt_neg (lt_add_of_pos_right _ (mul_pos ht0 (by rw [dz]; norm_num)))) (neg_pos.mpr hz.1)
  · have hsub : changed p q ⊆ supp d := by
      intro x hx; rw [mem_supp]; intro he'; exact (mem_filter.mp hx).2 (by simp [q,he'])
    apply (card_le_card hsub).trans
    simpa only [Fintype.card_option,card_mon] using (rank_bound (A := B) hl)

theorem rationalSharp (c m : ℕ) (hm : 0 < m) (h : repairable (sharp I c m)) :
    Rational (sharp I c m) ∧ rationalRepair (sharp I c m) := by
  let a (x : Finset I) : ℤ := (if x ∈ donors I then (c:ℤ) else 0) - (if univ = x then 1 else 0)
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have ha (x : Finset I) : (m:ℝ) * sharp I c m x = (a x : ℝ) := by
    simp [sharp,a,mul_div_cancel₀ _ hp.ne']
  refine ⟨fun x => ⟨(a x : ℚ) / m,?_⟩,?_⟩
  · rw [Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,← ha,mul_div_cancel_left₀ _ hp.ne']
  obtain ⟨q,hq,hpos⟩ := h
  obtain ⟨v,he,_,hs,hl⟩ := sparse feature (fun x => (m:ℝ)*q x)
  have hrat : Rational v := by
    apply rational_on_basis entry _ v hl (fun j => ∑ x, a x * entry x j)
    · change Finite.image feature v = _
      rw [he]; funext j
      have he' : Finite.image feature (fun x => (m:ℝ)*q x) j = (m:ℝ)*Finite.image feature q j := by
        simp only [Finite.image,dot,mul_sum,mul_assoc]
      rw [he',← hq]
      simp only [Finite.image,dot,mul_sum,← mul_assoc,ha,Int.cast_sum,Int.cast_mul,feature]
    · intro x j; unfold entry; split <;> simp
  refine ⟨fun x => v x / (m:ℝ),?_,?_,fun x => div_nonneg ((hs x).1 (mul_nonneg hp.le (hpos x))) hp.le⟩
  · intro x; obtain ⟨y,hy⟩ := hrat x; exact ⟨y/m,by simp [hy]⟩
  · unfold same; rw [hq]; funext j
    have hv : Finite.image feature (fun x => v x / (m:ℝ)) j = Finite.image feature v j * (m:ℝ)⁻¹ := by
      simp only [Finite.image,dot,div_eq_mul_inv,sum_mul,mul_right_comm _ _ (m:ℝ)⁻¹]
    rw [hv,he]
    simp only [Finite.image,dot,mul_assoc,← mul_sum]
    rw [← div_eq_mul_inv,mul_div_cancel₀ _ hp.ne']

theorem rationalSharpSupport (I : Type) [Fintype I] [DecidableEq I] (hn : 3 ≤ Fintype.card I) (b : ℕ) :
    (∀ p : Weights I, Rational p → (∑ x, p x) = 1 → (∃ z, oneNegative p z) → rationalRepair p →
      ∃ q, Rational q ∧ improve p q ∧ (changed p q).card ≤ b) ↔ dimension (Fintype.card I) + 1 ≤ b := by
  constructor
  · intro h
    obtain ⟨c,m,hm,ht,hz,hr,hd⟩ := supportLower I hn
    obtain ⟨hp,hr'⟩ := rationalSharp c m hm hr
    obtain ⟨q,_,hq,hb⟩ := h _ hp ht ⟨_,hz⟩ hr'
    exact (hd q hq).trans hb
  · rintro h p hp _ ⟨z,hz⟩ ⟨r,_,he,hr⟩
    obtain ⟨q,hs,hq,hc⟩ := rationalUpper hp hz ⟨r,he,hr⟩
    exact ⟨q,hs,hq,hc.trans h⟩

#print axioms rationalSharpSupport
end SignedRepair.Cube
