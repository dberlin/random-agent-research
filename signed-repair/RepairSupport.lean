module
public import RepairInterpolation
@[expose] public section
noncomputable section
namespace SignedRepair.Cube
open Finset SignedRepair.Finite
variable {I : Type} [Fintype I] [DecidableEq I] {p q : Weights I} {z : Finset I}

omit [DecidableEq I] in
theorem oneNegative.debt (h : oneNegative p z) : negative p = -p z := by
  unfold negative; rw [sum_eq_single z,max_eq_left (neg_nonneg.mpr h.1.le)]
  · exact fun x _ hx => max_eq_right (neg_nonpos.mpr (h.2 x hx))
  · simp

theorem supportUpper (hz : oneNegative p z) (hr : repairable p) :
    ∃ q, improve p q ∧ (changed p q).card ≤ dimension (Fintype.card I) + 1 := by
  obtain ⟨r,he,hr⟩ := hr
  let A (x : Finset I) (i : Option (Mon I)) : ℝ := match i with
    | none => if z = x then 1 else 0
    | some j => feature x j
  obtain ⟨d,hd,_,hs,hl⟩ := sparse A (r-p)
  have dz : 0 < d z := by
    have hh := congrFun hd none
    simp only [Finite.image,dot,A,mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,ite_true,Pi.sub_apply] at hh
    rw [hh]; exact sub_pos.mpr (hz.1.trans_le (hr z))
  have h0 : Finite.image feature d = 0 := by
    funext j; exact (congrFun hd (some j)).trans (congrFun (same_of_zero.mp he) j)
  let p' (x) := if x = z then 0 else p x
  have good (x) : 0 < p' x ∨ 0 ≤ d x ∧ 0 ≤ p' x := by
    by_cases hx : x = z
    · subst x; exact .inr ⟨dz.le,by simp [p']⟩
    rw [show p' x = p x by simp [p',hx]]
    rcases (hz.2 x hx).eq_or_lt with h|h
    · exact .inr ⟨(hs x).1 (by simp [← h,hr x]),h.le⟩
    · exact .inl h
  obtain ⟨a,ha,ht⟩ := step p' d good
  let q (x) := p x + a * d x
  have hq (x) (hx : x ≠ z) : 0 ≤ q x := by simpa [q,p',hx] using ht a ha.le le_rfl x
  refine ⟨q,⟨same_of_zero.mpr ?_,?_⟩,?_⟩
  · funext j
    change Finite.image feature (q-p) j = 0
    have h : Finite.image feature (q-p) j = a * Finite.image feature d j := by
      simp only [Finite.image,dot,q,Pi.sub_apply,add_sub_cancel_left,mul_sum,mul_assoc]
    rw [h,h0,Pi.zero_apply,mul_zero]
  · rw [hz.debt]; unfold negative
    rw [sum_eq_single z (fun x _ hx => max_eq_right (neg_nonpos.mpr (hq x hx))) (by simp)]
    exact max_lt (neg_lt_neg (lt_add_of_pos_right _ (mul_pos ha dz))) (neg_pos.mpr hz.1)
  · have hsub : changed p q ⊆ supp d := by
      intro x hx; rw [mem_supp]; intro he'; exact (mem_filter.mp hx).2 (by simp [q,he'])
    apply (card_le_card hsub).trans
    simpa only [Fintype.card_option,card_mon] using (rank_bound (A := A) hl)

/-- The three quadratic tests that force individual changes. -/
def agrees (f : Finset I → ℝ) := ∀ p q : Weights I, same p q → dot p f = dot q f

def hits (s x : Finset I) : ℝ := if s ⊆ x then 1 else 0

theorem hit_agrees (s : Finset I) (h : s.card ≤ 2) : agrees (hits s) := by
  intro p q he; simpa [dot,hits,moment] using same_iff.mp he s h

theorem agrees.combine {f g : Finset I → ℝ} (hf : agrees f) (hg : agrees g) (a b : ℝ) :
    agrees (fun x => a * f x + b * g x) := by
  intro p q he
  have e (w : Weights I) : dot w (fun x => a * f x + b * g x) = a*dot w f + b*dot w g := by
    simp only [dot,mul_add,mul_sum,sum_add_distrib,mul_left_comm a,mul_left_comm b]
  rw [e,e,hf _ _ he,hg _ _ he]

theorem agrees.total {f : I → Finset I → ℝ} (hf : ∀ i, agrees (f i)) :
    agrees (fun x => ∑ i, f i x) := by
  intro p q he
  have e (w : Weights I) : dot w (fun x => ∑ i, f i x) = ∑ i, dot w (f i) := by
    simp only [dot,mul_sum]; exact sum_comm
  rw [e,e]; exact sum_congr rfl fun i _ => hf i _ _ he

def singleTest (i : I) (x : Finset I) : ℝ := if i ∈ x then (x.card:ℝ) - 2 else 0
def emptyTest (x : Finset I) : ℝ := ((x.card:ℝ)-1)*(x.card-2)

theorem singles_agree (i : I) : agrees (singleTest i) := by
  have ht := agrees.total (f := fun j => hits {i,j}) (fun j => hit_agrees _ ((card_insert_le _ _).trans (by simp)))
  have he : singleTest i = fun x => (1:ℝ) * (∑ j : I, hits {i,j} x) + (-2) * hits {i} x := by
    funext x; by_cases hi : i ∈ x <;> simp [singleTest,hits,Finset.insert_subset_iff,hi]; ring
  rw [he]; exact ht.combine (hit_agrees _ (by simp)) _ _

theorem empty_agree : agrees (emptyTest (I := I)) := by
  have h (x : Finset I) : (∑ i, singleTest i x) = (x.card:ℝ) * (x.card - 2) := by
    simp [singleTest, sum_ite_mem]; ring
  have hh (x : Finset I) : (∑ i, hits {i} x) = (x.card:ℝ) := by simp [hits]
  have he : (emptyTest (I := I)) = fun x => 1 * (∑ i, singleTest i x) + (-1) *
      (1 * (∑ i, hits {i} x) + (-2) * hits ∅ x) := by
    funext x; rw [h,hh]; simp [emptyTest,hits]; ring
  rw [he]
  exact (agrees.total singles_agree).combine
    ((agrees.total (f := fun i => hits {i}) (fun i => hit_agrees _ (by simp))).combine
      (hit_agrees _ (by simp)) _ _) _ _

def donors (I : Type) [Fintype I] [DecidableEq I] := (tests I).filter fun x => x.card ≠ 1

@[simp] theorem donor_iff (x : Finset I) : x ∈ donors I ↔ x.card = 0 ∨ x.card = 2 := by
  simp only [donors,mem_filter,mem_tests]; omega

theorem barrier (hn : 3 ≤ Fintype.card I) (s : Finset I) (hs : s.card ≤ 2) :
    ∃ f : Finset I → ℝ, agrees f ∧ 0 < f univ ∧
      (∀ x, x ≠ s → 0 ≤ f x ∧ f x ≤ f univ) ∧ (∀ x ∈ donors I, x ≠ s → f x = 0) := by
  have hnr : (3:ℝ) ≤ Fintype.card I := by exact_mod_cast hn
  rcases show s.card = 0 ∨ s.card = 1 ∨ s.card = 2 by omega with h|h|h
  · refine ⟨emptyTest,empty_agree,?_,?_,?_⟩
    · simp only [emptyTest,card_univ]; exact mul_pos (by linarith) (by linarith)
    · intro x hx
      have hx1 : 1 ≤ x.card := by
        by_contra! hc; exact hx ((card_eq_zero.mp (by omega : x.card = 0)).trans (card_eq_zero.mp h).symm)
      have hle : (x.card:ℝ) ≤ Fintype.card I := by exact_mod_cast x.card_le_univ
      simp only [emptyTest,card_univ]
      by_cases he : x.card = 1
      · rw [he]; norm_num; nlinarith
      have h2 : (2:ℝ) ≤ x.card := by exact_mod_cast (by omega : 2 ≤ x.card)
      exact ⟨mul_nonneg (by linarith) (by linarith),mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)⟩
    · intro x hx he
      rcases (donor_iff x).mp hx with h'|h'
      · exact (he ((card_eq_zero.mp h').trans (card_eq_zero.mp h).symm)).elim
      · simp [emptyTest,h']
  · obtain ⟨i,rfl⟩ := card_eq_one.mp h
    refine ⟨singleTest i,singles_agree i,?_,?_,?_⟩
    · simp only [singleTest,mem_univ,ite_true,card_univ]; linarith
    · intro x hx
      have hle : (x.card:ℝ) ≤ Fintype.card I := by exact_mod_cast x.card_le_univ
      simp only [singleTest,mem_univ,ite_true,card_univ]
      split
      next hi =>
        have hlt : ({i} : Finset I).card < x.card := card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr hi,hx.symm⟩)
        have h2 : (2:ℝ) ≤ x.card := by exact_mod_cast (by simp at hlt; omega : 2 ≤ x.card)
        constructor <;> linarith
      next => constructor <;> linarith
    · intro x hx _; rcases (donor_iff x).mp hx with h'|h'
      · simp [card_eq_zero.mp h',singleTest]
      · simp [singleTest,h']
  · refine ⟨hits s,hit_agrees _ hs,by simp [hits],?_,?_⟩
    · intro x _; simp [hits]; split <;> simp
    · intro x hx he
      have hle := (mem_tests x).mp (mem_filter.mp hx).1
      have hns : ¬s ⊆ x := fun h' => he (eq_of_subset_of_card_le h' (hle.trans_eq h.symm)).symm
      simp [hits,hns]

/-- If a test is conserved and every positive donor except s is tight,
    strict improvement must change s. At s itself the test may have either
    sign: subtract its single-coordinate contribution when comparing. -/
theorem forced (hz : oneNegative p univ) (hd : ∀ x, x ≠ univ → x ∉ donors I → p x = 0)
    (hg : improve p q) (s : Finset I) (hne : s ≠ univ)
    (f : Finset I → ℝ) (ha : agrees f) (hp : 0 < f univ)
    (hr : ∀ x, x ≠ s → 0 ≤ f x ∧ f x ≤ f univ)
    (ht : ∀ x ∈ donors I, x ≠ s → f x = 0) : p s ≠ q s := by
  intro he
  let g (x) := if s = x then (0:ℝ) else f x
  have remove (w : Weights I) : dot w g = dot w f - w s * f s := by
    have eq (x) : w x * g x = w x * f x - (if s = x then w x*f x else 0) := by
      by_cases h : s = x <;> simp [h,g]
    simp only [dot,eq,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true]
  have heq : dot p g = dot q g := by rw [remove,remove,ha _ _ hg.1,he]
  have htight : dot p g = p univ * f univ := by
    unfold dot; rw [sum_eq_single univ]
    · simp [g,hne]
    · intro x _ hx
      by_cases h : s = x
      · simp [g,h]
      by_cases hu : x ∈ donors I
      · simp [g,h,ht x hu (Ne.symm h)]
      · rw [hd x hx hu,zero_mul]
    · simp
  have low : -(f univ * negative q) ≤ dot q g := by
    unfold negative dot; rw [mul_sum,← sum_neg_distrib]
    apply sum_le_sum
    intro x _
    have hh : 0 ≤ g x ∧ g x ≤ f univ := by
      by_cases h : s = x
      · simp [g,h,hp.le]
      · simpa [g,h] using hr x (Ne.symm h)
    rcases le_or_gt (q x) 0 with h|h
    · rw [max_eq_left (neg_nonneg.mpr h)]
      linarith only [mul_le_mul_of_nonpos_left hh.2 h]
    · rw [max_eq_right (neg_nonpos.mpr h.le),mul_zero,neg_zero]
      exact mul_nonneg h.le hh.1
  have gain := hg.2; rw [hz.debt] at gain
  linarith only [heq,htight,low,mul_lt_mul_of_pos_left gain hp]

theorem all_forced (hn : 3 ≤ Fintype.card I) (hz : oneNegative p univ)
    (hd : ∀ x, x ≠ univ → x ∉ donors I → p x = 0) (hg : improve p q) :
    dimension (Fintype.card I) + 1 ≤ (changed p q).card := by
  have hfull : (univ : Finset I) ∉ tests I := by rw [mem_tests,card_univ]; omega
  have sub : insert univ (tests I) ⊆ changed p q := by
    intro x hx; apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
    rcases mem_insert.mp hx with rfl|hx
    · intro e
      have h := single_le_sum (f := fun x => max (-q x) 0) (fun _ _ => le_max_right _ _) (mem_univ univ)
      have gain := hg.2; rw [hz.debt,e] at gain
      exact gain.not_ge ((le_max_left _ _).trans h)
    · obtain ⟨f,ha,hp,hr,ht⟩ := barrier hn x ((mem_tests x).mp hx)
      exact forced hz hd hg x (by rintro rfl; contradiction) f ha hp hr ht
  simpa only [card_insert_of_notMem hfull,card_tests] using card_le_card sub

/-- Lower example is a normalized integer table. Its repair follows from
    triangular interpolation; the singleton coefficient has the correct
    sign by the very same exposing test used for necessity. -/
def sharp (I : Type) [Fintype I] [DecidableEq I] (c m : ℕ) : Weights I := fun x =>
  ((if x ∈ donors I then (c:ℝ) else 0) - (if univ = x then 1 else 0)) / m

theorem supportLower (I : Type) [Fintype I] [DecidableEq I] (hn : 3 ≤ Fintype.card I) :
    ∃ c m : ℕ, 0 < m ∧ (∑ x, sharp I c m x) = 1 ∧ oneNegative (sharp I c m) univ ∧
      repairable (sharp I c m) ∧ ∀ q, improve (sharp I c m) q →
        dimension (Fintype.card I) + 1 ≤ (changed (sharp I c m) q).card := by
  let z := (univ : Finset I)
  let e (x) : ℝ := if z = x then 1 else 0
  obtain ⟨v,hv,hs⟩ := basis_move z
  have hsingle (i : I) : v {i} ≤ 0 := by
    have ht : dot v (singleTest i) = dot e (singleTest i) := singles_agree i _ _ hs
    unfold dot at ht
    have eq : (∑ x, v x * singleTest i x) = v {i} * singleTest i {i} := by
      rw [sum_eq_single {i}]
      · intro x _ hx
        by_cases h : i ∈ x
        · have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            (show ({i} : Finset I) ⊆ x ∧ _ from ⟨singleton_subset_iff.mpr h,hx.symm⟩))
          simp only [card_singleton] at hlt
          by_cases h2 : x.card = 2
          · simp [singleTest,h2]
          · rw [hv _ (by omega),zero_mul]
        · simp [singleTest,h]
      · simp
    rw [eq] at ht
    simp only [e,z,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true] at ht
    simp [singleTest] at ht
    have hd : (3:ℝ) ≤ Fintype.card I := by exact_mod_cast hn
    linarith
  obtain ⟨x,_,hx⟩ := exists_max_image univ v ⟨∅,mem_univ _⟩
  obtain ⟨c,hc⟩ := exists_nat_gt (max (v x) 1)
  have hc' : 1 < c := by exact_mod_cast (le_max_right _ _).trans_lt hc
  let m := c * (donors I).card - 1
  have hm : 1 < c * (donors I).card := by
    have h : 0 < (donors I).card := card_pos.mpr ⟨∅,by simp⟩
    exact hc'.trans_le (Nat.le_mul_of_pos_right _ h)
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr (by unfold m; omega)
  have hz : z ∉ donors I := by rw [donor_iff]; simp [z]; omega
  have hneg : oneNegative (sharp I c m) univ := by
    constructor
    · have : (univ : Finset I) ∉ donors I := hz
      simp only [sharp,this,ite_false,ite_true,zero_sub]
      exact div_neg_of_neg_of_pos (by norm_num) hm'
    · intro u hu; simp only [sharp,Ne.symm hu,ite_false,sub_zero]; split <;> positivity
  refine ⟨c,m,Nat.cast_pos.mp hm',?_,hneg,?_,?_⟩
  · have hid : (m:ℝ) = c * ((donors I).card:ℝ) - 1 := by
      rw [show m = _ from rfl,Nat.cast_sub hm.le,Nat.cast_mul,Nat.cast_one]
    simp only [sharp,div_eq_mul_inv,← sum_mul,sum_sub_distrib,sum_ite_mem,univ_inter,sum_const,
      nsmul_eq_mul,sum_ite_eq,mem_univ,ite_true]
    rw [mul_comm ((donors I).card:ℝ),← hid,mul_inv_cancel₀ hm'.ne']
  · let r (u) := sharp I c m u + (e u - v u) / (m:ℝ)
    refine ⟨r,same_of_zero.mpr ?_,?_⟩
    · have h0 := same_of_zero.mp hs
      have id : r - sharp I c m = fun u => (e-v) u * (m:ℝ)⁻¹ := by
        funext u; simp [r,div_eq_mul_inv]
      have h1 : Finite.image feature (r-sharp I c m) = fun j => Finite.image feature (e-v) j * (m:ℝ)⁻¹ := by
        rw [id]; funext j; simp only [Finite.image,dot,sum_mul,mul_right_comm _ _ (m:ℝ)⁻¹]
      rw [h1]; change Finite.image feature (e-v) = 0 at h0; rw [h0]; simp; rfl
    · intro u
      have hu : v u ≤ if u ∈ donors I then (c:ℝ) else 0 := by
        split
        · exact (hx _ (mem_univ _)).trans ((le_max_left _ _).trans hc.le)
        next h =>
          rw [donor_iff] at h
          by_cases h' : u.card = 1
          · obtain ⟨i,rfl⟩ := card_eq_one.mp h'; exact hsingle i
          · exact (hv u (by omega)).le
      unfold r sharp e z; rw [← add_div]; exact div_nonneg (by linarith) hm'.le
  · intro q hq
    exact all_forced hn hneg (fun u hu hd => by simp [sharp,hu.symm,hd]) hq

theorem sharpSupport (I : Type) [Fintype I] [DecidableEq I] (hn : 3 ≤ Fintype.card I) (b : ℕ) :
    (∀ p : Weights I, (∑ x, p x) = 1 → (∃ z, oneNegative p z) → repairable p →
      ∃ q, improve p q ∧ (changed p q).card ≤ b) ↔ dimension (Fintype.card I) + 1 ≤ b := by
  constructor
  · intro h
    obtain ⟨c,m,_,hm,hz,hr,hd⟩ := supportLower I hn
    obtain ⟨q,hq,hb⟩ := h _ hm ⟨_,hz⟩ hr
    exact (hd q hq).trans hb
  · rintro h p _ ⟨z,hz⟩ hr
    obtain ⟨q,hq,hc⟩ := supportUpper hz hr
    exact ⟨q,hq,hc.trans h⟩

#print axioms sharpSupport
#print axioms supportLower
end SignedRepair.Cube
