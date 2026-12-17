module
public import RepairCube
public import RepairCramer
@[expose] public section
namespace SignedRepair.Cube
open Finset SignedRepair.Finite
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Only the values of `z` at the distinct explicitly supplied rows are
    stored or consulted. A common denominator can be the product of the
    supplied denominators; its bit length is at most the sum of theirs. -/
structure Packet (I : Type) where
  rows : Finset (Finset I)
  z : Finset I → ℤ

namespace Packet
variable (p : Packet I)

def tally (j : Finset I) : ℤ := ∑ x ∈ p.rows, if j ⊆ x then p.z x else 0
def deficit : ℤ := ∑ x ∈ p.rows, max (-p.z x) 0

def bounded (b : ℕ) := ∀ x ∈ p.rows, |p.z x| ≤ (2:ℤ)^b
instance (b : ℕ) : Decidable (p.bounded b) :=
  Finset.decidableDforallFinset (s := p.rows) (p := fun x _ => |p.z x| ≤ (2:ℤ)^b)

def valid (m b : ℕ) := 0 < m ∧ m ≤ 2^b ∧ Fintype.card I ≤ b ∧ p.rows.card ≤ b ∧
  p.bounded b ∧ p.tally ∅ = m

def D (I : Type) [Fintype I] := dimension (Fintype.card I)

def limit (I : Type) [Fintype I] (b : ℕ) := bits (D I) (b+b)

def matchesTests (d : ℤ) (w : Packet I) := ∀ j ∈ tests I, w.tally j = d*p.tally j

instance (d : ℤ) (w : Packet I) : Decidable (p.matchesTests d w) :=
  Finset.decidableDforallFinset (s := tests I) (p := fun j _ => w.tally j = d*p.tally j)

/-- The witness represents q with denominator m*d. The verifier uses only
    signed integer arithmetic and enumerates the empty, singleton and pair tests. -/
def accepts (b : ℕ) (d : ℤ) (w : Packet I) : Bool :=
  decide (0 < d ∧ d ≤ 2^(limit I b) ∧ w.rows.card ≤ D I ∧ w.bounded (limit I b) ∧
    w.deficit < d*p.deficit ∧ p.matchesTests d w)

noncomputable section

def view : Weights I := fun x => if x ∈ p.rows then (p.z x : ℝ) else 0
def normalized (m : ℕ) : Weights I := fun x => p.view x / (m:ℝ)

omit [Fintype I] in
theorem zero_out {x : Finset I} (h : x ∉ p.rows) : p.view x = 0 := by simp [view,h]

theorem view_moment (j : Finset I) : moment p.view j = p.tally j := by
  unfold moment tally
  rw [← sum_subset (subset_univ p.rows) (by intro i _ hi; simp [p.zero_out hi]), Int.cast_sum]
  apply sum_congr rfl; intro i hi; simp [view,hi]

theorem debt_view : negative p.view = p.deficit := by
  unfold negative deficit
  rw [← sum_subset (subset_univ p.rows) (by intro i _ hi; simp [p.zero_out hi]), Int.cast_sum]
  apply sum_congr rfl; intro i hi; simp [view,hi]

theorem moment_norm (m : ℕ) (j : Finset I) : moment (p.normalized m) j = p.tally j / (m:ℝ) := by
  rw [← view_moment]; simp only [moment,normalized,div_eq_mul_inv,sum_mul,ite_mul,zero_mul]

theorem debt_norm {m : ℕ} (hm : 0 < m) : negative (p.normalized m) = p.deficit / (m:ℝ) := by
  rw [← debt_view]
  have h : (0:ℝ) < m := by exact_mod_cast hm
  unfold negative normalized; simp only [div_eq_mul_inv,sum_mul]
  apply sum_congr rfl; intro i _
  rcases le_or_gt (p.view i) 0 with h'|h'
  · rw [max_eq_left (neg_nonneg.mpr h'),max_eq_left (neg_nonneg.mpr
      (mul_nonpos_of_nonpos_of_nonneg h' (by positivity))),neg_mul]
  · rw [max_eq_right (neg_nonpos.mpr h'.le),max_eq_right (neg_nonpos.mpr
      (mul_nonneg h'.le (by positivity))),zero_mul]

theorem tally_bound {m b : ℕ} (h : p.valid m b) (j : Finset I) : |p.tally j| ≤ 2^(b+b) := by
  have hu (i) (hi : i ∈ p.rows) : |if j ⊆ i then p.z i else 0| ≤ 2^b := by
    split
    · exact h.2.2.2.2.1 i hi
    · simp
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_card_nsmul _ _ _ hu).trans
  rw [nsmul_eq_mul,pow_add]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.2.2.2.1.trans (Nat.lt_two_pow_self.le)) (by positivity)

theorem sound {m b : ℕ} (hm : 0 < m) {d : ℤ} {w : Packet I} (h : p.accepts b d w = true) :
    improve (p.normalized m) (w.normalized (d.toNat * m)) := by
  unfold accepts at h
  obtain ⟨hd,_,_,_,hneg,hmom⟩ := of_decide_eq_true h
  have hd' : 0 < d.toNat := by omega
  have hc : (d.toNat : ℝ) = d := by exact_mod_cast Int.toNat_of_nonneg hd.le
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have hp' : (0:ℝ) < d := by exact_mod_cast hd
  constructor
  · apply same_iff.mpr; intro j hj
    rw [moment_norm,moment_norm,hmom j ((mem_tests _).mpr hj),Nat.cast_mul,hc,Int.cast_mul]
    exact (mul_div_mul_left _ _ hp'.ne').symm
  · rw [debt_norm _ (Nat.mul_pos hd' hm),debt_norm _ hm,Nat.cast_mul,hc]
    have he : (w.deficit : ℝ) < d*(p.deficit : ℝ) := by exact_mod_cast hneg
    rw [div_mul_eq_div_div]
    exact div_lt_div_of_pos_right ((div_lt_iff₀ hp').mpr (by rw [mul_comm]; exact he)) hp

theorem complete {m b : ℕ} (h : p.valid m b) {q : Weights I} (hq : improve (p.normalized m) q) :
    ∃ (d : ℤ) (w : Packet I), p.accepts b d w = true := by
  classical
  obtain ⟨v,he,hv,_,hl⟩ := sparse feature q
  have hdim : (supp v).card ≤ D I := (rank_bound hl).trans_eq (card_mon I)
  have hm : (0:ℝ) < m := by exact_mod_cast h.1
  let S := supp v
  let A (x : S) (j : Mon I) := entry x j
  have ha (x : S) (j : Mon I) : |A x j| ≤ 1 := by unfold A entry; split <;> simp
  have heq : same (p.normalized m) v := hq.1.trans he.symm
  have hh (j : Mon I) : (∑ x : S, ((m : ℝ)*v x) * (A x j : ℝ)) = (p.tally j.val : ℝ) := by
    have hi : Finite.image feature v j = (p.tally j.val : ℝ) / m := by
      rw [← heq,eval_moment,moment_norm]
    unfold Finite.image dot at hi
    rw [sum_on (S := S) (by
      intro x hx
      have hz : v x = 0 := by simpa [S] using hx
      simp [hz])] at hi
    simp only [mul_assoc,← mul_sum]
    change (m:ℝ) * (∑ x : S, v x * feature x j) = _
    rw [hi,mul_div_cancel₀ _ hm.ne']
  obtain ⟨d,z,hd,hdb,hz⟩ := integerize A (fun x => (m:ℝ) * v x) (fun j => p.tally j.val) ha
    (fun j => p.tally_bound h j.val) hl hh
  rw [card_mon] at hdb hz
  let w : Packet I := ⟨S,fun x => if hx : x ∈ S then z ⟨x,hx⟩ else 0⟩
  have hw (x) : w.view x = (d:ℝ) * (m * v x) := by
    by_cases hx : x ∈ S
    · simpa [view,w,hx] using (hz ⟨x,hx⟩).2
    · have h0 : v x = 0 := by simpa [S] using hx
      simp [view,w,hx,h0]
  have hdp : (0:ℝ) < d := by exact_mod_cast hd
  refine ⟨d,w,decide_eq_true ⟨hd,hdb,hdim,?_,?_,?_⟩⟩
  · intro x hx; change x ∈ S at hx
    simpa [w,hx,limit,D] using (hz ⟨x,hx⟩).1
  · have ht : (w.deficit : ℝ) = (d:ℝ) * (m * negative v) := by
      rw [← debt_view]; unfold negative; rw [mul_sum,mul_sum]
      apply sum_congr rfl; intro i _; rw [hw]
      rcases le_or_gt (v i) 0 with h'|h'
      · rw [max_eq_left (neg_nonneg.mpr h'),max_eq_left (neg_nonneg.mpr
          (mul_nonpos_of_nonneg_of_nonpos hdp.le (mul_nonpos_of_nonneg_of_nonpos hm.le h')))]; ring
      · rw [max_eq_right (neg_nonpos.mpr h'.le),max_eq_right (neg_nonpos.mpr (by positivity))]; ring
    have hlt := hv.trans_lt hq.2
    rw [p.debt_norm h.1,lt_div_iff₀ hm,mul_comm] at hlt
    have hf := mul_lt_mul_of_pos_left hlt hdp
    rw [← ht] at hf; exact_mod_cast hf
  · intro j hj
    have ht : (w.tally j : ℝ) = (d:ℝ) * p.tally j := by
      rw [← view_moment]
      have hv' : moment v j = (p.tally j : ℝ) / m := by
        rw [← same_iff.mp heq _ ((mem_tests _).mp hj),moment_norm]
      have eq : moment w.view j = (d:ℝ) * (m * moment v j) := by
        unfold moment; simp only [hw,mul_sum,mul_ite,mul_zero]
      rw [eq,hv',mul_div_cancel₀ _ hm.ne']
    exact_mod_cast ht
end
/-- A width-n row and a sign plus magnitude field for each numerator,
    followed by the common multiplier. Allow a delimiter for each row. -/
def witnessLength (I : Type) [Fintype I] (b : ℕ) (w : Packet I) :=
  w.rows.card * (Fintype.card I + limit I b + 3) + limit I b + 2

def sizePoly (b : ℕ) := 1 + b*b
def bitPoly (b : ℕ) := bits (sizePoly b) (b+b)
def lengthPoly (b : ℕ) := sizePoly b * (b + bitPoly b + 3) + bitPoly b + 2

/-- Scan both sparse lists for every monomial. Include enumeration and
    duplicate removal from the n-by-n product. Charge quadratic bit work
    per arithmetic operation (including comparisons and powers of two).
    `L` includes headroom for the product of two fields and either sum. -/
def scan (n u v t l : ℕ) :=
  (32 + (1+n*n)^2 + (t+3)*(u+v+1)) * (n+2) * (l+2)^2

def check (b : ℕ) (d : ℤ) (w : Packet I) : Run Bool :=
  ⟨p.accepts b d w,scan (Fintype.card I) p.rows.card w.rows.card (tests I).card
    (limit I b + b + p.rows.card + w.rows.card + 8)⟩

def checkPoly (b : ℕ) := scan b b (sizePoly b) (sizePoly b) (bitPoly b + b + b + sizePoly b + 8)

theorem check_bounds {b m : ℕ} (hp : p.valid m b) (d : ℤ) (w : Packet I) (hw : w.rows.card ≤ D I) :
    witnessLength I b w ≤ lengthPoly b ∧ (p.check b d w).cost ≤ checkPoly b := by
  have hn := hp.2.2.1
  have hu := hp.2.2.2.1
  have ht : (tests I).card ≤ sizePoly b := (tests_bound I).trans (by unfold sizePoly; gcongr)
  have hd : D I ≤ sizePoly b := by rw [card_tests] at ht; exact ht
  have hv := hw.trans hd
  have hl : limit I b ≤ bitPoly b := by unfold limit bitPoly bits; gcongr
  constructor
  · unfold witnessLength lengthPoly; gcongr
  · simp only [check,checkPoly,scan]; gcongr

theorem check_polynomial : Poly lengthPoly ∧ Poly checkPoly := by
  have b := Poly.arg
  have s : Poly sizePoly := (Poly.const 1).add (b.mul b)
  have l : Poly bitPoly := (s.mul s).add ((s.add (b.add b)).mul s)
  have m := (((l.add b).add b).add s).add (.const 8)
  have t := ((Poly.const 32).add (s.pow 2)).add
    ((s.add (.const 3)).mul ((b.add s).add (.const 1)))
  exact ⟨((s.mul ((b.add l).add (.const 3))).add l).add (.const 2),
    (t.mul (b.add (.const 2))).mul ((m.add (.const 2)).pow 2)⟩

theorem membership {m b : ℕ} (hp : p.valid m b) :
    (∃ q, improve (p.normalized m) q) ↔
    ∃ d w, (p.check b d w).value = true ∧ w.rows.card ≤ D I ∧
      0 < d ∧ d ≤ 2^(bitPoly b) ∧ w.bounded (bitPoly b) ∧
      witnessLength I b w ≤ lengthPoly b ∧ (p.check b d w).cost ≤ checkPoly b := by
  constructor
  · rintro ⟨q,hq⟩
    obtain ⟨d,w,h⟩ := p.complete hp hq
    have h' := h; unfold accepts at h'
    obtain ⟨hd,hdb,hw,hwb,_⟩ := of_decide_eq_true h'
    have hn := hp.2.2.1
    have ht : D I ≤ sizePoly b := by
      unfold D; rw [← card_tests]; exact (tests_bound I).trans (by unfold sizePoly; gcongr)
    have hl : (2:ℤ)^(limit I b) ≤ 2^(bitPoly b) := by
      unfold limit bitPoly bits; gcongr; norm_num
    exact ⟨d,w,h,hw,hd,hdb.trans hl,fun x hx => (hwb x hx).trans hl,p.check_bounds hp d w hw⟩
  · rintro ⟨d,w,h,_⟩; exact ⟨_,p.sound hp.1 (d := d) (w := w) h⟩
end Packet

/-- Arbitrary per-row fractions before clearing denominators. -/
structure Fractions (I : Type) where
  rows : Finset (Finset I)
  num : Finset I → ℤ
  den : Finset I → ℕ

namespace Fractions
variable (f : Fractions I)

def product := ∏ x ∈ f.rows, f.den x
def clear : Packet I := ⟨f.rows,fun x => f.num x * (∏ y ∈ f.rows.erase x, (f.den y : ℤ))⟩
noncomputable def table : Weights I := fun x => if x ∈ f.rows then (f.num x : ℝ) / f.den x else 0

def valid (b : ℕ) := Fintype.card I ≤ b ∧ f.rows.card ≤ b ∧
  (∀ x ∈ f.rows, 0 < f.den x ∧ f.den x ≤ 2^b ∧ |f.num x| ≤ 2^b) ∧ (∑ x, f.table x) = 1

def clearedBits (b : ℕ) := b + b*b

theorem clearing {b : ℕ} (h : f.valid b) :
    f.clear.valid f.product (clearedBits b) ∧ f.clear.normalized f.product = f.table := by
  obtain ⟨hn,hc,hb,hm⟩ := h
  have hp : 0 < f.product := prod_pos fun x hx => (hb x hx).1
  have small (S : Finset (Finset I)) (hs : S ⊆ f.rows) : (∏ x ∈ S, f.den x) ≤ 2^(b*b) := by
    apply (prod_le_prod (fun x hx => (hb x (hs hx)).2.1)).trans
    rw [prod_const,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ ((card_le_card hs).trans hc))
  have eq : f.clear.normalized f.product = f.table := by
    funext x
    by_cases hx : x ∈ f.rows
    · have he : f.product = f.den x * ∏ y ∈ f.rows.erase x, f.den y :=
        (mul_prod_erase _ f.den hx).symm
      have ht : (0:ℝ) < ∏ y ∈ f.rows.erase x, (f.den y : ℝ) := prod_pos
        (fun y hy => Nat.cast_pos.mpr (hb y (mem_erase.mp hy).2).1)
      simp only [Packet.normalized,Packet.view,clear,table,hx,ite_true,he,Nat.cast_mul,
        Int.cast_mul,Nat.cast_prod,Int.cast_prod,Int.cast_natCast]
      exact mul_div_mul_right _ _ ht.ne'
    · simp [Packet.normalized,Packet.view,table,clear,hx]
  have he : f.clear.tally ∅ = f.product := by
    have ht := f.clear.moment_norm f.product ∅
    rw [eq,moment_empty,hm,eq_div_iff (Nat.cast_ne_zero.mpr hp.ne'),one_mul] at ht
    exact_mod_cast ht.symm
  unfold clearedBits
  refine ⟨⟨hp,(small f.rows Subset.rfl).trans (Nat.pow_le_pow_right (by decide) (by omega)),
    by omega,by change f.rows.card ≤ _; omega,?_,he⟩,eq⟩
  intro x hx
  change x ∈ f.rows at hx
  simp only [clear,abs_mul,pow_add]
  have ht : |∏ y ∈ f.rows.erase x, (f.den y : ℤ)| ≤ 2^(b*b) := by
    rw [← Nat.cast_prod,abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast small _ (erase_subset x f.rows)
  exact mul_le_mul (hb x hx).2.2 ht (abs_nonneg _) (by positivity)

/-- Allow recomputing a common-denominator numerator on every read, even
    without a cache: at most one pass over all input denominators. -/
def verify (b : ℕ) (d : ℤ) (w : Packet I) : Run Bool :=
  let r := f.clear.check (clearedBits b) d w
  ⟨r.value,r.cost * (f.rows.card + 1)⟩

def verifierTime (b : ℕ) := Packet.checkPoly (clearedBits b) * (b+1)

theorem full_polynomials : Poly (fun b => Packet.lengthPoly (clearedBits b)) ∧ Poly verifierTime := by
  have compose {u : ℕ → ℕ} (h : Poly u) : Poly (fun b => u (clearedBits b)) := by
    induction h with
    | const c => exact .const c
    | arg => exact .add .arg (.mul .arg .arg)
    | add _ _ a b => exact .add a b
    | mul _ _ a b => exact .mul a b
    | pow _ k a => exact .pow a k
  exact ⟨compose Packet.check_polynomial.1,(compose Packet.check_polynomial.2).mul (.add .arg (.const 1))⟩

theorem generalMembership {b : ℕ} (h : f.valid b) :
    let B := clearedBits b
    (∃ q, improve f.table q) ↔
    ∃ d w, (f.verify b d w).value = true ∧ w.rows.card ≤ dimension (Fintype.card I) ∧
      0 < d ∧ d ≤ 2^(Packet.bitPoly B) ∧ w.bounded (Packet.bitPoly B) ∧
      Packet.witnessLength I B w ≤ Packet.lengthPoly B ∧
      (f.verify b d w).cost ≤ verifierTime b := by
  obtain ⟨hv,he⟩ := f.clearing h
  rw [← he]
  constructor
  · intro hx
    obtain ⟨d,w,ok,t,hd,u,z,l,c⟩ := (f.clear.membership hv).mp hx
    exact ⟨d,w,ok,t,hd,u,z,l,Nat.mul_le_mul c (Nat.add_le_add_right h.2.1 _)⟩
  · rintro ⟨d,w,ok,_⟩
    exact ⟨_,f.clear.sound hv.1 (w := w) (d := d) ok⟩
end Fractions

#print axioms Fractions.generalMembership
#print axioms Fractions.full_polynomials
end SignedRepair.Cube
