module
public import RepairDrift
@[expose] public section
noncomputable section
namespace SignedRepair
open Finset
variable {I : Type} [DecidableEq I] [Fintype I]

def normalize (m : ℕ) (u : Row I → ℤ) : Table I := fun r => (u r : ℝ) / m

def IntegralRepair (p : Table I) (m : ℕ) := ∃ u : Row I → ℤ, (∀ r, 0 ≤ u r) ∧ Exact p (normalize m u)

def PositiveCells (p : Table I) := ∀ i j, i ≠ j → ∀ a b, 0 < mean p (cell i j a b)

def affine (c a b : ℝ) (w : I → ℝ) (r : Row I) :=
  c + (if r.1 then a else 0) + (if r.2.1 then b else 0) + ∑ i ∈ r.2.2, w i

/-- Positive definiteness in quadratic-form notation, in coordinates (1,a,b,items). -/
def PositiveDefinite (p : Table I) := ∀ c a b : ℝ, ∀ w : I → ℝ,
  ¬ (c = 0 ∧ a = 0 ∧ b = 0 ∧ ∀ i, w i = 0) → 0 < mean p (fun r => (affine c a b w r)^2)

namespace Game
variable (G : Game I) (D : Finset I)

def C := 1000 * (Fintype.card I + 2)^4 * (1 + G.M)
def denom := G.C * (G.Z D).card - 1

def counts (r : Row I) : ℤ := (if r ∈ G.Z D then (G.C : ℤ) else 0) - (if z = r then 1 else 0)

def input := normalize (G.denom D) (G.counts D)

omit [DecidableEq I] in
theorem cap : 2 + 8 * (Fintype.card I)^2 < G.C := by
  unfold C
  apply lt_of_lt_of_le _ (Nat.le_mul_of_pos_right _ (by omega : 0 < 1 + G.M))
  let n := Fintype.card I
  have h : n^2 + 1 ≤ (n+2)^2 := by ring_nf; omega
  have hh : (n+2)^2 ≤ (n+2)^4 := Nat.pow_le_pow_right (by omega) (by decide)
  change 2 + 8 * n^2 < 1000 * (n+2)^4
  omega

theorem denominator : 1 < G.C * (G.Z D).card := by
  have h : 1 ≤ (G.Z D).card := card_pos.mpr ⟨_,G.lowEmpty D false false (.inl rfl)⟩
  have h' : 2 ≤ G.C := by have := G.cap; omega
  exact show 2 ≤ _ from (show 2 ≤ 2 * 1 by decide).trans (Nat.mul_le_mul h' h)

theorem denom_pos : 0 < (G.denom D : ℝ) := by
  have := G.denominator D
  exact Nat.cast_pos.mpr (by unfold denom; omega)

theorem integrate (f : Row I → ℝ) : mean (G.input D) f =
    ((G.C : ℝ) * ∑ r ∈ G.Z D, f r - f z) / G.denom D := by
  simp only [mean,input,normalize,counts,Int.cast_sub,Int.cast_ite,Int.cast_natCast,Int.cast_zero,
    Int.cast_one,div_eq_mul_inv,mul_right_comm _ (G.denom D : ℝ)⁻¹,← sum_mul,sub_mul,ite_mul,
    zero_mul,one_mul,sum_sub_distrib,sum_ite_mem,univ_inter,sum_ite_eq,mem_univ,ite_true,← mul_sum]
  ring

theorem mass_input : mass (G.input D) = 1 := by
  have he := G.integrate D (fun _ => 1)
  have ht : 1 ≤ G.C * (G.Z D).card := (G.denominator D).le
  have hd : (G.denom D : ℝ) = (G.C : ℝ) * (G.Z D).card - 1 := by
    rw [denom,Nat.cast_sub ht,Nat.cast_mul,Nat.cast_one]
  have hp := G.denom_pos D
  rw [hd] at he hp
  simpa [mean,mass,div_self hp.ne'] using he

theorem oneNegative (hm : 0 < G.M) : G.counts D z = -1 ∧
    (∀ r, r ≠ z → G.counts D r = if r ∈ G.Z D then (G.C : ℤ) else 0) ∧ z ∉ G.Z D := by
  have hn : z ∉ G.Z D := by rw [G.memZ,G.score_z]; simp [hm.ne']
  exact ⟨by simp [counts,hn],fun r hr => by simp [counts,Ne.symm hr],hn⟩

theorem debt_input (hm : 0 < G.M) : debt (G.input D) = 1 / (G.denom D : ℝ) := by
  obtain ⟨hz,ho,_⟩ := G.oneNegative D hm
  have hp := G.denom_pos D
  unfold debt
  rw [sum_eq_single z]
  · simp [input,normalize,hz,neg_div]
  · intro r _ hn
    apply max_eq_right
    apply neg_nonpos.mpr
    unfold input normalize; rw [ho r hn]; split <;> positivity
  · simp

theorem score_input (hm : 0 < G.M) : mean (G.input D) G.score = -(G.M * debt (G.input D)) := by
  rw [G.integrate D,G.debt_input D hm,G.score_z,sum_eq_zero (fun r hr => ((G.memZ D r).mp hr).2)]
  ring

theorem obstruction (hk : G.K ≤ G.W univ) (hm : 0 < G.M) (h : ∀ r, 0 ≤ G.score r)
    (c : ℝ) (hc : 0 ≤ c) (gap : c * G.B < G.M) (q : Table I)
    (hgain : debt q < debt (G.input D)) :
    let d := c * (debt (G.input D) - debt q)
    ¬ (Raw (G.input D) q d ∨ Cells (G.input D) q d ∨ TV (G.input D) q d) := by
  intro d he
  have hg := sub_pos.mpr hgain
  have hu := G.scoreDelta he (mul_nonneg hc hg.le)
  unfold Delta at hu
  rw [G.score_input D hm] at hu
  unfold d at hu
  linarith only [hu,G.lowerReal hk h q,mul_lt_mul_of_pos_right gap hg]

namespace Frame
variable {G D} {s : I} (f : G.Frame s D)
include f

theorem repairIntegral {y : Row I} (hy : G.score y = -1) : IntegralRepair (G.input D) (G.denom D) := by
  obtain ⟨a,ha,he⟩ := f.certificate hy
  let u (r : Row I) : ℤ := (if r ∈ G.Z D then (G.C : ℤ) - a r else 0) + (if y = r then (G.M : ℤ) else 0)
  refine ⟨u,fun r => ?_,fun t => ?_⟩
  · unfold u; apply add_nonneg
    · split
      next hr => exact sub_nonneg.mpr ((le_abs_self _).trans (ha r hr))
      next => exact le_rfl
    · split <;> simp
  · rw [G.integrate]
    simp only [mean,normalize,u,Int.cast_add,Int.cast_ite,Int.cast_sub,Int.cast_natCast,Int.cast_zero,
      div_eq_mul_inv,mul_right_comm _ (G.denom D : ℝ)⁻¹,← sum_mul,add_mul,ite_mul,zero_mul,
      sum_add_distrib,sum_ite_mem,univ_inter,sum_ite_eq,mem_univ,ite_true,sub_mul,sum_sub_distrib,
      he,Pi.add_apply,← mul_sum]
    ring

theorem itemTogether (i j : I) (hn : i ≠ j) : ∃ r ∈ G.Z D, i ∈ r.2.2 ∧ j ∈ r.2.2 := by
  by_cases hz : G.q i j = 0
  · refine ⟨(false,true,{i,j}), (G.memZ _ _).mpr ⟨.inr (spair _ _),?_⟩,by simp⟩
    simp [score,x,lookup,G.Q_two _ _ hn,hz]
  obtain ⟨k,hik,hjk,hi,hj,hw⟩ := f.cover i j hn hz
  refine ⟨(true,true,{i,j,k}), (G.memZ _ _).mpr ⟨.inr (striple _ _ _),?_⟩,by simp⟩
  rw [G.score_top,G.Q_three i j k hn hik hjk,hi,hj,W,sum_insert (by simp [hn,hik]),
    sum_insert (by simp [hjk]),sum_singleton,← Nat.add_assoc,hw]; push_cast; ring

omit f in
theorem controlItem (G : Game I) (D : Finset I) (a b c : Bool) (i : I) :
    ∃ r ∈ G.Z D, lookup r (.inl a) = b ∧ lookup r (.inr i) = c := by
  let d := if a then !b else b
  cases c
  · refine ⟨(d,!d,∅),G.lowEmpty _ _ _ (by cases d <;> simp),?_⟩
    cases a <;> simp [lookup,d]
  · refine ⟨_,G.midOne D d i,?_⟩
    cases a <;> simp [lookup,d]

theorem patterns (i j : Bit I) (hn : i ≠ j) (a b : Bool) :
    ∃ r ∈ G.Z D, lookup r i = a ∧ lookup r j = b := by
  have ctrl (c d : Bool) : ∃ r ∈ G.Z D, r.1 = c ∧ r.2.1 = d := by
    by_cases h : c = false ∨ d = false
    · exact ⟨_,G.lowEmpty D _ _ h,rfl,rfl⟩
    simp at h
    refine ⟨(true,true,D),(G.memZ _ _).mpr ⟨.inl rfl,?_⟩,h.1.symm,h.2.symm⟩
    rw [G.score_top,f.full,Q,pairs_zero _ _ f.clique]; simp
  rcases i with i|i <;> rcases j with j|j
  · cases i <;> cases j <;> try contradiction
    · exact ctrl a b
    · obtain ⟨r,hr,ha,hb⟩ := ctrl b a; exact ⟨r,hr,hb,ha⟩
  · exact controlItem G D i a b j
  · obtain ⟨r,hr,ha,hb⟩ := controlItem G D j b a i; exact ⟨r,hr,hb,ha⟩
  · have h : i ≠ j := by simpa using hn
    cases a <;> cases b
    · exact ⟨_,G.lowEmpty D false false (.inl rfl),by simp [lookup]⟩
    · exact ⟨_,G.midOne D false j,by simp [lookup,h]⟩
    · exact ⟨_,G.midOne D false i,by simp [lookup,h.symm]⟩
    · obtain ⟨r,hr,hi,hj⟩ := f.itemTogether i j h
      exact ⟨r,hr,by simp [lookup,hi,hj]⟩

theorem cells : PositiveCells (G.input D) := by
  intro i j hn a b
  obtain ⟨r,hr,hi,hj⟩ := f.patterns i j hn a b
  have hv : (1:ℝ) ≤ ∑ u ∈ G.Z D, cell i j a b u := by
    have he := single_le_sum (f := cell i j a b) (fun u _ => by unfold cell; split <;> simp) hr
    rwa [show cell i j a b r = 1 by simp [cell,hi,hj]] at he
  have hz : cell i j a b z ≤ 1 := by unfold cell; split <;> simp
  have hc : (1:ℝ) < G.C := by exact_mod_cast (show 1 < G.C by have := G.cap; omega)
  rw [G.integrate]
  apply div_pos _ (G.denom_pos D)
  nlinarith
end Frame

theorem gramPositive : PositiveDefinite (G.input D) := by
  intro c a b w hn
  let f := affine c a b w
  let S := ∑ r ∈ G.Z D, (f r)^2
  have hb (r : Row I) (h : r ∈ G.Z D) : f r ^ 2 ≤ S := single_le_sum (f := fun r => (f r)^2)
    (fun _ _ => sq_nonneg _) h
  have h0 := hb _ (G.lowEmpty D false false (.inl rfl))
  have h1 := hb _ (G.lowEmpty D true false (.inr rfl))
  have h2 := hb _ (G.lowEmpty D false true (.inl rfl))
  have h3 (i : I) := hb _ (G.midOne D false i)
  simp [f,affine] at h0 h1 h2 h3
  have hs : 0 < S := by
    by_contra! hs
    apply hn
    have hc : c = 0 := by nlinarith
    have ha : a = 0 := by rw [hc] at h1; nlinarith
    have hb' : b = 0 := by rw [hc] at h2; nlinarith
    refine ⟨hc,ha,hb',fun i => ?_⟩
    have hw := h3 i; rw [hc,hb'] at hw; nlinarith
  have hw (i : I) : (w i)^2 ≤ 4*S := by nlinarith [h3 i,sq_nonneg (2*(c+b)+w i)]
  let n := Fintype.card I
  have hsum : (∑ i, w i)^2 ≤ (n : ℝ)^2 * (4*S) := by
    have t := sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1:ℝ)) w
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,card_univ] at t
    apply t.trans
    have he := sum_le_card_nsmul univ (fun i => (w i)^2) (4*S) (fun i _ => hw i)
    rw [card_univ,nsmul_eq_mul] at he
    exact (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans_eq (by unfold n; ring)
  have hc : (2:ℝ) + 8*(n:ℝ)^2 < G.C := by
    exact_mod_cast G.cap
  rw [G.integrate]
  apply div_pos _ (G.denom_pos D)
  change 0 < (G.C : ℝ) * S - (affine c a b w z)^2
  simp only [affine,z,Bool.false_eq_true,ite_false,add_zero]
  nlinarith only [h0,hsum,mul_lt_mul_of_pos_right hc hs,sq_nonneg (c - ∑ i, w i)]
end Game
end SignedRepair
