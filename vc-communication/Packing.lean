module

public import Transfer
public import Mathlib.Combinatorics.SetFamily.Shatter

@[expose] public section

namespace VC
open Finset Real
noncomputable section
variable {X Y : Type} [DecidableEq Y]

/-- Only row VC dimension is used. -/
def RowVC (Q : Test X Y) (d : ℕ) := ∀ A : Finset X, (A.image Q).vcDim ≤ d

private def near (B : Finset Y) (ε : ℝ) (r s : Finset Y) :=
  ∀ W : Finset Y, W ⊆ B → (W ⊆ r \ s ∨ W ⊆ s \ r) → (W.card : ℝ) ≤ B.card * ε

private def separated (U : Finset (Finset Y)) (B : Finset Y) (ε : ℝ) :=
  ∀ r ∈ U, ∀ s ∈ U, r ≠ s → ¬ near B ε r s

private def clashes (U : Finset (Finset Y)) (W : Finset Y) :=
  (U ×ˢ U).filter fun p => p.1 ≠ p.2 ∧ W ∩ p.1 = W ∩ p.2

private theorem clash_step {U : Finset (Finset Y)} {B : Finset Y} {ε : ℝ}
    (h : separated U B ε) (hb : B.Nonempty) (W : Finset Y) :
    ∃ y ∈ B, ((clashes U (insert y W)).card : ℝ) ≤ (clashes U W).card * (1-ε) := by
  classical
  let eq := fun (p : Finset Y × Finset Y) y => (y ∈ p.1 ↔ y ∈ p.2)
  have one (p) (hp : p ∈ clashes U W) :
      (((B.filter (eq p)).card) : ℝ) ≤ B.card * (1-ε) := by
    obtain ⟨hm,ne,_⟩ := mem_filter.mp hp
    obtain ⟨hr,hs⟩ := mem_product.mp hm
    have far := h p.1 hr p.2 hs ne
    unfold near at far
    push Not at far
    obtain ⟨V,hv,hd,hl⟩ := far
    have dis : Disjoint (B.filter (eq p)) V := by
      refine disjoint_left.mpr fun y hy hy' => ?_
      have he : y ∈ p.1 ↔ y ∈ p.2 := (mem_filter.mp hy).2
      rcases hd with hh|hh
      · exact (mem_sdiff.mp (hh hy')).2 (he.mp (mem_sdiff.mp (hh hy')).1)
      · exact (mem_sdiff.mp (hh hy')).2 (he.mpr (mem_sdiff.mp (hh hy')).1)
    have card := card_le_card (union_subset (filter_subset (eq p) B) hv)
    rw [card_union_of_disjoint dis] at card
    have hc : ((B.filter (eq p)).card : ℝ) + V.card ≤ B.card := by exact_mod_cast card
    linarith
  have changeCard (y : Y) : clashes U (insert y W) ⊆ (clashes U W).filter (fun p => eq p y) := by
    intro p hp
    obtain ⟨hm,ne,e⟩ := mem_filter.mp hp
    have he (z : Y) (hz : z ∈ insert y W) : z ∈ p.1 ↔ z ∈ p.2 := by
      simpa only [mem_inter,hz,true_and] using (show z ∈ insert y W ∩ p.1 ↔ z ∈ insert y W ∩ p.2 by rw [e])
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hm,ne,?_⟩, he y (mem_insert_self ..)⟩
    ext z; by_cases hz : z ∈ W
    · simpa only [mem_inter,hz,true_and] using he z (mem_insert_of_mem hz)
    · simp [hz]
  by_contra! bad
  have lt := sum_lt_sum_of_nonempty hb bad
  have le : (∑ y ∈ B, ((clashes U (insert y W)).card : ℝ)) ≤
      ∑ y ∈ B, ∑ p ∈ clashes U W, if eq p y then (1:ℝ) else 0 := by
    refine sum_le_sum fun y _ => ?_
    rw [sum_boole]; exact_mod_cast card_le_card (changeCard y)
  rw [sum_comm] at le
  have upper : (∑ p ∈ clashes U W, ∑ y ∈ B, if eq p y then (1:ℝ) else 0) ≤
      ∑ _ ∈ clashes U W, (B.card : ℝ) * (1-ε) := by
    refine sum_le_sum fun p hp => ?_
    rw [sum_boole]
    exact one p hp
  have fin := (lt.trans_le le).trans_le upper
  simp only [sum_const,nsmul_eq_mul] at fin
  linarith

private theorem sample {U : Finset (Finset Y)} {B : Finset Y} {ε : ℝ}
    (h : separated U B ε) (hb : B.Nonempty) (he : ε ≤ 1) (m : ℕ) :
    ∃ W : Finset Y, W.card ≤ m ∧ ((clashes U W).card : ℝ) ≤ (U.card : ℝ)^2 * (1-ε)^m := by
  induction m with
  | zero =>
    refine ⟨∅, by simp, ?_⟩
    have hc := card_le_card (show clashes U ∅ ⊆ U ×ˢ U from filter_subset _ _)
    rw [card_product] at hc
    rw [pow_zero,mul_one,sq]; exact_mod_cast hc
  | succ m ih =>
    obtain ⟨W,hw,hl⟩ := ih
    obtain ⟨y,_,hy⟩ := clash_step h hb W
    refine ⟨insert y W, (card_insert_le ..).trans (Nat.succ_le_succ hw), hy.trans ?_⟩
    rw [pow_succ (1-ε) m, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr he)

private theorem trace_bound {U : Finset (Finset Y)} {W : Finset Y} {d : ℕ} {t : ℝ}
    (hv : U.vcDim ≤ d) (h : (clashes U W).card = 0) (ht : 0 < t) (ht' : t ≤ 1) :
    (U.card : ℝ) * t^d ≤ (1+t)^W.card := by
  let T := U.image (fun r => W ∩ r)
  have size : T.card = U.card := by
    apply card_image_of_injOn
    intro r hr s hs e
    by_contra ne
    have p : (r,s) ∈ clashes U W := mem_filter.mpr ⟨mem_product.mpr ⟨hr,hs⟩,ne,e⟩
    exact (card_pos.mpr ⟨_,p⟩).ne' h
  have traces (z) (hz : z ∈ T.shatterer) : z ⊆ W ∧ z.card ≤ d := by
    have sh := mem_shatterer.mp hz
    obtain ⟨r,hr,sub⟩ := sh.exists_superset
    obtain ⟨r,_,rfl⟩ := mem_image.mp hr
    have zw : z ⊆ W := sub.trans inter_subset_left
    have hu : U.Shatters z := by
      intro s hs
      obtain ⟨a,ha,e⟩ := sh hs
      obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
      rw [← inter_assoc, inter_eq_left.mpr zw] at e
      exact ⟨u,hu,e⟩
    exact ⟨zw,hu.card_le_vcDim.trans hv⟩
  calc
    _ ≤ (T.shatterer.card : ℝ) * t^d := by
      rw [← size]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card_shatterer T) (by positivity)
    _ = ∑ _z ∈ T.shatterer, t^d := by simp
    _ ≤ ∑ z ∈ T.shatterer, t^z.card := sum_le_sum fun z hz => pow_le_pow_of_le_one ht.le ht' (traces z hz).2
    _ ≤ ∑ z ∈ W.powerset, t^z.card := sum_le_sum_of_subset_of_nonneg
      (fun z hz => mem_powerset.mpr (traces z hz).1) (fun _ _ _ => by positivity)
    _ = _ := by simpa using (prod_one_add (f := fun _ => t) W).symm

private theorem scale_choice {t M : ℝ} (ht : 0 < t) (ht' : t ≤ 1/8) (hm : 1 ≤ M) :
    ∃ m : ℕ, M^2 * (1-8*t)^m < 1 ∧ (1+t)^m ≤ 2 * √M := by
  have h0 : 0 < M := by linarith
  have a : (1+t)^2 ≤ 1+3*t := by nlinarith
  have b : (1+3*t)^2 ≤ 1+8*t := by nlinarith
  have c : (1+t)^4 ≤ 1+8*t := by
    rw [show 4 = 2*2 by decide, pow_mul]; exact (pow_le_pow_left₀ (by positivity) a 2).trans b
  have e : (1+t)^4 * (1-8*t) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right c (by linarith : 0 ≤ 1-8*t)).trans ?_
    nlinarith [sq_nonneg t]
  have existsM := pow_unbounded_of_one_lt (√M) (by linarith : 1 < 1+t)
  let m := Nat.find existsM
  have high : √M < (1+t)^m := Nat.find_spec existsM
  have pos : 0 < m := by
    by_contra! zero
    rw [Nat.eq_zero_of_le_zero zero, pow_zero] at high
    nlinarith [sq_sqrt h0.le, sqrt_nonneg M]
  have low : (1+t)^(m-1) ≤ √M := le_of_not_gt (Nat.find_min existsM (show m-1<m by omega))
  refine ⟨m, ?_, ?_⟩
  · have lt : M^2 < ((1+t)^4)^m := by
      have p := pow_lt_pow_left₀ high (sqrt_nonneg _) (by decide : (4:ℕ) ≠ 0)
      rw [← pow_mul, mul_comm m, pow_mul, show (√M)^4 = M^2 by rw [show 4=2*2 by decide,pow_mul,sq_sqrt h0.le]] at p
      exact p
    by_cases he : 1-8*t = 0
    · rw [he,zero_pow pos.ne',mul_zero]; norm_num
    have he' : 0 < 1-8*t := lt_of_le_of_ne (by linarith) (Ne.symm he)
    refine (mul_lt_mul_of_pos_right lt (by positivity : 0 < (1-8*t)^m)).trans_le ?_
    rw [← mul_pow]; exact pow_le_one₀ (by positivity) e
  · calc
      _ = (1+t)^(m-1) * (1+t) := by rw [← pow_succ, Nat.sub_add_cancel pos]
      _ ≤ √M * 2 := mul_le_mul low (by linarith) (by positivity) (by positivity)
      _ = _ := mul_comm _ _

private theorem packing {U : Finset (Finset Y)} {B : Finset Y} {ε : ℝ} {d : ℕ}
    (hv : U.vcDim ≤ d) (hd : 1 ≤ d) (h : separated U B ε) (hb : B.Nonempty)
    (he : 0 < ε) (he' : ε ≤ 1) : (U.card : ℝ) ≤ (16/ε)^(2*d) := by
  by_cases z : U.card = 0
  · rw [z,Nat.cast_zero]; positivity
  have hm : (1:ℝ) ≤ U.card := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr z
  obtain ⟨m,hm',ht⟩ := scale_choice (by positivity : 0 < ε/8) (by linarith) hm
  rw [show (8:ℝ)*(ε/8) = ε by ring] at hm'
  obtain ⟨W,hw,hc⟩ := sample h hb he' m
  have hz : (clashes U W).card = 0 := by
    have lt : (clashes U W).card < 1 := by exact_mod_cast hc.trans_lt hm'
    omega
  have low := (trace_bound hv hz (by positivity : 0 < ε/8) (by linarith)).trans
    ((pow_le_pow_right₀ (by linarith : 1 ≤ 1+ε/8) hw).trans ht)
  have pos : 0 < (U.card : ℝ) := by linarith
  have small : √(U.card : ℝ) * (ε/8)^d ≤ 2 := by
    apply le_of_mul_le_mul_right _ (sqrt_pos_of_pos pos)
    rw [mul_right_comm,← sq,sq_sqrt pos.le]; exact low
  have root : √(U.card : ℝ) ≤ (16/ε)^d := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (ε/8)^d)
    rw [← mul_pow, show 16/ε * (ε/8) = 2 by field_simp; ring]
    exact small.trans (by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hd)
  rw [mul_comm 2 d, pow_mul]
  exact (sqrt_le_iff.mp root).2

private theorem maximal (S : Finset (Finset Y)) (B : Finset Y) (ε : ℝ) (he : 0 < ε) :
    ∃ U ⊆ S, separated U B ε ∧ ∀ r ∈ S, ∃ s ∈ U, near B ε r s := by
  classical
  let F := S.powerset.filter fun U => separated U B ε
  have empty : (∅ : Finset (Finset Y)) ∈ F :=
    mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [separated]⟩
  obtain ⟨U,hu,hm⟩ := exists_max_image F card ⟨_,empty⟩
  obtain ⟨us,sep⟩ := mem_filter.mp hu
  have sub := mem_powerset.mp us
  refine ⟨U,sub,sep,?_⟩
  intro r hr
  by_contra! bad
  have out : r ∉ U := by
    intro hin
    apply bad r hin
    intro W _ hh
    have hw : W = ∅ := by simpa using hh
    rw [hw]; simp; positivity
  have bigger : insert r U ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hr sub),?_⟩
    intro a ha b hb ne
    rcases mem_insert.mp ha with rfl|hua <;> rcases mem_insert.mp hb with rfl|hub
    · exact (ne rfl).elim
    · exact bad _ hub
    · intro near'
      exact bad _ hua (fun W hw h => near' W hw h.symm)
    · exact sep a hua b hub ne
  have h := hm _ bigger
  rw [card_insert_of_notMem out] at h
  omega

/-- A VC bound supplies nets for every rectangle, also on the column clones. -/
theorem nets_of_vc {Q : Test X Y} {d : ℕ} (hv : RowVC Q d) (hd : 1 ≤ d) :
    Nets Q ((256:ℝ)^(2*d)) ((8*d : ℕ) : ℝ) := by
  classical
  intro A B j
  let u := (2:ℝ)^j
  let ε := 1 / ((2:ℝ)^(j+1))^(4:ℝ)
  have hu : 1 ≤ u := one_le_pow₀ (by norm_num)
  have he : 0 < ε := by unfold ε; positivity
  have he' : ε ≤ 1 := by
    unfold ε
    exact one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
      (Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by norm_num)) |>.trans (by norm_num)
  obtain ⟨U,hsub,hs,hcover⟩ := maximal (A.image Q) B ε he
  choose! p hp hp' using hcover
  refine ⟨p, fun r hr => hsub (hp r hr), ?_, ?_⟩
  · have sub : (A.image Q).image p ⊆ U := by
      intro s h; obtain ⟨r,hr,rfl⟩ := mem_image.mp h; exact hp r hr
    refine (Nat.cast_le.mpr (card_le_card sub)).trans ?_
    by_cases hb : B.Nonempty
    · refine (packing ((vcDim_mono hsub).trans (hv A)) hd hs hb he he').trans_eq ?_
      rw [Real.rpow_natCast]
      have e : 16/ε = 256*u^4 := by
        unfold ε u
        rw [div_div_eq_mul_div,div_one,show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast,pow_succ]
        ring
      rw [e,mul_pow,← pow_mul,show 4*(2*d) = 8*d by omega]
    · have le : U.card ≤ 1 := by
        apply card_le_one.mpr
        intro a ha b hb'
        by_contra ne
        apply hs a ha b hb' ne
        intro W hw _
        rw [not_nonempty_iff_eq_empty.mp hb] at hw ⊢
        simp [subset_empty.mp hw]
      refine (show (U.card : ℝ) ≤ 1 by exact_mod_cast le).trans ?_
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (Real.one_le_rpow hu (by positivity))
  · intro r hr W hw hl
    simpa only [ε,mul_one_div] using hp' r hr W hw hl
end
end VC
