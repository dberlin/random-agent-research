module

public import CylinderRank
public import CylinderSyndrome

@[expose] public section
noncomputable section
namespace LeakyCovers.CylinderWeighted
open Finset CylinderMixing CylinderSelection
open FacetErosion (avg ind)
open scoped Classical

/-! Theorem 8, weighted rule. We count pure cuts at each occurrence, so the
scores used to compare columns and cuts are integers. The normalization by
the menu size is for the analysis only. This is a query and error theorem,
not a bit-level implementation of the sorting and linear algebra. -/

variable {A B P I L U Ω : Type*}

section Averages
variable [Fintype A]

private theorem mono {f g : A → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)

private theorem constAvg [Nonempty A] (s : ℝ) : avg (fun _ : A => s) = s := by
  simp only [avg,sum_const,card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by positivity)

private theorem scale (s : ℝ) (f : A → ℝ) : avg (fun x => s * f x) = s * avg f := by
  simp only [avg,← mul_sum,mul_div_assoc]

private theorem scaleR (s : ℝ) (f : A → ℝ) : avg (fun x => f x * s) = avg f * s := by
  simp only [mul_comm _ s,scale]

private theorem plusAvg (f g : A → ℝ) : avg (fun x => f x + g x) = avg f + avg g := by
  simp only [avg,sum_add_distrib,add_div]

private theorem subAvg (f g : A → ℝ) : avg (fun x => f x - g x) = avg f - avg g := by
  simp only [avg,sum_sub_distrib,sub_div]

private theorem swap [Fintype B] (f : A → B → ℝ) :
    avg (fun i => avg (f i)) = avg (fun j => avg (fun i => f i j)) := by
  simp only [avg,div_eq_mul_inv,← sum_mul]
  rw [sum_comm,mul_right_comm]

end Averages

section Columns
variable [Fintype B]

/-- Both labels occur at the specified key in the common answer vector. -/
def mixed (π : B → P) (ans : B → Bool) (y : P) : Bool :=
  decide (∃ j k, π j = y ∧ π k = y ∧ ans j ≠ ans k)

private theorem witnesses {π : B → P} {ans : B → Bool} {y : P}
    (h : mixed π ans y = true) : ∃ j k, π j = y ∧ π k = y ∧ ans j ≠ ans k := by
  simpa only [mixed,decide_eq_true_eq] using h

def cost (π : B → P) (ans : B → Bool) (w : B → ℕ) (y : P) (b : Bool) : ℕ :=
  ∑ j, if π j = y ∧ b ≠ ans j then w j else 0

def vote (π : B → P) (ans : B → Bool) (w : B → ℕ) (y : P) : Bool :=
  decide (cost π ans w y true < cost π ans w y false)

def score (π : B → P) (ans : B → Bool) (w : B → ℕ) (p : P → Bool) : ℕ :=
  ∑ j, if p (π j) ≠ ans j then w j else 0

private theorem group [Fintype P] (π : B → P) (ans : B → Bool) (w : B → ℕ) (p : P → Bool) :
    score π ans w p = ∑ y, cost π ans w y (p y) := by
  unfold score cost
  rw [sum_comm]
  simp [ite_and]

theorem vote_best [Fintype P] (π : B → P) (ans : B → Bool) (w : B → ℕ) (p : P → Bool) :
    score π ans w (vote π ans w) ≤ score π ans w p := by
  rw [group,group]
  apply sum_le_sum; intro y _
  unfold vote
  by_cases h : cost π ans w y true < cost π ans w y false
  · cases p y <;> simp [h,h.le]
  · cases p y <;> simp [h,le_of_not_gt h]

/-- The two comparison tables agree on every pure observation and use
opposite defaults on mixed columns. -/
theorem half_cost [Fintype P] (π : B → P) (ans : B → Bool) (w : B → ℕ) :
    2 * score π ans w (vote π ans w) ≤ ∑ j, if mixed π ans (π j) then w j else 0 := by
  let p (b : Bool) (y : P) := if mixed π ans y then b else decide (∃ k, π k = y ∧ ans k = true)
  rw [two_mul]
  apply (add_le_add (vote_best π ans w (p false)) (vote_best π ans w (p true))).trans
  rw [score,score,← sum_add_distrib]
  apply sum_le_sum; intro j _
  by_cases h : mixed π ans (π j) = true
  · cases ans j <;> simp [p,h]
  have eq : (∃ k, π k = π j ∧ ans k = true) ↔ ans j = true := by
    refine ⟨?_,fun e => ⟨j,rfl,e⟩⟩
    rintro ⟨k,hk,ek⟩
    by_contra e
    exact h (decide_eq_true (show ∃ i l, π i = π j ∧ π l = π j ∧ ans i ≠ ans l from
      ⟨j,k,rfl,hk,by rwa [ek]⟩))
  simp [p,h,eq]

end Columns

variable [Fintype I] [DecidableEq I] [Fintype L] [Fintype U]
  {M : Word I →+ Word L} {S : U → Word L} {D E : Finset I} {η e : ℝ}

section Mixing

/-- Randomly translate an already uniform word. This lets the two shifts
use their entire cuts independently, even when the cuts overlap. -/
private theorem translate (D E : Finset I) (f : Word I → ℝ) :
    avg f = avg (fun z => avg fun x : Block E => avg fun y : Block D =>
      f (z + extend E x + extend D y)) := by
  have shift (x : Block E) (y : Block D) :
      avg (fun z => f (z + extend E x + extend D y)) = avg f := by
    simp only [add_assoc,avg]
    rw [show (∑ z, f (z + (extend E x + extend D y))) = ∑ z, f z from
      Equiv.sum_comp (Equiv.addRight (extend E x + extend D y)) f]
  have inner (x : Block E) :
      avg (fun z => avg fun y => f (z + extend E x + extend D y)) = avg f := by
    rw [swap (fun z y => f (z + extend E x + extend D y))]
    simp only [shift,constAvg]
  rw [swap (fun z x => avg fun y => f (z + extend E x + extend D y))]
  simp only [inner,constAvg]

omit [Fintype I] [Fintype L] in
private theorem onto (hD : Survives M D) :
    Full (M.comp (extend D)) (0 : ZMod 2 →+ Word L) := by
  intro s
  obtain ⟨x,hx,rfl⟩ := hD s
  refine ⟨readBits D x,0,?_⟩
  rw [map_zero,add_zero,AddMonoidHom.comp_apply]
  apply congrArg M; funext i
  by_cases h : i ∈ D <;> simp [extend,readBits,h,hx]

private theorem unchanged (D : Finset I) (z : Word I) (x : Block D) :
    outside D (z + extend D x) = outside D z := by
  funext i; simp [outside,readBits,extend,mem_compl.mp i.property]

/-- Two-sided relative comparison, on the actual indexed query sample.
The tables need not be fixed in advance. The lower side will transfer
hidden mistakes; the upper side will transfer mixed-column disagreements. -/
theorem compare_bad [Nonempty U] (hD : Survives M D) (hE : Survives M E)
    (hn : 0 ≤ η) (small : SmallBias S η) (p : Column D → Bool) (g : Column E → Option Bool) :
    let b := fun z => bad (p (outside D z)) (g (outside E z))
    (1-η) * avg b ≤ avg (fun j : Query M S => b (input j)) ∧
      avg (fun j : Query M S => b (input j)) ≤ (1+η) * avg b := by
  intro b
  let f := fun z x => p (outside D (z + extend E x))
  let r := fun z y => g (outside E (z + extend D y))
  let a := fun z => fairBad (f z) (r z)
  let t := fun z => sample S (M.comp (extend E)) (M.comp (extend D))
    (0 : ZMod 2 →+ Word L) (M z) (fun x y _ => bad (f z x) (r z y))
  have eq (z x y) : b (z + extend E x + extend D y) = bad (f z x) (r z y) := by
    unfold b f r
    rw [unchanged,add_right_comm z (extend E x),unchanged]
  have fair : avg b = avg a := by
    rw [translate D E b]; simp only [eq]; rfl
  have emp : avg (fun j : Query M S => b (input j)) = avg t := by
    rw [← (query_law hD S).2 b,weighted,translate D E]
    simp only [eq,map_add,t,sample,AddMonoidHom.comp_apply,AddMonoidHom.zero_apply,add_zero,constAvg]
  have point (z) : |t z - a z| ≤ η * a z := relative_bad (onto hE) (onto hD) hn small _ _ _
  rw [fair,emp,← scale,← scale]
  constructor
  · apply mono; intro z; linarith only [(abs_le.mp (point z)).1]
  · apply mono; intro z; linarith only [(abs_le.mp (point z)).2]

end Mixing

variable [Fintype Ω]

/-- Observable fraction of mixed columns at an arbitrary word, computed
from the sample alone. -/
def fraction (cuts : Ω → Finset I) (ans : Query M S → Bool) (x : Word I) :=
  avg fun i => ind (mixed (key (cuts i)) ans (outside (cuts i) x) = true)

def weight (cuts : Ω → Finset I) (ans : Query M S → Bool) (j : Query M S) : ℕ :=
  (univ.filter fun i => mixed (key (cuts i)) ans (key (cuts i) j) ≠ true).card

theorem pure_positive (cuts : Ω → Finset I) (ans : Query M S → Bool) (j : Query M S) (i : Ω)
    (pure : mixed (key (cuts i)) ans (key (cuts i) j) ≠ true) : 0 < weight cuts ans j :=
  card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,pure⟩⟩

def candidate (cuts : Ω → Finset I) (ans : Query M S → Bool) (i : Ω) :=
  vote (key (cuts i)) ans (weight cuts ans)

def tally (cuts : Ω → Finset I) (ans : Query M S → Bool) (i : Ω) :=
  score (key (cuts i)) ans (weight cuts ans) (candidate cuts ans i)

variable [Nonempty Ω]

theorem normalized (cuts : Ω → Finset I) (ans : Query M S → Bool) (j : Query M S) :
    (weight cuts ans j : ℝ) / Fintype.card Ω = 1 - fraction cuts ans (input j) := by
  let m := fun i => mixed (key (cuts i)) ans (key (cuts i) j) = true
  rw [← constAvg (A := Ω) 1,fraction,← subAvg,avg,weight,← sum_boole]
  congr 1
  apply sum_congr rfl; intro i _
  change (if ¬ m i then (1:ℝ) else 0) = 1 - ind (m i)
  by_cases h : m i <;> simp [ind,h]

variable [LinearOrder Ω]

def winner (cuts : Ω → Finset I) (ans : Query M S → Bool) := firstBest (tally cuts ans)

theorem optimal (cuts : Ω → Finset I) (ans : Query M S → Bool) :
    let i := winner cuts ans
    (∀ k (p : Column (cuts k) → Bool), tally cuts ans i ≤
      score (key (cuts k)) ans (weight cuts ans) p) ∧
    ∀ k, tally cuts ans k = tally cuts ans i → i ≤ k := by
  intro i
  have best : ∀ k, tally cuts ans i ≤ tally cuts ans k :=
    (mem_filter.mp (min'_mem _ (minimizers (tally cuts ans)))).2
  refine ⟨fun k p => (best k).trans (vote_best _ _ _ p),fun k tie => ?_⟩
  exact min'_le _ _ (mem_filter.mpr ⟨mem_univ _,fun j => tie.le.trans (best j)⟩)

omit [LinearOrder Ω] in
private theorem weighted_sum (cuts : Ω → Finset I) (ans : Query M S → Bool)
    (r : Query M S → Prop) [DecidablePred r] :
    ((∑ j, if r j then weight cuts ans j else 0 : ℕ) : ℝ) /
        Fintype.card Ω / Fintype.card (Query M S) =
      avg (fun j => ind (r j) * (1 - fraction cuts ans (input j))) := by
  rw [Nat.cast_sum,div_eq_mul_inv _ (Fintype.card Ω : ℝ),sum_mul,avg]
  congr 1
  apply sum_congr rfl; intro j _
  rw [← normalized]
  by_cases h : r j <;> simp [ind,h,div_eq_mul_inv]

/-- Empirical error of the winning table, weighted by the observed pure
fraction. No hidden marks enter this comparison. -/
theorem empirical (cuts : Ω → Finset I) (ans : Query M S → Bool) :
    let i := winner cuts ans
    let a := fraction cuts ans
    2 * avg (fun j => ind (candidate cuts ans i (key (cuts i) j) ≠ ans j) * (1 - a (input j))) ≤
      avg (fun j : Query M S => a (input j) * (1 - a (input j))) := by
  intro i a
  let r := fun j => candidate cuts ans i (key (cuts i) j) ≠ ans j
  let m := fun k (j : Query M S) => mixed (key (cuts k)) ans (key (cuts k) j) = true
  have one (k : Ω) : 2 * avg (fun j => ind (r j) * (1 - a (input j))) ≤
      avg (fun j => ind (m k j) * (1 - a (input j))) := by
    have cmp : 2 * tally cuts ans i ≤ ∑ j, if m k j then weight cuts ans j else 0 :=
      (Nat.mul_le_mul_left 2 ((optimal cuts ans).1 k (candidate cuts ans k))).trans
        (half_cost _ _ _)
    have cast := Nat.cast_le (α := ℝ) |>.mpr cmp
    rw [Nat.cast_mul,Nat.cast_ofNat] at cast
    rw [← weighted_sum cuts ans r,← weighted_sum cuts ans (m k),← mul_div_assoc,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right cast (by positivity)) (by positivity)
  have h := (constAvg _).symm.trans_le (mono one)
  rw [swap (fun k j => ind (m k j) * (1 - a (input j)))] at h
  simp only [scaleR] at h
  exact h

omit [LinearOrder Ω] in
private theorem pair (m : Ω → Bool) :
    let a := avg fun i => ind (m i = true)
    avg (fun i => avg fun k => bad (m i) (some (m k))) = 2 * (a * (1-a)) := by
  intro a
  have step (i k : Ω) : bad (m i) (some (m k)) =
      ind (m i = true) * (1 - ind (m k = true)) +
      (1 - ind (m i = true)) * ind (m k = true) := by
    cases m i <;> cases m k <;> norm_num [bad,ind]
  simp only [step,plusAvg,scale,subAvg,constAvg,scaleR]
  unfold a; ring

omit [LinearOrder Ω] [Nonempty Ω] in
private theorem transpose [Fintype A] (f : Ω → Ω → A → ℝ) :
    avg (fun i => avg (fun k => avg (f i k))) =
      avg (fun x => avg (fun i => avg (fun k => f i k x))) := by
  simp only [swap (f _)]
  exact swap (fun i x => avg fun k => f i k x)

variable [Nonempty U]

omit [LinearOrder Ω] in
/-- The ordered-pair disagreement probability is twice a(1-a). Relative
mixing of this disagreement gives a multiplicative bound directly. -/
theorem mixed_moment (cuts : Ω → Finset I) (rank : ∀ i, Survives M (cuts i))
    (hn : 0 ≤ η) (small : SmallBias S η) (ans : Query M S → Bool) :
    let a := fraction cuts ans
    avg (fun j : Query M S => a (input j) * (1-a (input j))) ≤
      (1+η) * avg (fun x => a x * (1-a x)) := by
  intro a
  let m := fun i => mixed (key (cuts i)) ans
  let b := fun i k x => bad (m i (outside (cuts i) x)) (some (m k (outside (cuts k) x)))
  have step (i k) : avg (fun j : Query M S => b i k (input j)) ≤ (1+η) * avg (b i k) :=
    (compare_bad (rank i) (rank k) hn small (m i) (fun y => some (m k y))).2
  have eq (x) : avg (fun i => avg (fun k => b i k x)) = 2 * (a x * (1-a x)) :=
    pair (fun i => m i (outside (cuts i) x))
  have h := mono fun i => mono (step i)
  simp only [scale] at h
  rw [transpose (fun i k (j : Query M S) => b i k (input j)),transpose b] at h
  simp only [eq,scale] at h
  linarith only [h]

omit [Nonempty Ω] [LinearOrder Ω] [Nonempty U] in
private theorem mixed_missing (cuts : Ω → Finset I) (F : Word I → Bool)
    (g : ∀ i, Column (cuts i) → Option Bool) (v : ∀ i, Valid F (cuts i) (g i)) (x : Word I) :
    fraction cuts (fun j : Query M S => F (input j)) x ≤
      avg (fun i => ind (g i (outside (cuts i) x) = none)) := by
  apply mono; intro i
  let ans := fun j : Query M S => F (input j)
  change ind (mixed (key (cuts i)) ans (outside (cuts i) x) = true) ≤ _
  by_cases h : mixed (key (cuts i)) ans (outside (cuts i) x) = true
  · obtain ⟨j,k,hj,hk,diff⟩ := witnesses h
    have unmarked : g i (outside (cuts i) x) = none := by
      cases hg : g i (outside (cuts i) x) with
      | none => rfl
      | some b =>
        have one (t : Query M S) (ht : key (cuts i) t = outside (cuts i) x) : ans t = b :=
          v i (input t) b ((congrArg (g i) ht).trans hg)
        exact (diff ((one j hj).trans (one k hk).symm)).elim
    simp [h,unmarked]
  · unfold ind; split_ifs <;> norm_num

private theorem pointwise {a u : ℝ} (ha : a ≤ u) (hu : 0 ≤ u) (r : Prop) :
    let b := u + ind r * (1-u)
    7 * ind r + 4 * (a * (1-a)) ≤ 8 * b ∧
    b ≤ u + ind r * (1-a) ∧ a * (1-a) ≤ u := by
  have h : a * (1-a) ≤ u := by nlinarith only [ha,sq_nonneg a]
  by_cases hr : r
  · simp only [ind,ite_eq_left hr,one_mul]
    exact ⟨by nlinarith only [sq_nonneg (2*a-1)],by linarith only [ha],h⟩
  · simp only [ind,ite_eq_right hr,zero_mul,add_zero]
    exact ⟨by linarith only [h,hu],le_rfl,h⟩

/-- The lower side of the two-cut comparison is applied against every
hidden certificate. Its bad mass is exactly U + R(1-U), where U is the
uncertified fraction and R is the error indicator of the selected table. -/
theorem survivors (cuts : Ω → Finset I) (rank : ∀ i, Survives M (cuts i))
    (hn : 0 ≤ η) (hlt : η < 1) (small : SmallBias S η)
    (F : Word I → Bool) (g : ∀ i, Column (cuts i) → Option Bool)
    (v : ∀ i, Valid F (cuts i) (g i)) :
    let ans := fun j : Query M S => F (input j)
    let i := winner cuts ans
    loss F (cuts i) (candidate cuts ans i) ≤
      8 / 7 * (1+η) * avg (fun k => missing (cuts k) (g k)) / (1-η) := by
  intro ans i
  let p := candidate cuts ans i
  let a := fraction cuts ans
  let r := fun x => p (outside (cuts i) x) ≠ F x
  let u := fun x => avg fun k => ind (g k (outside (cuts k) x) = none)
  let b := fun x => u x + ind (r x) * (1-u x)
  let t := fun x => a x * (1-a x)
  let d := fun k x => bad (p (outside (cuts i) x)) (g k (outside (cuts k) x))
  have eq (x) : avg (fun k => d k x) = b x := by
    have one (k) : d k x = ind (g k (outside (cuts k) x) = none) +
        ind (r x) * (1-ind (g k (outside (cuts k) x) = none)) := by
      unfold d r
      cases h : g k (outside (cuts k) x) with
      | none => simp [bad,ind]
      | some y => simp [bad,v k x y h,ind,ne_comm]
    simp only [one,plusAvg,scale,subAvg,constAvg]; rfl
  have mix : (1-η) * avg b ≤ avg (fun j : Query M S => b (input j)) := by
    have cmp (k) : (1-η) * avg (d k) ≤ avg (fun j : Query M S => d k (input j)) :=
      (compare_bad (rank i) (rank k) hn small p (g k)).1
    have h := mono cmp
    rw [scale,swap d,swap (fun k (j : Query M S) => d k (input j))] at h
    simpa only [eq] using h
  have mass : avg u = avg (fun k => missing (cuts k) (g k)) :=
    swap (fun x k => ind (g k (outside (cuts k) x) = none))
  have sample_mass : avg (fun j : Query M S => u (input j)) = avg u := by
    rw [mass,swap (fun (j : Query M S) k => ind (g k (outside (cuts k) (input j)) = none))]
    congr 1; funext k
    exact (empirical_columns (rank k) S (fun y => ind (g k y = none))).trans
      (uniform_exterior _ (fun y => ind (g k y = none))).symm
  have nn (x) : 0 ≤ u x := by
    apply div_nonneg _ (by positivity)
    apply sum_nonneg; intro k _
    unfold ind; split <;> norm_num
  have pt (x) := pointwise (mixed_missing (M := M) (S := S) cuts F g v x) (nn x) (r x)
  have fair : 7 * loss F (cuts i) p + 4 * avg t ≤ 8 * avg b := by
    rw [loss,← scale,← scale,← plusAvg,← scale]
    exact mono fun x => (pt x).1
  have upper : avg (fun j : Query M S => b (input j)) ≤ avg u +
      avg (fun j : Query M S => ind (r (input j)) * (1-a (input j))) := by
    rw [← sample_mass,← plusAvg]
    exact mono fun j => (pt (input j)).2.1
  have moment : avg t ≤ avg u := mono fun x => (pt x).2.2
  have twice : 2 * avg (fun j : Query M S => ind (r (input j)) * (1-a (input j))) ≤
      (1+η) * avg t := (empirical cuts ans).trans (mixed_moment cuts rank hn small ans)
  rw [← mass,le_div_iff₀ (sub_pos.mpr hlt)]
  change loss F (cuts i) p * _ ≤ _
  linarith only [mul_le_mul_of_nonneg_left fair (sub_nonneg.mpr hlt.le),mix,upper,twice,
    mul_le_mul_of_nonneg_left moment hn]

/-- The original menu may contain repetitions. We condition only on the
surviving occurrence indices, not on distinct cuts or the hidden marks. -/
theorem selected (cuts : Ω → Finset I) (R : Finset Ω) [Nonempty ↥R]
    (rank : ∀ i ∈ R, Survives M (cuts i))
    (kept : (1-η) * Fintype.card Ω ≤ (R.card:ℝ))
    (hn : 0 ≤ η) (hlt : η < 1) (small : SmallBias S η)
    (F : Word I → Bool) (g : ∀ i, Column (cuts i) → Option Bool)
    (v : ∀ i ∈ R, Valid F (cuts i) (g i))
    (budget : avg (fun i => missing (cuts i) (g i)) ≤ e) :
    let ans := fun j : Query M S => F (input j)
    let menu := fun i : ↥R => cuts i.val
    let i := winner menu ans
    loss F (menu i) (candidate menu ans i) ≤ 8 / 7 * (1+η) * e / (1-η)^2 := by
  intro ans menu i
  let u (k : Ω) := missing (cuts k) (g k)
  have nn (k : Ω) : 0 ≤ u k := by
    apply div_nonneg _ (by positivity)
    apply sum_nonneg; intro x _
    unfold ind; split <;> norm_num
  have he : 0 ≤ e := (show 0 ≤ avg u from
    div_nonneg (sum_nonneg fun k _ => nn k) (by positivity)).trans budget
  have total : ∑ k ∈ R, u k ≤ e * Fintype.card Ω :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ R) (fun k _ _ => nn k)).trans
      ((div_le_iff₀ (by positivity)).mp budget)
  have pos := sub_pos.mpr hlt
  have rpos : (0 : ℝ) < R.card := by rw [← Fintype.card_coe]; positivity
  have paid : avg (fun k : ↥R => u k.val) ≤ e / (1-η) := by
    rw [avg,sum_coe_sort,Fintype.card_coe,div_le_div_iff₀ rpos pos]
    apply (mul_le_mul_of_nonneg_right total pos.le).trans
    rw [mul_assoc,mul_comm (Fintype.card Ω : ℝ)]
    exact mul_le_mul_of_nonneg_left kept he
  apply (survivors menu (fun k => rank k.val k.property) hn hlt small F
    (fun k => g k.val) (fun k => v k.val k.property)).trans
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left paid
    (by positivity : (0:ℝ) ≤ 8 / 7 * (1+η))) pos.le).trans_eq
  rw [← mul_div_assoc,← div_mul_eq_div_div,sq]

open CylinderSyndrome (words tolerance)

/-- Instantiate both rank selection and the finite-field syndrome list,
including q ≤ s. The query count has no dependence on the menu size. -/
theorem constructed_selection [LinearOrder I] {q s : ℕ}
    (cuts : Ω → Finset I) (size : ∀ i, (cuts i).card = q) (hs : 0 < s)
    (F : Word I → Bool) (g : ∀ i, Column (cuts i) → Option Bool)
    (valid : ∀ i, Valid F (cuts i) (g i))
    (budget : avg (fun i => missing (cuts i) (g i)) ≤ e) :
    let p := CylinderRank.build cuts (q-s)
    let _ : Nonempty ↥p.2 := (CylinderRank.rank_menu cuts size s).1
    let ans := fun j : Query p.1 (words (q-s) s) => F (input j)
    let menu := fun i : ↥p.2 => cuts i.val
    let i := winner menu ans
    Fintype.card (Query p.1 (words (q-s) s)) ≤ CylinderSyndrome.budget (Fintype.card I) q s ∧
      loss F (menu i) (candidate menu ans i) ≤ 8 / 7 * (1+tolerance s) * e / (1-tolerance s)^2 := by
  intro p ne ans menu i
  have := CylinderSyndrome.seed_nonempty (q-s) s
  have rank : ∀ j ∈ p.2, Survives p.1 (cuts j) := (CylinderRank.rank_menu cuts size s).2.1
  constructor
  · obtain ⟨j⟩ := ne
    have hq := (size j.val).symm.trans_le (card_le_univ _)
    rw [query_count (rank j.val j.property) _ (by rw [Fintype.card_fin]; omega),
      Fintype.card_fin,mul_comm]
    exact CylinderSyndrome.query_cost s hq
  · have kept : (1-tolerance s) * Fintype.card Ω ≤ (p.2.card : ℝ) := by
      rw [tolerance,one_div]
      exact (CylinderRank.rank_menu cuts size s).2.2
    exact selected cuts p.2 rank kept (CylinderSyndrome.tolerance_pos s).le
      (CylinderSyndrome.tolerance_lt hs) (CylinderSyndrome.words_small (q-s) s)
      F g (fun k _ => valid k) budget

#check constructed_selection
#print axioms constructed_selection
#check selected
#print axioms selected
#check survivors
#print axioms survivors
#check empirical
#print axioms empirical
#check mixed_moment
#print axioms mixed_moment
#check compare_bad
#print axioms compare_bad
#check half_cost
#print axioms half_cost
#check optimal
#print axioms optimal
#check normalized
#print axioms normalized
#check pure_positive
#print axioms pure_positive
end LeakyCovers.CylinderWeighted
