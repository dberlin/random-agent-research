module

public import FacetErosion
public import Mathlib.Data.ZMod.Basic

@[expose] public section
noncomputable section
namespace LeakyCovers.CylinderMixing
open Finset FacetErosion
open scoped Classical

/-! Conditional on the common exterior, the two private blocks are X and Y,
and T is the overlap. The syndrome is c + H x + J y + K t. Full rank is
required of (H,K) and (J,K), not of either private block by itself. -/

variable {L X Y T U C : Type*}

private theorem scale {A : Type*} [Fintype A] (s : ℝ) (f : A → ℝ) :
    avg (fun x => s * f x) = s * avg f := by simp only [avg,← mul_sum,mul_div_assoc]

private theorem scaleR {A : Type*} [Fintype A] (s : ℝ) (f : A → ℝ) :
    avg (fun x => f x * s) = avg f * s := by simp only [mul_comm _ s,scale]

private theorem constAvg {A : Type*} [Fintype A] [Nonempty A] (s : ℝ) :
    avg (fun _ : A => s) = s := by
  simp only [avg,sum_const,card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by positivity)

private theorem sumAvg {A B : Type*} [Fintype A] (s : Finset B) (f : A → B → ℝ) :
    avg (fun x => ∑ b ∈ s, f x b) = ∑ b ∈ s, avg fun x => f x b := by
  simp only [avg,div_eq_mul_inv,← sum_mul]; rw [sum_comm]

private theorem subAvg {A : Type*} [Fintype A] (f g : A → ℝ) :
    avg (fun x => f x - g x) = avg f - avg g := by simp only [avg,sum_sub_distrib,sub_div]

private theorem mono {A : Type*} [Fintype A] {f g : A → ℝ} (h : ∀ x, f x ≤ g x) :
    avg f ≤ avg g := div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)

private theorem absAvg {A : Type*} [Fintype A] (f : A → ℝ) :
    |avg f| ≤ avg (fun x => |f x|) := by
  rw [avg,avg,abs_div,show |(Fintype.card A : ℝ)| = Fintype.card A by simp]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)

abbrev Word (L : Type*) := L → ZMod 2

private theorem binary (x : ZMod 2) : x = 0 ∨ x = 1 := by
  exact (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) x

private theorem cancel (x y : Word L) : x + y = 0 ↔ x = y := by
  have h : y + y = 0 := funext fun i => (show ∀ a : ZMod 2, a + a = 0 by decide) (y i)
  rw [← h,add_left_inj]

variable [Fintype L]

def parity (a s : Word L) : ℝ := ∏ i, if a i = 0 ∨ s i = 0 then (1:ℝ) else -1

private theorem symm (a b : Word L) : parity a b = parity b a := by
  simp only [parity,or_comm]

private theorem add (a x y : Word L) : parity a (x+y) = parity a x * parity a y := by
  rw [parity,parity,parity,← prod_mul_distrib]
  apply prod_congr rfl; intro i _
  rw [Pi.add_apply]
  rcases binary (a i) with h|h <;> rcases binary (x i) with u|u <;>
    rcases binary (y i) with v|v <;> norm_num [h,u,v,show (1:ZMod 2)+1=0 by decide]

private theorem addL (a b x : Word L) : parity (a+b) x = parity a x * parity b x := by
  rw [symm,add,symm x a,symm x b]

private theorem trivialParity (s : Word L) : parity 0 s = 1 := by simp [parity]

private theorem absParity (a s : Word L) : |parity a s| = 1 := by
  have h := addL a a s
  rw [(cancel a a).mpr rfl,trivialParity] at h
  have h' := abs_nonneg (parity a s)
  nlinarith [sq_abs (parity a s)]

private theorem separates {a : Word L} (ha : a ≠ 0) : ∃ s, parity a s ≠ 1 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
  change a i ≠ 0 at hi
  refine ⟨Pi.single i 1, ?_⟩
  rw [parity,prod_eq_single i]
  · norm_num [hi]
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · simp

variable [AddCommGroup X] [AddCommGroup Y] [AddCommGroup T]

/-- Surjectivity on this cut, including the shared erased coordinates. -/
def Full (H : X →+ Word L) (K : T →+ Word L) := ∀ s, ∃ x t, H x + K t = s

private def live (K : T →+ Word L) : Finset (Word L) :=
  univ.filter fun a => ∀ t, parity a (K t) = 1

private theorem live_zero (K : T →+ Word L) : (0 : Word L) ∈ live K := by
  simp [live,trivialParity]

private theorem live_iff (K : T →+ Word L) (a : Word L) :
    a ∈ live K ↔ ∀ t, parity a (K t) = 1 := by simp [live]

variable [Fintype X] [Fintype Y] [Fintype U]

private theorem vanishes (H : X →+ Word L) (a : Word L) (z : X) (hz : parity a (H z) ≠ 1) :
    avg (fun x => parity a (H x)) = 0 := by
  have e : avg (fun x => parity a (H (x+z))) = avg (fun x => parity a (H x)) :=
    congrArg (· / (Fintype.card X : ℝ)) (Equiv.sum_comp (Equiv.addRight z) (fun x => parity a (H x)))
  simp only [map_add,add,scaleR] at e
  exact (mul_eq_zero.mp (show avg (fun x => parity a (H x)) * (parity a (H z) - 1) = 0 by
    rw [mul_sub,mul_one,e,sub_self])).resolve_right (sub_ne_zero.mpr hz)

private theorem orthogonal {H : X →+ Word L} {K : T →+ Word L} (rank : Full H K)
    {a b : Word L} (ha : a ∈ live K) (hb : b ∈ live K) :
    avg (fun x => parity a (H x) * parity b (H x)) = if a = b then 1 else 0 := by
  simp only [← addL]
  split_ifs with h
  · rw [(cancel a b).mpr h]; simp only [trivialParity,constAvg]
  obtain ⟨s,hs⟩ := separates (mt (cancel a b).mp h)
  obtain ⟨z,t,rfl⟩ := rank s
  rw [add,addL a b (K t),(mem_filter.mp ha).2 t,(mem_filter.mp hb).2 t,mul_one,mul_one] at hs
  exact vanishes H _ z hs

/-- Fourier coefficients of the syndrome multiset, retaining repetitions. -/
def bias (S : U → Word L) (a : Word L) := avg fun u => parity a (S u)

def SmallBias (S : U → Word L) (η : ℝ) := ∀ a, a ≠ 0 → |bias S a| ≤ η

/-- Fiber-sampling density relative to the fair law. -/
def density (S : U → Word L) (s : Word L) :=
  (Fintype.card (Word L) : ℝ) * avg (fun u => ind (s = S u))

private theorem delta (x y : Word L) :
    (Fintype.card (Word L) : ℝ) * ind (x = y) = ∑ a, parity a y * parity a x := by
  simp only [← add]
  by_cases h : x = y
  · subst x; rw [(cancel y y).mpr rfl]
    simp [ind,parity]
  obtain ⟨z,hz⟩ := separates (mt (cancel y x).mp (Ne.symm h))
  have e := vanishes (AddMonoidHom.id (Word L)) (y+x) z hz
  change avg (fun a => parity (y+x) a) = 0 at e
  rw [avg,div_eq_zero_iff] at e
  rw [show ind (x = y) = 0 by simp [ind,h],mul_zero]
  exact (e.resolve_right (by positivity)).symm.trans (sum_congr rfl fun a _ => symm _ a)

private theorem expand (S : U → Word L) (s : Word L) :
    density S s = ∑ a, bias S a * parity a s := by
  simp only [density,← scale,delta,sumAvg,scaleR,bias]

private def coeff (H : X →+ Word L) (f : X → ℝ) (a : Word L) :=
  avg fun x => f x * parity a (H x)

def variance {A : Type*} [Fintype A] (f : A → ℝ) := avg (fun x => f x ^ 2) - avg f ^ 2

/-- Bessel on the surviving frequencies. This uses full rank only after
filtering by the shared block, so it also works when the two cuts coincide. -/
private theorem energy {H : X →+ Word L} {K : T →+ Word L} (rank : Full H K) (f : X → ℝ) :
    ∑ a ∈ (live K).erase 0, coeff H f a ^ 2 ≤ variance f := by
  let p (x : X) := ∑ a ∈ live K, coeff H f a * parity a (H x)
  have proj (b : Word L) (hb : b ∈ live K) : coeff H p b = coeff H f b := by
    unfold coeff
    change avg (fun x => p x * parity b (H x)) = coeff H f b
    simp only [p,sum_mul,mul_assoc,sumAvg,scale]
    rw [sum_congr rfl (g := fun a => if b = a then coeff H f a else 0) (fun a ha => by
      rw [orthogonal rank ha hb]; by_cases h : a = b
      · simp [h]
      · simp [h,Ne.symm h])]
    simp [hb]
  have inner (g : X → ℝ) : avg (fun x => g x * p x) =
      ∑ a ∈ live K, coeff H f a * coeff H g a := by
    have step (x : X) : g x * p x = ∑ a ∈ live K, coeff H f a * (g x * parity a (H x)) := by
      simp only [p,mul_sum]; exact sum_congr rfl fun _ _ => mul_left_comm ..
    simp only [step,sumAvg,scale,coeff]
  have pp : avg (fun x => p x * p x) = ∑ a ∈ live K, coeff H f a ^ 2 := by
    rw [inner]; exact sum_congr rfl fun a ha => by rw [proj a ha,sq]
  have fp := inner f
  simp only [← sq] at fp
  have e : avg (fun x => f x * p x - p x * p x - (f x ^ 2 - f x * p x)) ≤ 0 := by
    apply (mono fun x => ?_).trans_eq (constAvg 0)
    nlinarith only [sq_nonneg (f x - p x)]
  simp only [subAvg,pp,fp] at e
  have total := add_sum_erase (live K) (fun a => coeff H f a ^ 2) (live_zero K)
  have zero : coeff H f 0 = avg f := by simp [coeff,trivialParity]
  rw [zero] at total
  unfold variance
  linarith only [e,total]

variable [Fintype T]

/-- A fixed common exterior contributes c. The density averages the given
multiset of syndromes, then counts all hits in the corresponding fibers. -/
def sample (S : U → Word L) (H : X →+ Word L) (J : Y →+ Word L) (K : T →+ Word L)
    (c : Word L) (F : X → Y → T → ℝ) :=
  avg fun x => avg fun y => avg fun t => density S (c + H x + J y + K t) * F x y t

private theorem shared (S : U → Word L) (K : T →+ Word L) (s : Word L) :
    avg (fun t => density S (s + K t)) = ∑ a ∈ live K, bias S a * parity a s := by
  simp only [expand,add,← mul_assoc,sumAvg,scale]
  rw [← sum_filter_of_ne (s := univ) (p := fun a => a ∈ live K) (by
    intro a _ ha
    by_contra h
    rw [live_iff] at h
    push Not at h
    obtain ⟨t,ht⟩ := h
    exact ha (by rw [vanishes K a t ht,mul_zero]))]
  rw [filter_mem_eq_inter,univ_inter]
  apply sum_congr rfl; intro a ha
  simp only [(live_iff K a).mp ha,constAvg,mul_one]

private theorem product (S : U → Word L) (H : X →+ Word L) (J : Y →+ Word L)
    (K : T →+ Word L) (c : Word L) (f : X → ℝ) (g : Y → ℝ) :
    sample S H J K c (fun x y _ => f x * g y) =
      ∑ a ∈ live K, (bias S a * parity a c) * coeff H f a * coeff J g a := by
  have one (x : X) (y : Y) :
      avg (fun t => density S (c + H x + J y + K t) * (f x * g y)) =
      ∑ a ∈ live K, (bias S a * parity a c) * (f x * parity a (H x)) * (g y * parity a (J y)) := by
    rw [scaleR,shared,sum_mul]
    exact sum_congr rfl fun a _ => by rw [add,add a c]; ring
  simp only [sample,one,sumAvg,scale,scaleR,coeff]

variable [Nonempty U] {η : ℝ} {S : U → Word L}
  {H : X →+ Word L} {J : Y →+ Word L} {K : T →+ Word L}

/-- The finite conditional variance estimate. Neither the functions nor
the pair of full-rank cuts need to be fixed before choosing the syndromes. -/
theorem conditional (left : Full H K) (right : Full J K) (nonneg : 0 ≤ η)
    (small : SmallBias S η) (c : Word L) (f : X → ℝ) (g : Y → ℝ) :
    |sample S H J K c (fun x y _ => f x * g y) - avg f * avg g| ≤
      η * Real.sqrt (variance f * variance g) := by
  have z : bias S 0 = 1 := by simp [bias,trivialParity,constAvg]
  have cf : coeff H f 0 = avg f := by simp [coeff,trivialParity]
  have cg : coeff J g 0 = avg g := by simp [coeff,trivialParity]
  rw [product,← sum_erase_add _ _ (live_zero K),z,trivialParity,cf,cg,one_mul,one_mul,
    add_sub_cancel_right]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ a ∈ (live K).erase 0, η * (|coeff H f a| * |coeff J g a|) := by
      apply sum_le_sum; intro a ha
      rw [abs_mul,abs_mul,abs_mul,absParity,mul_one,mul_assoc]
      exact mul_le_mul_of_nonneg_right (small a (mem_erase.mp ha).1) (by positivity)
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ nonneg
      apply Real.le_sqrt_of_sq_le
      have cs := sum_mul_sq_le_sq_mul_sq ((live K).erase 0)
        (fun a => |coeff H f a|) (fun a => |coeff J g a|)
      simp only [sq_abs] at cs
      exact cs.trans (mul_le_mul (energy left f) (energy right g)
        (sum_nonneg fun _ _ => sq_nonneg _) ((sum_nonneg fun _ _ => sq_nonneg _).trans (energy left f)))

variable [Fintype C]

/-- Averaging over the common exterior keeps the average of conditional
standard-deviation products, not a bound by unconditional variances. -/
theorem mixing (left : Full H K) (right : Full J K) (nonneg : 0 ≤ η)
    (small : SmallBias S η) (offset : C → Word L) (f : C → X → ℝ) (g : C → Y → ℝ) :
    |avg (fun i => sample S H J K (offset i) (fun x y _ => f i x * g i y)) -
        avg (fun i => avg (f i) * avg (g i))| ≤
      η * avg (fun i => Real.sqrt (variance (f i) * variance (g i))) := by
  rw [← subAvg,← scale]
  exact (absAvg _).trans (mono fun i => conditional left right nonneg small _ (f i) (g i))

/-- Exact uniformity on the second private block. -/
theorem marginal (left : Full H K) (right : Full J K) (nonneg : 0 ≤ η)
    (small : SmallBias S η) (c : Word L) (g : Y → ℝ) :
    sample S H J K c (fun _ y _ => g y) = avg g := by
  have e := conditional left right nonneg small c (fun _ => 1) g
  simpa [variance,constAvg,abs_nonpos_iff,sub_eq_zero] using e

omit [Nonempty U] in
private theorem sample_sub (c : Word L) (F G : X → Y → T → ℝ) :
    sample S H J K c (fun x y t => F x y t - G x y t) =
      sample S H J K c F - sample S H J K c G := by simp only [sample,mul_sub,subAvg]

private theorem sample_mono (c : Word L) {F G : X → Y → T → ℝ}
    (h : ∀ x y t, F x y t ≤ G x y t) : sample S H J K c F ≤ sample S H J K c G := by
  refine mono fun x => mono fun y => mono fun t => mul_le_mul_of_nonneg_left (h x y t) ?_
  unfold density
  apply mul_nonneg (by positivity)
  apply div_nonneg _ (by positivity)
  apply sum_nonneg; intro u _
  unfold ind; split <;> norm_num

/-- An unmarked column contributes one regardless of its true label. -/
def bad (p : Bool) (r : Option Bool) := ind (r ≠ some p)

def fairBad (f : X → Bool) (g : Y → Option Bool) :=
  avg fun x => avg fun y => bad (f x) (g y)

private def pred (f : X → Bool) (b : Bool) (x : X) := ind (f x = b)
private def cert (g : Y → Option Bool) (b : Bool) (y : Y) := ind (g y = some b)

omit [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y] in
private theorem bad_eq (f : X → Bool) (g : Y → Option Bool) (x : X) (y : Y) :
    bad (f x) (g y) =
      1 - pred f false x * cert g false y - pred f true x * cert g true y := by
  unfold bad pred cert
  cases f x <;> rcases g y with _|(_|_) <;> norm_num [ind]

private theorem var_nn {A : Type*} [Fintype A] [Nonempty A] (v : A → ℝ) : 0 ≤ variance v := by
  have t := mono fun x => show 2 * avg v * v x - avg v ^ 2 ≤ v x ^ 2 by
    nlinarith only [sq_nonneg (v x - avg v)]
  simp only [subAvg,scale,constAvg] at t
  unfold variance; linarith only [t]

private theorem variance_charge (f : X → Bool) (g : Y → Option Bool) (b : Bool) :
    2 * Real.sqrt (variance (pred f b) * variance (cert g b)) ≤ fairBad f g := by
  let p := pred f b
  let r := cert g b
  have point (x : X) (y : Y) : p x ^ 2 - 2 * p x * r y - (0 - r y ^ 2) ≤ bad (f x) (g y) := by
    unfold p r pred cert bad
    cases f x <;> rcases g y with _|(_|_) <;> cases b <;> norm_num [ind]
  have total := mono fun x => mono (point x)
  simp only [subAvg,constAvg,scale,scaleR] at total
  change _ ≤ fairBad f g at total
  have bound : variance p + variance r ≤ fairBad f g := by
    unfold variance
    nlinarith only [total,sq_nonneg (avg p - avg r)]
  have pos := mul_nonneg (var_nn p) (var_nn r)
  have nn := add_nonneg (var_nn p) (var_nn r)
  apply le_trans _ bound
  change 2 * Real.sqrt (variance p * variance r) ≤ _
  nlinarith only [nn,Real.sq_sqrt pos,sq_nonneg (variance p - variance r)]

/-- Agreement is the sum of two cylinder products. On the complement of
the bad event both pairs of indicators agree, so the two variance charges
together cost only the bad probability, not an additive constant. -/
theorem relative_bad (left : Full H K) (right : Full J K) (nonneg : 0 ≤ η)
    (small : SmallBias S η) (c : Word L) (f : X → Bool) (g : Y → Option Bool) :
    |sample S H J K c (fun x y _ => bad (f x) (g y)) - fairBad f g| ≤ η * fairBad f g := by
  have two (b : Bool) := (conditional left right nonneg small c (pred f b) (cert g b)).trans
    (mul_le_mul_of_nonneg_left (show Real.sqrt (variance (pred f b) * variance (cert g b)) ≤
      fairBad f g / 2 by linarith only [variance_charge f g b]) nonneg)
  have fair : fairBad f g =
      1 - avg (pred f false) * avg (cert g false) - avg (pred f true) * avg (cert g true) := by
    simp only [fairBad,bad_eq,subAvg,scale,scaleR,constAvg]
  have one := marginal left right nonneg small c (fun _ => 1)
  rw [constAvg] at one
  have sampled : sample S H J K c (fun x y _ => bad (f x) (g y)) =
      1 - sample S H J K c (fun x y _ => pred f false x * cert g false y) -
        sample S H J K c (fun x y _ => pred f true x * cert g true y) := by
    simp only [bad_eq,sample_sub,one]
  rw [sampled]
  obtain ⟨a,b⟩ := abs_le.mp (two false)
  obtain ⟨d,e⟩ := abs_le.mp (two true)
  exact abs_le.mpr ⟨by linarith only [fair,b,e],by linarith only [fair,a,d]⟩

theorem multiplicative_bad (left : Full H K) (right : Full J K) (nonneg : 0 ≤ η)
    (small : SmallBias S η) (offset : C → Word L) (f : C → X → Bool)
    (g : C → Y → Option Bool) :
    (1 - η) * avg (fun i => fairBad (f i) (g i)) ≤
      avg (fun i => sample S H J K (offset i) (fun x y _ => bad (f i x) (g i y))) := by
  rw [← scale]
  apply mono; intro i
  linarith only [(abs_le.mp (relative_bad left right nonneg small (offset i) (f i) (g i))).1]

/-- The arbitrary Boolean target need not be a cylinder. A hidden certificate
only promises constancy when it supplies a label. -/
theorem hidden_error (left : Full H K) (right : Full J K) (nonneg : 0 ≤ η) (lt : η < 1)
    (small : SmallBias S η) (offset : C → Word L) (f : C → X → Bool)
    (g : C → Y → Option Bool) (F : C → X → Y → T → Bool)
    (valid : ∀ i y b, g i y = some b → ∀ x t, F i x y t = b) :
    (avg fun i => avg fun x => avg fun y => avg fun t => ind (f i x ≠ F i x y t)) ≤
      ((avg fun i => avg fun y => ind (g i y = none)) +
       (avg fun i => sample S H J K (offset i) (fun x y t => ind (f i x ≠ F i x y t)))) / (1 - η) := by
  have fair : (avg fun i => avg fun x => avg fun y => avg fun t => ind (f i x ≠ F i x y t)) ≤
      avg (fun i => fairBad (f i) (g i)) := by
    refine mono fun i => mono fun x => mono fun y => (mono fun t => ?_).trans_eq (constAvg _)
    rcases h : g i y with _|b
    · unfold bad ind; split_ifs <;> norm_num; grind
    · rw [valid i y b h x t]; simp [bad,ne_comm]
  apply (le_div_iff₀ (sub_pos.mpr lt)).mpr
  rw [mul_comm]
  apply (mul_le_mul_of_nonneg_left fair (sub_nonneg.mpr lt.le)).trans
  apply (multiplicative_bad left right nonneg small offset f g).trans
  rw [← sub_le_iff_le_add',← subAvg]
  apply mono; intro i
  rw [← marginal left right nonneg small (offset i) (fun y => ind (g i y = none)),← sample_sub]
  apply sample_mono; intro x y t
  rcases h : g i y with _|b
  · simp [bad,ind]; split <;> norm_num
  · rw [valid i y b h x t]; simp [bad,ind,ne_comm]

/-- Materialized sample at one common exterior, retaining a separate index
for each occurrence, including occurrences of the same syndrome. -/
def fiber (S : U → Word L) (H : X →+ Word L) (J : Y →+ Word L)
    (K : T →+ Word L) (c : Word L) : Finset (X × Y × T × U) :=
  univ.filter fun p => c + H p.1 + J p.2.1 + K p.2.2.1 = S p.2.2.2

private theorem prod_avg {A B : Type*} [Fintype A] [Fintype B] (v : A × B → ℝ) :
    avg v = avg fun a => avg fun b => v (a,b) := by
  simp only [avg,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,div_eq_mul_inv,
    ← sum_mul,mul_inv_rev,mul_assoc]

omit [Nonempty U] in
private theorem raw_sample (c : Word L) (F : X → Y → T → ℝ) :
    sample S H J K c F =
      (Fintype.card (Word L) : ℝ) *
        ((∑ p ∈ fiber S H J K c, F p.1 p.2.1 p.2.2.1) / Fintype.card (X × Y × T × U)) := by
  rw [fiber,sum_filter]
  change _ = _ * avg (fun p : X × Y × T × U =>
    if c + H p.1 + J p.2.1 + K p.2.2.1 = S p.2.2.2 then F p.1 p.2.1 p.2.2.1 else 0)
  have eq (s : Word L) (v : ℝ) (u : U) : (if s = S u then v else 0) = ind (s = S u) * v := by
    simp [ind,ite_mul]
  simp only [prod_avg,eq,scaleR,sample,density,mul_assoc,scale]

/-- The density is exactly the empirical distribution on all fiber hits,
not a model assuming independent conditional samples. The size identity
holds also for singleton syndrome lists, regardless of their bias. -/
theorem fiber_law (left : Full H K) (right : Full J K) (S : U → Word L)
    (c : Word L) :
    Fintype.card (Word L) * (fiber S H J K c).card = Fintype.card (X × Y × T × U) ∧
    ∀ F : X → Y → T → ℝ, sample S H J K c F =
      (∑ p ∈ fiber S H J K c, F p.1 p.2.1 p.2.2.1) / (fiber S H J K c).card := by
  have trivialBias : SmallBias S 1 := by
    intro a _
    apply (absAvg _).trans_eq
    simp only [absParity,constAvg]
  have mass := marginal left right zero_le_one trivialBias c (fun _ => 1)
  rw [raw_sample,constAvg] at mass
  simp only [sum_const,nsmul_eq_mul,mul_one,← mul_div_assoc] at mass
  have size := (div_eq_one_iff_eq (by positivity : (Fintype.card (X × Y × T × U) : ℝ) ≠ 0)).mp mass
  refine ⟨by exact_mod_cast size,fun F => ?_⟩
  rw [raw_sample,← size,← mul_div_assoc,mul_div_mul_left _ _ (by positivity)]

#check fiber_law
#print axioms fiber_law
#check relative_bad
#print axioms relative_bad
#check multiplicative_bad
#print axioms multiplicative_bad
#check hidden_error
#print axioms hidden_error
#check marginal
#print axioms marginal
#check conditional
#print axioms conditional
#check mixing
#print axioms mixing
end LeakyCovers.CylinderMixing
