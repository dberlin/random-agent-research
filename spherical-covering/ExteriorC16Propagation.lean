module

public import ExteriorC16
public import ExteriorC16Finite

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16
open Real SignedTangent Set Filter Topology Diagonal C14 Slope Finset

local notation "I₀" => Set.Icc (0:ℝ) 1

/-- A common frequency bound makes the Leibniz rule additive in p. -/
structure Jet (f : ℝ → ℝ) (a p : ℝ) : Prop where
  pos : 0 ≤ a
  freq : 0 ≤ p
  two : Two f a (a*p) (a*p^2)

namespace Jet
variable {f g : ℝ → ℝ} {a b p q : ℝ}

lemma mono (h : Jet f a p) (ha : a ≤ b) (hp : p ≤ q) : Jet f b q := by
  refine ⟨h.pos.trans ha,h.freq.trans hp,⟨⟨fun t ht => (h.two.val t ht).trans ha,
    h.two.diff,fun t ht => (h.two.slope t ht).trans ?_⟩,h.two.near,h.two.diff₂,
    fun t ht => (h.two.slope₂ t ht).trans ?_⟩⟩
  · exact mul_le_mul ha hp h.freq (h.pos.trans ha)
  exact mul_le_mul ha (pow_le_pow_left₀ h.freq hp 2) (sq_nonneg _) (h.pos.trans ha)

lemma const (a : ℝ) (hp : 0 ≤ p) : Jet (fun _ => a) |a| p := by
  refine ⟨abs_nonneg _,hp,⟨⟨fun _ _ => le_rfl,fun _ _ => differentiableAt_const _,?_⟩,
    fun _ _ => Eventually.of_forall fun _ => differentiableAt_const _,?_,?_⟩⟩
  all_goals intro t ht;simp only [deriv_const',abs_zero];first | exact differentiableAt_const _ | positivity

private lemma leprod {x y u v : ℝ} (h : |x| ≤ u) (k : |y| ≤ v) : |x*y| ≤ u*v := by
  rw [abs_mul]
  exact mul_le_mul h k (abs_nonneg _) ((abs_nonneg _).trans h)

private lemma leadd {x y u v : ℝ} (h : |x| ≤ u) (k : |y| ≤ v) : |x+y| ≤ u+v :=
  (abs_add_le _ _).trans (add_le_add h k)

lemma add (h : Jet f a p) (k : Jet g b p) : Jet (fun t => f t+g t) (a+b) p := by
  have near (t) (ht : t ∈ I₀) : ∀ᶠ u in 𝓝 t, DifferentiableAt ℝ f u ∧ DifferentiableAt ℝ g u :=
    (h.two.near t ht).and (k.two.near t ht)
  have hd (t) (ht : t ∈ I₀) := (h.two.diff t ht).hasDerivAt.add (k.two.diff t ht).hasDerivAt
  have hdd (t) (ht : t ∈ I₀) : HasDerivAt (deriv (fun y => f y+g y))
      (deriv (deriv f) t+deriv (deriv g) t) t := by
    apply ((h.two.diff₂ t ht).hasDerivAt.add (k.two.diff₂ t ht).hasDerivAt).congr_of_eventuallyEq
    filter_upwards [near t ht] with u hu
    exact (hu.1.hasDerivAt.add hu.2.hasDerivAt).deriv
  refine ⟨add_nonneg h.pos k.pos,h.freq,⟨⟨fun t ht => leadd (h.two.val t ht) (k.two.val t ht),
    fun t ht => (hd t ht).differentiableAt,?_⟩,fun t ht => (near t ht).mono fun _ hu => hu.1.add hu.2,
    fun t ht => (hdd t ht).differentiableAt,?_⟩⟩
  · intro t ht
    change |deriv (f+g) t| ≤ _
    rw [(hd t ht).deriv,add_mul]
    exact leadd (h.two.slope t ht) (k.two.slope t ht)
  intro t ht
  rw [(hdd t ht).deriv,add_mul]
  exact leadd (h.two.slope₂ t ht) (k.two.slope₂ t ht)

lemma mul (h : Jet f a p) (k : Jet g b q) : Jet (fun t => f t*g t) (a*b) (p+q) := by
  have near (t) (ht : t ∈ I₀) : ∀ᶠ u in 𝓝 t, DifferentiableAt ℝ f u ∧ DifferentiableAt ℝ g u :=
    (h.two.near t ht).and (k.two.near t ht)
  have hd (t) (ht : t ∈ I₀) := (h.two.diff t ht).hasDerivAt.mul (k.two.diff t ht).hasDerivAt
  have hdd (t) (ht : t ∈ I₀) := by
    have ha := ((h.two.diff₂ t ht).hasDerivAt.mul (k.two.diff t ht).hasDerivAt).add
      ((h.two.diff t ht).hasDerivAt.mul (k.two.diff₂ t ht).hasDerivAt)
    exact ha.congr_of_eventuallyEq (show deriv (f*g) =ᶠ[𝓝 t] _ from (near t ht).mono fun _ hu =>
      (hu.1.hasDerivAt.mul hu.2.hasDerivAt).deriv)
  refine ⟨mul_nonneg h.pos k.pos,add_nonneg h.freq k.freq,
    ⟨⟨fun t ht => leprod (h.two.val t ht) (k.two.val t ht),fun t ht => (hd t ht).differentiableAt,?_⟩,
    fun t ht => (near t ht).mono fun _ hu => hu.1.mul hu.2,
    fun t ht => (hdd t ht).differentiableAt,?_⟩⟩
  · intro t ht
    change |deriv (f*g) t| ≤ _
    rw [(hd t ht).deriv]
    exact (leadd (leprod (h.two.slope t ht) (k.two.val t ht))
      (leprod (h.two.val t ht) (k.two.slope t ht))).trans_eq (by ring)
  intro t ht
  change |deriv (deriv (f*g)) t| ≤ _
  rw [(hdd t ht).deriv]
  exact (leadd (leadd (leprod (h.two.slope₂ t ht) (k.two.val t ht))
      (leprod (h.two.slope t ht) (k.two.slope t ht)))
    (leadd (leprod (h.two.slope t ht) (k.two.slope t ht))
      (leprod (h.two.val t ht) (k.two.slope₂ t ht)))).trans_eq (by ring)

lemma scale (h : Jet f a p) (c : ℝ) : Jet (fun t => c*f t) (|c| * a) p := by
  simpa only [zero_add] using (const c le_rfl).mul h

lemma sum {u : ℕ → ℝ → ℝ} {w : ℕ → ℝ} {l : Finset ℕ} (hp : 0 ≤ p)
    (h : ∀ i ∈ l, Jet (u i) (w i) p) : Jet (fun t => ∑ i ∈ l, u i t) (∑ i ∈ l, w i) p := by
  induction l using Finset.induction_on with
  | empty => simpa using const 0 hp
  | @insert i l hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

lemma variableJet : Jet (fun t => t) 1 1 := by
  refine ⟨zero_le_one,zero_le_one,⟨⟨fun t ht => by rw [abs_of_nonneg ht.1];exact ht.2,
    fun t _ => (hasDerivAt_id' t).differentiableAt,?_⟩,
    fun _ _ => Eventually.of_forall fun t => (hasDerivAt_id' t).differentiableAt,?_,?_⟩⟩
  all_goals intro t ht; simp

lemma power (k : ℕ) : Jet (fun t => t^k) 1 k := by
  induction k with
  | zero => simpa using const 1 (le_refl (0:ℝ))
  | succ k ih => simpa only [pow_succ,Nat.cast_succ,one_mul] using ih.mul variableJet

end Jet

variable {s : Strip} {n k i a b : ℕ} {K : ℝ}

/-- Signed truncation residuals in a single monomial of (C16). -/
def mixedError (n : ℕ) (K : ℝ) (i a b : ℕ) (t : ℝ) :=
  ∑ j ∈ range (i+1), ((i.choose j:ℝ)*(√K/n)^j)*
    (t^(i-j)*delta n (i+a+b) (j+b) (axis n K t))

def expansionError (n : ℕ) (K : ℝ) (k : ℕ) (h : ℕ → ℝ) (a b : ℕ) (t : ℝ) :=
  ∑ i ∈ range (k+1), h i*mixedError n K i a b t

lemma mixed_bound (hs : s.Covers n K) (hi : i ≤ 24) (hm : i+a+b ≤ 25) :
    Jet (mixedError n K i a b) (445/10^24) 25 := by
  have hp : 0 < (n:ℝ) := by linarith [hs.1]
  let w (j : ℕ) := (i.choose j:ℝ)*(√K/n)^j
  have h (j : ℕ) (hj : j ∈ range (i+1)) :
      Jet (fun t => w j*(t^(i-j)*delta n (i+a+b) (j+b) (axis n K t))) (w j*(89/10^24)) 25 := by
    have hh := uniform hs hm (by have := mem_range.mp hj;omega : j+b ≤ i+a+b)
    have hjet : Jet (fun t => delta n (i+a+b) (j+b) (axis n K t)) (89/10^24) 1 :=
      ⟨by norm_num,zero_le_one,by simpa only [one_pow,mul_one]⟩
    have hfreq : ((i-j:ℕ):ℝ)+1 ≤ 25 := by exact_mod_cast (show i-j+1 ≤ 25 by omega)
    simpa only [abs_of_nonneg (by unfold w;positivity : 0 ≤ w j),one_mul] using
      ((((Jet.power (i-j)).mul hjet).mono le_rfl hfreq).scale (w j))
  refine (Jet.sum (by norm_num : (0:ℝ) ≤ 25) h).mono ?_ le_rfl
  rw [← Finset.sum_mul]
  have hs' : ∑ j ∈ range (i+1), w j = (√K/n+1)^i := by
    rw [add_pow]
    simp only [w,one_pow,one_mul,mul_comm]
  rw [hs']
  have hR : √K ≤ 2.45 := Real.sqrt_le_iff.mpr ⟨by norm_num,
    hs.2.2.2.trans (by cases s <;> norm_num [Strip.b])⟩
  have hu : √K/n+1 ≤ (1.06:ℝ) := by field_simp;linarith [hs.1]
  have hh := (pow_le_pow_left₀ (by positivity) hu i).trans (pow_le_pow_right₀ (by norm_num) hi)
  exact (mul_le_mul_of_nonneg_right hh (by norm_num : (0:ℝ) ≤ 89/10^24)).trans (by norm_num)

lemma expansion_bound (hs : s.Covers n K) (hk : k ≤ 24) (hm : k+a+b ≤ 25)
    {h : ℕ → ℝ} (hh : ∑ i ∈ range (k+1), |h i| ≤ 27) :
    Jet (expansionError n K k h a b) (12015/10^24) 25 := by
  have hv (i) (hi : i ∈ range (k+1)) := (mixed_bound hs
    (by have := mem_range.mp hi;omega : i ≤ 24) (by have := mem_range.mp hi;omega : i+a+b ≤ 25)).scale (h i)
  refine (Jet.sum (by norm_num : (0:ℝ) ≤ 25) hv).mono ?_ le_rfl
  rw [← Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right hh (by norm_num : (0:ℝ) ≤ 445/10^24)).trans (by norm_num)

lemma Jet.sub {f g : ℝ → ℝ} {a b p : ℝ} (h : Jet f a p) (k : Jet g b p) :
    Jet (fun t => f t-g t) (a+b) p := by
  simpa only [sub_eq_add_neg,abs_neg,abs_one,one_mul,neg_mul] using h.add (k.scale (-1))

structure Jet1 (f : ℝ → ℝ) (a p : ℝ) : Prop where
  pos : 0 ≤ a
  freq : 0 ≤ p
  one : One f a (a*p)

lemma Jet.first {f : ℝ → ℝ} {a p : ℝ} (h : Jet f a p) : Jet1 f a p := ⟨h.pos,h.freq,h.two.toOne⟩

namespace Jet1
variable {f g : ℝ → ℝ} {a b p q : ℝ}

lemma mono (h : Jet1 f a p) (ha : a ≤ b) (hp : p ≤ q) : Jet1 f b q :=
  ⟨h.pos.trans ha,h.freq.trans hp,⟨fun t ht => (h.one.val t ht).trans ha,
    h.one.diff,fun t ht => (h.one.slope t ht).trans (mul_le_mul ha hp h.freq (h.pos.trans ha))⟩⟩

lemma add (h : Jet1 f a p) (k : Jet1 g b p) : Jet1 (fun t => f t+g t) (a+b) p := by
  refine ⟨add_nonneg h.pos k.pos,h.freq,⟨fun t ht => Jet.leadd (h.one.val t ht) (k.one.val t ht),
    fun t ht => (h.one.diff t ht).add (k.one.diff t ht),?_⟩⟩
  intro t ht
  change |deriv (f+g) t| ≤ _
  rw [((h.one.diff t ht).hasDerivAt.add (k.one.diff t ht).hasDerivAt).deriv,add_mul]
  exact Jet.leadd (h.one.slope t ht) (k.one.slope t ht)

lemma mul (h : Jet1 f a p) (k : Jet1 g b q) : Jet1 (fun t => f t*g t) (a*b) (p+q) := by
  refine ⟨mul_nonneg h.pos k.pos,add_nonneg h.freq k.freq,
    ⟨fun t ht => Jet.leprod (h.one.val t ht) (k.one.val t ht),fun t ht => (h.one.diff t ht).mul (k.one.diff t ht),?_⟩⟩
  intro t ht
  change |deriv (f*g) t| ≤ _
  rw [((h.one.diff t ht).hasDerivAt.mul (k.one.diff t ht).hasDerivAt).deriv]
  exact (Jet.leadd (Jet.leprod (h.one.slope t ht) (k.one.val t ht))
    (Jet.leprod (h.one.val t ht) (k.one.slope t ht))).trans_eq (by ring)

lemma scale (h : Jet1 f a p) (c : ℝ) : Jet1 (fun t => c*f t) (|c| * a) p := by
  simpa only [zero_add] using (Jet.const c le_rfl).first.mul h

lemma sub (h : Jet1 f a p) (k : Jet1 g b p) : Jet1 (fun t => f t-g t) (a+b) p := by
  simpa only [sub_eq_add_neg,abs_neg,abs_one,one_mul,neg_mul] using h.add (k.scale (-1))

lemma sum {u : ℕ → ℝ → ℝ} {w : ℕ → ℝ} {l : Finset ℕ} (hp : 0 ≤ p)
    (h : ∀ i ∈ l, Jet1 (u i) (w i) p) : Jet1 (fun t => ∑ i ∈ l, u i t) (∑ i ∈ l, w i) p := by
  induction l using Finset.induction_on with
  | empty => simpa using (Jet.const 0 hp).first
  | @insert i l hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

end Jet1

lemma uniformX (hs : s.Covers n K) {m j : ℕ} (hm : m ≤ 25) (hj : j ≤ m) :
    Jet1 (fun t => delta' n m j (axis n K t)) (89/10^24) 1 := by
  obtain ⟨hb,hb'⟩ := Axis.speed_bounds hs
  have hu := hb'.trans (by cases s <;> norm_num [Axis.cut] : Axis.cut s ≤ 2.1)
  have hd (t) (ht : t ∈ I₀) := (delta_second hs.1 hj (axis_band hs ht).2).comp t (Axis.axis_deriv t)
  have hx (t) (ht : t ∈ I₀) : axis n K t ∈ Set.Icc (0:ℝ) 2.1 :=
    ⟨(axis_band hs ht).1,(mul_le_of_le_one_right hb ht.2).trans hu⟩
  refine ⟨by norm_num,zero_le_one,⟨fun t ht => (bound₁ hs.1 hm hj (hx t ht)).trans (by norm_num),
    fun t ht => (hd t ht).differentiableAt,?_⟩⟩
  intro t ht
  change |deriv (delta' n m j ∘ axis n K) t| ≤ _
  rw [(hd t ht).deriv,abs_mul,abs_of_nonneg hb]
  exact (mul_le_mul (bound₂ hs.1 hm hj (hx t ht)) hu hb (by norm_num)).trans (by norm_num)

def mixedErrorX (n : ℕ) (K : ℝ) (i a b : ℕ) (t : ℝ) :=
  ∑ j ∈ range (i+1), ((i.choose j:ℝ)*(√K/n)^j)*
    (t^(i-j)*delta' n (i+a+b) (j+b) (axis n K t))

def expansionErrorX (n : ℕ) (K : ℝ) (k : ℕ) (h : ℕ → ℝ) (a b : ℕ) (t : ℝ) :=
  ∑ i ∈ range (k+1), h i*mixedErrorX n K i a b t

lemma mixed_boundX (hs : s.Covers n K) (hi : i ≤ 24) (hm : i+a+b ≤ 25) :
    Jet1 (mixedErrorX n K i a b) (445/10^24) 25 := by
  have hp : 0 < (n:ℝ) := by linarith [hs.1]
  let w (j : ℕ) := (i.choose j:ℝ)*(√K/n)^j
  have h (j : ℕ) (hj : j ∈ range (i+1)) :
      Jet1 (fun t => w j*(t^(i-j)*delta' n (i+a+b) (j+b) (axis n K t))) (w j*(89/10^24)) 25 := by
    have hh := uniformX hs hm (by have := mem_range.mp hj;omega : j+b ≤ i+a+b)
    have hjet : Jet1 (fun t => delta' n (i+a+b) (j+b) (axis n K t)) (89/10^24) 1 :=
      hh
    have hfreq : ((i-j:ℕ):ℝ)+1 ≤ 25 := by exact_mod_cast (show i-j+1 ≤ 25 by omega)
    simpa only [abs_of_nonneg (by unfold w;positivity : 0 ≤ w j),one_mul] using
      ((((Jet.power (i-j)).first.mul hjet).mono le_rfl hfreq).scale (w j))
  refine (Jet1.sum (by norm_num : (0:ℝ) ≤ 25) h).mono ?_ le_rfl
  rw [← Finset.sum_mul]
  have hs' : ∑ j ∈ range (i+1), w j = (√K/n+1)^i := by
    rw [add_pow]
    simp only [w,one_pow,one_mul,mul_comm]
  rw [hs']
  have hR : √K ≤ 2.45 := Real.sqrt_le_iff.mpr ⟨by norm_num,
    hs.2.2.2.trans (by cases s <;> norm_num [Strip.b])⟩
  have hu : √K/n+1 ≤ (1.06:ℝ) := by field_simp;linarith [hs.1]
  have hh := (pow_le_pow_left₀ (by positivity) hu i).trans (pow_le_pow_right₀ (by norm_num) hi)
  exact (mul_le_mul_of_nonneg_right hh (by norm_num : (0:ℝ) ≤ 89/10^24)).trans (by norm_num)

lemma expansion_boundX (hs : s.Covers n K) (hk : k ≤ 24) (hm : k+a+b ≤ 25)
    {h : ℕ → ℝ} (hh : ∑ i ∈ range (k+1), |h i| ≤ 27) :
    Jet1 (expansionErrorX n K k h a b) (12015/10^24) 25 := by
  have hv (i) (hi : i ∈ range (k+1)) := (mixed_boundX hs
    (by have := mem_range.mp hi;omega : i ≤ 24) (by have := mem_range.mp hi;omega : i+a+b ≤ 25)).scale (h i)
  refine (Jet1.sum (by norm_num : (0:ℝ) ≤ 25) hv).mono ?_ le_rfl
  rw [← Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right hh (by norm_num : (0:ℝ) ≤ 445/10^24)).trans (by norm_num)

lemma expansion_split (h : ℕ → ℝ) (t : ℝ) :
    expansion n K t (axis n K t) k h a b - expandPoly n K t (axis n K t) k h a b =
      expansionError n K k h a b t := by
  unfold expansion expandPoly expansionError
  rw [← Finset.sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sub,mixed,mixedPoly,← Finset.sum_sub_distrib,mixedError]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  unfold delta
  ring

lemma expansionX_split (h : ℕ → ℝ) (t : ℝ) :
    expansionX n K t (axis n K t) k h a b - expandPolyX n K t (axis n K t) k h a b =
      expansionErrorX n K k h a b t := by
  unfold expansionX expandPolyX expansionErrorX
  rw [← Finset.sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sub,mixedX,mixedPolyX,← Finset.sum_sub_distrib,mixedErrorX]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [(series_deriv n (i+a+b) (j+b) 181 (axis n K t)).deriv]
  unfold delta' factor
  ring

private lemma guide_jet {γ : ℝ} (s : Strip) (hg : |γ| ≤ 1) : Jet (guide s γ) 5 2 := by
  have hz : |(row s).ζ| ≤ 1 := by cases s <;> norm_num [row]
  have h := Jet.variableJet.sub (Jet.const (row s).ζ zero_le_one)
  have hm := (h.mul h).scale γ
  have ha := (Jet.const 1 (by norm_num : (0:ℝ) ≤ 1+1)).add hm
  have he : guide s γ = fun t => 1+γ*((t-(row s).ζ)*(t-(row s).ζ)) := by
    ext t;rw [guide,pow_two]
  rw [he]
  refine ha.mono ?_ (by norm_num)
  have h₀ : 1+|(row s).ζ| ≤ 2 := by linarith
  have hu := mul_le_mul hg (mul_self_le_mul_self (by positivity) h₀) (by positivity) zero_le_one
  norm_num at hu ⊢
  linarith

private lemma strip_size (hs : s.Covers n K) :
    |√K| ≤ 3 ∧ |(1-1/(n:ℝ))*√K| ≤ 3 := by
  have hn : 0 < (n:ℝ) := by linarith [hs.1]
  have hk : √K ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num,
    hs.2.2.2.trans (by cases s <;> norm_num [Strip.b])⟩
  rw [abs_of_nonneg (sqrt_nonneg _),abs_mul,abs_of_nonneg (sqrt_nonneg _),
    abs_of_nonneg (sub_nonneg.mpr ((div_le_one hn).mpr (by linarith [hs.1])))]
  exact ⟨hk,(mul_le_of_le_one_left (sqrt_nonneg _) (sub_le_self _ (by positivity))).trans hk⟩

variable {L γ : ℝ} {H C B : ℕ → ℝ}

def normalize (n : ℕ) (L : ℝ) := L/(2*angularM n 0)

private lemma normalization (hs : s.Covers n K) : normalize n L*(2*angularM n 0) = L := by
  have hp : 0 < (n:ℝ) := by linarith [hs.1]
  have hx : (0:ℝ) ∈ band n := ⟨by linarith [sqrt_pos.mpr hp],sqrt_pos.mpr hp⟩
  have hm := ConeTransfer.mass_pos_ray (by linarith [hs.1] : 3 < (n:ℝ)) hx
  exact div_mul_cancel₀ _ (by positivity)

theorem first_error (hs : s.Covers n K) (hk : k ≤ 24) (hg : |γ| ≤ 1)
    (hl : |L| ≤ 27) (hh : ∑ i ∈ range (k+1), |H i| ≤ 27) :
    Jet (fun t => Diagonal.first s n K (normalize n L) γ k H C t - N1 s n K L γ k H t)
      (1/10^19) 26 := by
  have h₁ : Jet (fun t => angularG₀ n (axis n K t)-Gseries n 182 (axis n K t))
      (5/10^24) 1 := ⟨by norm_num,zero_le_one,by simpa using (G_axis hs).1⟩
  have h₂ := Jet.variableJet.mul (expansion_bound hs hk (by omega : k+1+0 ≤ 25) hh)
  have h₃ := (expansion_bound hs hk (by omega : k+0+1 ≤ 25) hh).scale ((1-1/(n:ℝ))*√K)
  have h₄ : Jet (fun t => delta n 0 0 (axis n K t)) (89/10^24) 1 :=
    ⟨by norm_num,zero_le_one,by simpa using uniform hs (by decide : 0 ≤ 25) le_rfl⟩
  have z := (((h₁.scale L).mono le_rfl (by norm_num : (1:ℝ) ≤ 26)).sub
    ((h₂.mono le_rfl (by norm_num : (1:ℝ)+25 ≤ 26)).sub
      (h₃.mono le_rfl (by norm_num : (25:ℝ) ≤ 26)))).sub
    ((h₄.mul (guide_jet s hg)).mono le_rfl (by norm_num : (1:ℝ)+2 ≤ 26))
  convert z.mono (by linarith only [hl,(strip_size hs).2] : _ ≤ (1:ℝ)/10^19) le_rfl using 1
  ext t
  have hr := sqrt_pos.mpr (zero_lt_one.trans hs.2.1)
  have he : √K*axis n K t = n*regularA n K*t := by
    unfold axis
    rw [← mul_assoc,mul_div_cancel₀ _ hr.ne']
  simp only [Diagonal.first,numerator,normalization hs,N1,he,sub_self,zero_mul,sub_zero,
    correction,← expansion_split,delta,base]
  ring

theorem second_error (hs : s.Covers n K) (hk : k ≤ 24) (hg : |γ| ≤ 1)
    (hl : |L| ≤ 27) (hh : ∑ i ∈ range (k+1), |H i| ≤ 27)
    (hc : ∑ i ∈ range (k+1), |C i| ≤ 27) :
    Jet1 (fun t => secondAt s n K (normalize n L) γ k H C t - N2 s n K L γ k H C t)
      (1/10^19) 26 := by
  have h₁ : Jet1 (fun t => Gx n (axis n K t)-deriv (Gseries n 182) (axis n K t))
      (5/10^24) 1 := ⟨by norm_num,zero_le_one,by simpa using (G_axis hs).2⟩
  have h₂ := Jet.variableJet.first.mul (expansion_boundX hs hk (by omega : k+1+0 ≤ 25) hh)
  have h₃ := (expansion_boundX hs hk (by omega : k+0+1 ≤ 25) hh).scale ((1-1/(n:ℝ))*√K)
  have h₄ := uniformX hs (by decide : 0 ≤ 25) le_rfl
  have h₅ := (expansion_bound hs hk (by omega : k+1+0 ≤ 25) hc).first.scale (√K)
  have z := ((((h₁.scale L).mono le_rfl (by norm_num : (1:ℝ) ≤ 26)).sub
    ((h₂.mono le_rfl (by norm_num : (1:ℝ)+25 ≤ 26)).sub
      (h₃.mono le_rfl (by norm_num : (25:ℝ) ≤ 26)))).sub
    (h₅.mono le_rfl (by norm_num : (25:ℝ) ≤ 26))).sub
    ((h₄.mul (guide_jet s hg).first).mono le_rfl (by norm_num : (1:ℝ)+2 ≤ 26))
  convert z.mono (by linarith only [hl,(strip_size hs).1,(strip_size hs).2] :
    _ ≤ (1:ℝ)/10^19) le_rfl using 1
  ext t
  simp only [secondAt,second,normalization hs,N2,← expansion_split,← expansionX_split,
    delta',(series_deriv n 0 0 181 (axis n K t)).deriv,factor,Nat.cast_zero,zero_div,add_zero]
  ring

theorem third_error (hs : s.Covers n K) (hk : k ≤ 24)
    (hc : ∑ i ∈ range (k+1), |C i| ≤ 27) (hb : ∑ i ∈ range (k+1), |B i| ≤ 27) :
    Jet (fun t => thirdAt n K k C B t - N3 n K k C B t) (1/10^19) 26 := by
  have h := ((expansion_bound hs hk (by omega : k+0+1 ≤ 25) hc).scale (√K)).sub
    (expansion_bound hs hk (by omega : k+0+0 ≤ 25) hb)
  convert h.mono (by linarith only [(strip_size hs).1] : _ ≤ (1:ℝ)/10^19)
    (by norm_num : (25:ℝ) ≤ 26) using 1
  ext t
  simp only [thirdAt,third,N3,← expansion_split]
  ring

private lemma recover_one {f g : ℝ → ℝ} {a b : ℝ}
    (h : One g (0.999*a) (0.999*b)) (e : Jet1 (fun t => f t-g t) (1/10^19) 26)
    (ha : 1/10^15 ≤ a) (hb : 1/10^14 ≤ b) : One f a b := by
  have he : f = (fun t => f t-g t)+g := by ext t;simp
  refine ⟨?_,?_,?_⟩
  · intro t ht
    have h₀ := Jet.leadd (e.one.val t ht) (h.val t ht)
    rw [sub_add_cancel] at h₀
    linarith only [h₀,ha]
  · intro t ht
    exact he.symm ▸ ((e.one.diff t ht).add (h.diff t ht))
  intro t ht
  have hd := ((e.one.diff t ht).hasDerivAt.add (h.diff t ht).hasDerivAt).deriv
  rw [← he] at hd
  rw [hd]
  exact (Jet.leadd (e.one.slope t ht) (h.slope t ht)).trans (by linarith only [hb])

private lemma recover_two {f g : ℝ → ℝ} {a b c : ℝ}
    (h : Two g (0.999*a) (0.999*b) (0.999*c)) (e : Jet (fun t => f t-g t) (1/10^19) 26)
    (ha : 1/10^15 ≤ a) (hb : 1/10^14 ≤ b) (hc : 1/10^12 ≤ c) : Two f a b c := by
  have he : f = (fun t => f t-g t)+g := by ext t;simp
  have hd (t : ℝ) (ht : t ∈ I₀) := by
    have hu : deriv f =ᶠ[𝓝 t] deriv (fun t => f t-g t)+deriv g := by
      filter_upwards [e.two.near t ht,h.near t ht] with u hv hw
      have hh := (hv.hasDerivAt.add hw.hasDerivAt).deriv
      rw [← he] at hh
      exact hh
    exact ((e.two.diff₂ t ht).hasDerivAt.add (h.diff₂ t ht).hasDerivAt).congr_of_eventuallyEq hu
  refine ⟨recover_one h.toOne e.first ha hb,?_,fun t ht => (hd t ht).differentiableAt,?_⟩
  · intro t ht
    filter_upwards [e.two.near t ht,h.near t ht] with u hv hw
    have hh := hv.add hw
    rw [← he] at hh
    exact hh
  intro t ht
  rw [(hd t ht).deriv]
  exact (Jet.leadd (e.two.slope₂ t ht) (h.slope₂ t ht)).trans (by linarith only [hc])

/-- The seven C16 arithmetic checks can be made on the common finite
polynomials alone. Reserving one part in a thousand of the target bounds
pays for all truncation errors, including differentiation. -/
theorem residuals (hs : s.Covers n K) (hk : k ≤ 24) (hg : |γ| ≤ 1)
    (hl : |L| ≤ 27) (hh : ∑ i ∈ range (k+1), |H i| ≤ 27)
    (hc : ∑ i ∈ range (k+1), |C i| ≤ 27) (hb : ∑ i ∈ range (k+1), |B i| ≤ 27)
    (h₁ : Two (N1 s n K L γ k H) (0.999*((row s).n₁*pico))
      (0.999*((row s).d₁*pico)) (0.999*((row s).dd₁*pico)))
    (h₂ : One (N2 s n K L γ k H C) (0.999*((row s).n₂*pico)) (0.999*((row s).d₂*pico)))
    (h₃ : One (N3 n K k C B) (0.999*((row s).n₃*pico)) (0.999*((row s).d₃*pico))) :
    Residuals s n K γ (Kernel.F n K (normalize n L) (Diagonal.value k H))
      (gradient s n K (normalize n L) γ k H C)
      (Kernel.j n K (Diagonal.value k C) (Diagonal.value k B)) := by
  refine Diagonal.residuals hs
    (recover_two h₁ (first_error hs hk hg hl hh) ?_ ?_ ?_)
    (recover_one h₂ (second_error hs hk hg hl hh hc) ?_ ?_)
    (recover_one h₃ (third_error hs hk hc hb).first ?_ ?_) <;>
    cases s <;> norm_num [row,pico]

end SphericalCovering.AngularLoss.Exterior.C16
