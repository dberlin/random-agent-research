module

public import ChartMiddleRegularMass

@[expose] public section
namespace SphericalCovering.ChartMiddle.Regular
open ChartGaussian ChartGaussian.Moments ChartGaussian.Moments.Mass.Taylor
open ChartGaussian.Inversion ChartGaussian.TestData ChartMiddle.Cost Finset

variable {n N J : ℕ} {a : ℚ} {u c : ℝ} {p : Pattern} {b : BaseQ} {F : Base}

/-- Bounds on the minorant at the first tangent of the middle schedule. -/
def decay : Box := ⟨(60653065971263/10^14)^5,(60653065971264/10^14)^5⟩

def tangent (z : ℚ) := (5/2-2+(5/2+2)*z)/(5/2)^3
def intercept (z : ℚ) := (z-1+5/2)/(5/2)^2+5/2*tangent z
def Q : Box := ⟨tangent decay.lo,tangent decay.hi⟩
def P : Box := ⟨intercept decay.lo,intercept decay.hi⟩

def add (x y : Box) : Box := ⟨x.lo+y.lo,x.hi+y.hi⟩
def inv (x : Box) : Box := ⟨x.hi⁻¹,x.lo⁻¹⟩

def rawBox (b : BaseQ) (a : ℚ) (n : ℕ) (j : Bool) (p : Pattern) :=
  product (run b a p.sum n j p) (inv (b n j))

def E (f : Pattern → Box) := add (sub (f [2,2]) (scale 2 (f [2,1,1]))) (f [1,1,1,1])

def L (n : ℕ) (f : Pattern → Box) := add (E f) (scale (n-2:ℚ) (sub (f [2,1,1]) (f [1,1,1,1])))

def orbits (b : BaseQ) (a : ℚ) (n : ℕ) (f : (Pattern → Box) → Box) :=
  sub (product P (f (rawBox b a n true))) (scale (1/2) (f (rawBox b a n false)))

def cubic (b : BaseQ) (a : ℚ) (n : ℕ) (p : Pattern) :=
  sub (product Q (rawBox b a n true p)) (scale (1/6) (rawBox b a n false p))

/-- The four radius inputs do not affect the moment theorem. The same
boxes can therefore be used for every row on the same price slice. -/
def data (b : BaseQ) (a : ℚ) (n : ℕ) (R Y Z δ rad : ℚ) : Cost.Data :=
  ⟨R,Y,Z,δ,rad,5,orbits b a n E,orbits b a n (L n),cubic b a n⟩

def positive (b : BaseQ) (n : ℕ) := decide (0 < (b n false).lo ∧ 0 < (b n true).lo)

noncomputable section

set_option maxHeartbeats 800000 in
lemma tangent_at : At P (tangentP (5/2)) ∧ At Q (tangentQ (5/2)) := by
  have h := Real.exp_bound (x := -(1/2:ℝ)) (by norm_num) (show 0 < 15 by decide)
  have hl : 60653065971263/10^14 ≤ Real.exp (-(1/2)) ∧
      Real.exp (-(1/2)) ≤ 60653065971264/10^14 := by
    norm_num [sum_range_succ,Nat.factorial] at h
    constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2]
  have ht := pow_le_pow_left₀ (by norm_num) hl.1 5
  have hu := pow_le_pow_left₀ (Real.exp_pos _).le hl.2 5
  have eq : Real.exp (-(1/2))^5 = Real.exp (-(5/2)) := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [eq] at ht hu
  obtain ⟨he,hq⟩ := tangent_values (a := (5/2:ℝ)) (by norm_num)
  rw [tangentP,he,hq]
  simp only [At,Box.real,Enclosure.Contains,P,Q,tangent,intercept,decay]
  push_cast
  constructor <;> constructor <;> gcongr

lemma At.add {X Y : Box} {x y : ℝ} (hx : At X x) (hy : At Y y) : At (add X Y) (x+y) := by
  unfold At Regular.add Box.real Enclosure.Contains
  dsimp only; push_cast
  exact ⟨add_le_add hx.1 hy.1,add_le_add hx.2 hy.2⟩

lemma At.inv {X : Box} {x : ℝ} (hx : At X x) (hp : 0 < X.lo) : At (inv X) x⁻¹ := by
  have hh : 0 < X.real.lo := Rat.cast_pos.mpr hp
  unfold At Regular.inv Box.real Enclosure.Contains
  dsimp only; push_cast
  exact ⟨by simpa [Box.real] using one_div_le_one_div_of_le (hh.trans_le hx.1) hx.2,
    by simpa [Box.real] using one_div_le_one_div_of_le hh hx.1⟩

structure Context (b : BaseQ) (F : Base) (n : ℕ) (a : ℚ) (u c : ℝ) : Prop where
  seed : Seed b F a c n 6
  nonneg : 0 ≤ (a:ℝ)
  small : (a:ℝ) < 1
  off_eq : off n u = a
  pos : positive b n = true

lemma Context.raw (h : Context b F n a u c) (j : Bool) {v : Fin n → ℕ} (hs : Shape v p)
    (hd : p.sum = 4 ∨ p.sum = 6) : At (rawBox b a n j p) (regular F u j v) := by
  have he : ∑ i, v i = p.sum := by
    have eq := hs.total Nat.cast
    simp only [Nat.cast_zero,mul_zero,add_zero,← Nat.cast_list_sum,← Nat.cast_sum] at eq
    exact_mod_cast eq
  have h₀ := h.seed n le_rfl (by omega) (by omega) j
  have hp : 0 < (b n j).lo := by
    have hh := of_decide_eq_true h.pos
    cases j; exact hh.1; exact hh.2
  have hc : c ≠ 0 := left_ne_zero_of_mul (ne_of_gt ((show 0 < (b n j).real.lo from
    Rat.cast_pos.mpr hp).trans_le h₀.1))
  have hx := run_sound h.nonneg h.small p.sum hs he.le
    (show Seed b F a c n (∑ i, v i) by
      intro m hm h₁ h₂; exact h.seed m hm (by omega) (by omega)) j
  unfold regular evaluate
  rw [h.off_eq,he]
  simpa only [rawBox,← div_eq_mul_inv,mul_div_mul_left _ _ hc] using hx.product (h₀.inv hp)

lemma up_sum (f : ℕ → ℝ) (v : Fin n → ℕ) (i : Fin n) :
    (∑ l, f (up v i l)) = (∑ l, f (v l)) + (f (v i+1)-f (v i)) := by
  have eq (l : Fin n) : f (up v i l) = f (v l) + if l = i then f (v i+1)-f (v i) else 0 := by
    by_cases h : l = i <;> simp [up,h]
  simp only [eq,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]

lemma Context.orbit (h : Context b F n a u c) (hn : 2 ≤ n) (j : Bool) (w : Fin 4 ↪ Fin n) :
    At (E (rawBox b a n j)) (eValue (regular F u j) w) ∧
    At (L n (rawBox b a n j)) (lValue (regular F u j) w) := by
  have h₂ : At (rawBox b a n j [2,2]) (pair (regular F u j) (w 0) (w 1) (w 0) (w 1)) := by
    apply h.raw j _ (by decide)
    refine ⟨by simp,fun f => ?_⟩
    simp only [up_sum]
    simp [up,w.injective.eq_iff]
    ring
  have h₁ : At (rawBox b a n j [2,1,1]) (pair (regular F u j) (w 0) (w 1) (w 0) (w 2)) := by
    apply h.raw j _ (by decide)
    refine ⟨by simp,fun f => ?_⟩
    simp only [up_sum]
    simp [up,w.injective.eq_iff]
    ring
  have h₀ : At (rawBox b a n j [1,1,1,1]) (pair (regular F u j) (w 0) (w 1) (w 2) (w 3)) := by
    apply h.raw j _ (by decide)
    refine ⟨by simp,fun f => ?_⟩
    simp only [up_sum]
    simp [up,w.injective.eq_iff]
    ring
  have he : At (E (rawBox b a n j)) (eValue (regular F u j) w) := by
    simpa only [E,eValue,Rat.cast_ofNat] using (h₂.sub (h₁.scale (a := 2) (by norm_num))).add h₀
  refine ⟨he,?_⟩
  have hv : (2:ℝ) ≤ n := by exact_mod_cast hn
  simpa only [L,lValue,Rat.cast_sub,Rat.cast_natCast,Rat.cast_ofNat] using
    he.add ((h₁.sub h₀).scale (a := n-2) (by push_cast; exact sub_nonneg.mpr hv))

lemma to_pattern (v : Fin n → ℕ) : ∃ p : Pattern, p.SortedGE ∧ (∀ i ∈ p, 0 < i) ∧
    (List.ofFn v).Perm (p ++ List.replicate (n-p.length) 0) := by
  let f := fun x : ℕ => decide (0 < x)
  let p := ((List.ofFn v).filter f).mergeSort (fun i j => decide (i ≥ j))
  let z := (List.ofFn v).filter fun x => !f x
  have e : (List.ofFn v).Perm (p ++ z) := (List.filter_append_perm f _).symm.trans
    ((List.mergeSort_perm _ _).symm.append_right z)
  have hl := e.length_eq
  rw [List.length_append,List.length_ofFn] at hl
  have hz : z = List.replicate (n-p.length) 0 := by
    rw [show n-p.length = z.length by omega]
    apply List.eq_replicate_of_mem
    intro x hx; simpa [f] using (List.mem_filter.mp hx).2
  refine ⟨p,List.sortedGE_mergeSort,?_,by rw [← hz]; exact e⟩
  intro x hx
  exact of_decide_eq_true (List.mem_filter.mp ((List.mergeSort_perm _ _).mem_iff.mp hx)).2

lemma Context.cubes (h : Context b F n a u c) (σ : Setoid (Slot 3)) :
    (Cost.select n (cubic b a n) σ).Contains (tangentQ (5/2) * block (n := n) (regular F u true) σ -
      block (n := n) (regular F u false) σ / 6) := by
  unfold block
  split
  · next hσ =>
    let A := hσ.choose
    obtain ⟨p,hs,hp,he⟩ := to_pattern (powers A)
    have hsum : p.sum = 6 := by
      have hh := he.sum_eq
      simpa [List.sum_ofFn,powers_sum,List.sum_replicate] using hh.symm
    have hz := shape_of_perm hp he
    have ha : Setoid.ker A = σ := hσ.choose_spec
    have eq := select_compatible n (cubic b a n) A p hs hp he
    rw [ha] at eq
    rw [eq]
    have hh := (tangent_at.2.product (h.raw true hz (Or.inr hsum))).sub
      ((h.raw false hz (Or.inr hsum)).scale (a := 1/6) (by norm_num))
    push_cast at hh
    rw [show ∀ z : ℝ, 1/6*z = z/6 from fun z => by ring] at hh
    exact hh
  · next hσ =>
    have he : ¬ ∃ p, represents n σ p := by
      rintro ⟨p,A,hA,_⟩; exact hσ ⟨A,hA⟩
    simp [Cost.select,he,Enclosure.Contains]

lemma Context.checks (h : Context b F n a u c) (hn : 2 ≤ n) (w : Fin 4 ↪ Fin n)
    (k : ℕ) (R Y Z δ rad : ℚ) :
    RegularChecks F (((data b a n R Y Z δ rad).choice w).input k δ) u := by
  obtain ⟨he,hl⟩ := h.orbit hn true w
  obtain ⟨he',hl'⟩ := h.orbit hn false w
  have h₁ := (tangent_at.1.product he).sub (he'.scale (a := 1/2) (by norm_num))
  have h₂ := (tangent_at.1.product hl).sub (hl'.scale (a := 1/2) (by norm_num))
  push_cast at h₁ h₂
  rw [show ∀ z : ℝ, 1/2*z = z/2 from fun z => by ring] at h₁ h₂
  constructor
  · exact h₁
  · exact h₂
  · exact h.cubes

theorem certified {s : JetBall.Starts} (h : Chain n (JetBall.panel N J a s))
    (ha : 0 ≤ a) (ha' : a < 1) (hn : 2 ≤ n) (hp : positive (normalized n a s) n = true)
    (w : Fin 4 ↪ Fin n) (k : ℕ) (R Y Z δ rad : ℚ) :
    Certified (fun F => RegularChecks F
      (((data (normalized n a s) a n R Y Z δ rad).choice w).input k δ)
      (1+((n:ℝ)-1)*a)) := by
  have h₀ : 0 ≤ (a:ℝ) := by exact_mod_cast ha
  have h₁ : (a:ℝ) < 1 := by exact_mod_cast ha'
  have h₂ : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  apply ledger h h₁
  intro F hb
  have he : off n (1+((n:ℝ)-1)*a) = a := by
    rw [off,add_sub_cancel_left,mul_div_cancel_left₀ _ (sub_pos.mpr h₂).ne']
  exact Context.checks ⟨hb,h₀,h₁,he,hp⟩ hn w k R Y Z δ rad

/-- Positive compositions with total at most `d`. At degree six only
the sorted compositions of exact weight six need be evaluated. -/
def patterns : ℕ → List Pattern
  | 0 => [[]]
  | d+1 => [] :: (patterns d).flatMap (fun p =>
    (List.range (d+1-p.sum)).map (fun i => (i+1)::p))

lemma patterns_mem (hp : ∀ i ∈ p, 0 < i) (h : p.sum ≤ n) : p ∈ patterns n := by
  induction n generalizing p with
  | zero =>
    have he : p = [] := by
      by_contra h₀
      exact (List.sum_pos p hp h₀).not_ge h
    simp [he,patterns]
  | succ n ih =>
    cases p with
    | nil => exact List.mem_cons_self
    | cons i p =>
      have hi := hp i List.mem_cons_self
      rw [List.sum_cons] at h
      refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨p,
        ih (fun x hx => hp x (List.mem_cons_of_mem _ hx)) (by omega),?_⟩)
      exact List.mem_map.mpr ⟨i-1,List.mem_range.mpr (by omega),by rw [Nat.sub_add_cancel hi]⟩

def encloses (x y : Box) := decide (x.lo ≤ y.lo ∧ y.hi ≤ x.hi)

lemma encloses_at {x y : Box} {z : ℝ} (h : encloses x y = true) (hy : At y z) : At x z := by
  obtain ⟨hl,hu⟩ := of_decide_eq_true h
  exact ⟨(Rat.cast_mono hl).trans hy.1,hy.2.trans (Rat.cast_mono hu)⟩

def accepts (n : ℕ) (a : ℚ) (b : BaseQ) (d : Cost.Data) : Bool :=
  decide (d.t = 5) && encloses d.e (orbits b a n E) && encloses d.ell (orbits b a n (L n)) &&
  (patterns 6).all fun p =>
    if p.sum = 6 ∧ p.SortedGE then encloses (d.cubic p) (cubic b a n p) else true

theorem rounded {s : JetBall.Starts} (h : Chain n (JetBall.panel N J a s))
    (ha : 0 ≤ a) (ha' : a < 1) (hn : 2 ≤ n) (hp : positive (normalized n a s) n = true)
    {d : Cost.Data} (hc : accepts n a (normalized n a s) d = true)
    (w : Fin 4 ↪ Fin n) (k : ℕ) :
    Certified (fun F => RegularChecks F ((d.choice w).input k d.δ) (1+((n:ℝ)-1)*a)) := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨ht,he⟩,hl⟩,hh⟩ := hc
  obtain ⟨es,hv,hcheck⟩ := certified h ha ha' hn hp w k d.R d.Y d.Z d.δ d.rad
  refine ⟨es,hv,fun f hf => ?_⟩
  have hf' := hcheck f hf
  constructor
  · simpa only [Choice.input,Cost.Data.choice,ht,At,data,Nat.cast_ofNat] using
      encloses_at he hf'.e
  · simpa only [Choice.input,Cost.Data.choice,ht,At,data,Nat.cast_ofNat] using
      encloses_at hl hf'.ell
  intro σ
  have hx := hf'.cubic σ
  dsimp only [Choice.input,Cost.Data.choice,data] at hx ⊢
  rw [ht]
  unfold Cost.select at hx ⊢
  split
  · next hs =>
    obtain ⟨A,_,hge,hpos,hperm⟩ := hs.choose_spec
    have hsum : hs.choose.sum = 6 := by
      have hz := hperm.sum_eq
      simpa [List.sum_ofFn,powers_sum,List.sum_replicate] using hz.symm
    have hch := List.all_eq_true.mp hh _ (patterns_mem hpos hsum.le)
    rw [ite_eq_left ⟨hsum,hge⟩] at hch
    rw [dite_eq_left hs] at hx
    exact encloses_at hch hx
  · next hs => rwa [dite_eq_right hs] at hx

end
end SphericalCovering.ChartMiddle.Regular
