module

public import ExteriorPlaneOps

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.FieldCost
open C16 C16.Ops PackedSigns Finset Polynomial

/-! Signed degree-nine Taylor models on the closed unit square. `word` is
Kronecker substitution, not an array: multiplication is one signed integer
product. `budget` bounds the unscaled polynomial mass, `err` the unscaled
error. Both are independent of the bit layout. -/
structure Jet where
  word : ℤ
  budget : ℕ
  err : ℕ

namespace Jet

def unit : ℕ := 2^64

theorem unit_pos : 0 < (unit : ℝ) := by exact_mod_cast (by decide : 0 < unit)

abbrev width := 319
abbrev Raw := Data 19 width
def raw (p : Jet) : Raw := ⟨10,10,p.budget,p.word⟩
def exactWord (d : Raw) : Jet := ⟨d.word,d.budget,0⟩

def const (z : ℤ) := exactWord (Data.monomial 0 0 (unit*z))
def x := exactWord (Data.monomial 1 0 unit)
def y := exactWord (Data.monomial 0 1 unit)

instance : Zero Jet := ⟨const 0⟩
instance : One Jet := ⟨const 1⟩
instance : Add Jet := ⟨fun p q => ⟨p.word+q.word,p.budget+q.budget,p.err+q.err⟩⟩
instance : Neg Jet := ⟨fun p => ⟨-p.word,p.budget,p.err⟩⟩
instance : Sub Jet := ⟨fun p q => ⟨p.word-q.word,p.budget+q.budget,p.err+q.err⟩⟩

def scale (p : Jet) (n : ℤ) : Jet := ⟨n*p.word,n.natAbs*p.budget,n.natAbs*p.err⟩
def inflate (p : Jet) (e : ℕ) : Jet := {p with err := p.err + e}

def sum : ℕ → (ℕ → Jet) → Jet
  | 0, _ => 0
  | n+1, f => sum n f + f n

def bound (p : Jet) : ℕ := p.raw.charge + p.err

/-- A signed intercept, with all nonconstant lanes (and any discrepancy
in the intercept) charged by the mass of the difference. -/
def lowerAt (p : Jet) (c : ℤ) : ℤ :=
  c - (p.raw - Data.monomial 0 0 c).charge - p.err

def lower (p : Jet) : ℤ :=
  p.lowerAt ((p.word + 2^width) % (radix width : ℤ) - 2^width)

def triangle : ℕ → ℕ
  | 0 => 0
  | j+1 => triangle j + radix width^(j*19)*ones width (10-j)

def lanes := triangle 10
def limit : ℕ := 2^111

/-- Decode an untrusted word. An invalid witness selects the zero
polynomial; the full residual against that polynomial is still charged. -/
def source (z : ℤ) : Jet :=
  if valid width (10*19) z (lanes*limit : ℕ) then ⟨z,10*19*limit,0⟩ else 0

/-- Round all low lanes in parallel with a common offset. Correctness
never assumes that the suggestion is rounded, or even close. -/
def suggest (bits : ℕ) (z : ℤ) : ℤ :=
  let bias := ones width (19*19) * (2^width + limit*2^bits + 2^(bits-1))
  let a := ((bias : ℤ) + z).toNat >>> bits
  ((a &&& (lanes*(2*limit-1)) : ℕ) : ℤ) - (lanes*limit : ℕ)

/-- The residual includes *all* lanes of the signed convolution, including
those discarded by the triangular mask. No absolute values are taken
before collecting like powers. -/
def compress (d : Raw) (den e : ℕ) (z : ℤ) : Jet :=
  let a := source z
  let loss := (d - a.raw.scale den).charge
  a.inflate ((e + loss + den - 1) / den)

instance : Mul Jet := ⟨fun p q =>
  let d := p.raw*q.raw
  let e := p.err*q.raw.charge + q.err*p.raw.charge + p.err*q.err
  compress d unit e (suggest 64 d.word)⟩

/-- Multiply by an arbitrary rational. The auxiliary dyadic quotient is
used only to choose a word; the residual uses the exact denominator. -/
def ratio (p : Jet) (n : ℤ) (d : ℕ) : Jet :=
  let k := (n * 2^112) / (d:ℤ)
  compress (p.raw.scale n) d (n.natAbs*p.err) (suggest 112 (k*p.word))

def inv (p : Jet) (z : ℤ) (cap : ℕ) : Jet :=
  let a := source z
  a.inflate (cap * (1-p*a).bound)

def invSqrt (p : Jet) (z : ℤ) (cap : ℕ) : Jet :=
  let a := source z
  a.inflate (cap * (1-p*(a*a)).bound)

noncomputable section

def Low (P : Plane) : Prop :=
  ∀ j i, 10 ≤ i+j → (P.coeff j).coeff i = 0

structure Represents (p : Jet) (P : Plane) : Prop where
  model : Models p.raw P
  low : Low P

/-- The stored coordinates are valid on the whole square. Values may
also depend on other constrained parameters, e.g. a Wallis seed. -/
def Holds (X Y : ℝ) (p : Jet) (v : ℝ) : Prop :=
  |X| ≤ 1 → |Y| ≤ 1 → ∃ P, Represents p P ∧ |(unit:ℝ)*v - Plane.atXY X Y P| ≤ p.err

variable {X Y a b : ℝ} {p q : Jet} {P Q : Plane}

private lemma triangle_eq (m : ℕ) : triangle m =
    ∑ j ∈ range m, radix width^(j*19)*ones width (10-j) := by
  induction m with
  | zero => simp [triangle]
  | succ m ih => rw [triangle,ih,sum_range_succ]

private lemma lanes_eq : lanes*limit = natural width (10*19)
    (fun i => if i%19+i/19 < 10 then limit else 0) := by
  rw [lanes,triangle_eq,sum_mul,natural,Plane.blocks]
  refine sum_congr rfl fun j _ => ?_
  rw [ones_eq,mul_sum,sum_mul]
  refine (sum_congr rfl ?_).trans (sum_subset (range_mono (by omega : 10-j ≤ 19)) ?_)
  · intro i hi
    have hi' := mem_range.mp hi
    rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega : i < 19),
      Nat.add_mul_div_right _ _ (by decide : 0 < 19),Nat.div_eq_of_lt (by omega : i < 19),
      ite_eq_left (by omega : i+(0+j) < 10),pow_add,mul_comm (radix width^i)]
  · intro i hi hn
    have hi' := mem_range.mp hi
    have := mt mem_range.mpr hn
    rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hi',Nat.add_mul_div_right _ _ (by decide : 0 < 19),
      Nat.div_eq_of_lt hi',ite_eq_right (by omega : ¬i+(0+j) < 10),mul_zero]

private lemma represents_mono (i j : ℕ) (z : ℤ) (h : i+j < 10) :
    Represents (exactWord (Data.monomial i j z)) ((z:Plane) * C Polynomial.X ^ i * Polynomial.X ^ j) := by
  have hp := Models.monomial (stride := 19) (w := width) i j z
  refine ⟨⟨⟨hp.box.hy.trans_le (by change j+1 ≤ 10; omega),?_⟩,hp.mass,hp.word⟩,?_⟩
  · intro k _
    by_cases hk : k < j+1
    · exact (hp.box.hx k hk).trans_le (by change i+1 ≤ 10; omega)
    rw [coeff_eq_zero_of_natDegree_lt (hp.box.hy.trans_le (not_lt.mp hk)),natDegree_zero]
    exact (by decide : 0 < 10)
  · intro k l hkl
    by_cases hk : k < j+1
    · exact coeff_eq_zero_of_natDegree_lt ((hp.box.hx k hk).trans_le (by change i+1 ≤ l; omega))
    rw [coeff_eq_zero_of_natDegree_lt (hp.box.hy.trans_le (not_lt.mp hk)),coeff_zero]

private lemma represents_zero : Represents 0 0 := by
  simpa using! represents_mono 0 0 (unit*0) (by decide)

private lemma represents_source (z : ℤ) : ∃ P, Represents (source z) P ∧ (source z).err = 0 := by
  unfold source
  split
  · rename_i h
    rw [lanes_eq] at h
    have ht : 2*limit < 2^width :=
      lt_of_eq_of_lt (pow_succ' (2:ℕ) 111).symm (Nat.pow_lt_pow_right (by decide) (by decide))
    obtain ⟨f,he,hf⟩ := valid_box (fun _ _ => by
      split
      · exact ht
      · rw [mul_zero]; exact Nat.two_pow_pos _) h
    let P := Plane.of_coeff 10 19 f
    have hp := Plane.box_of_coeff f (by decide : 0 < 10) (by decide : 0 < 19)
    have hc (j i : ℕ) (hj : j < 10) (hi : i < 19) :
        |(P.coeff j).coeff i| ≤ ((if i+j < 10 then limit else 0 : ℕ) : ℤ) := by
      have hb := hf (j*19+i) (by omega)
      rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hi,Nat.mul_comm j 19,
        Nat.mul_add_div (by decide : 0 < 19),
        Nat.div_eq_of_lt hi,add_zero,Nat.mul_comm 19 j] at hb
      rw [show P = Plane.of_coeff 10 19 f from rfl,Plane.coeff_of_coeff f hj hi]
      exact hb
    have hl : Low P := by
      intro j i hij
      by_cases hj : j < 10
      · by_cases hi : i < 19
        · have := hc j i hj hi
          rw [ite_eq_right (not_lt.mpr hij),Nat.cast_zero] at this
          exact abs_nonpos_iff.mp this
        exact coeff_eq_zero_of_natDegree_lt ((hp.hx j hj).trans_le (not_lt.mp hi))
      rw [coeff_eq_zero_of_natDegree_lt (hp.hy.trans_le (not_lt.mp hj)),coeff_zero]
    refine ⟨P,⟨⟨⟨hp.hy,?_⟩,?_,?_⟩,hl⟩,rfl⟩
    · intro j _
      change (P.coeff j).natDegree < 10
      rw [Nat.lt_iff_le_pred (by decide : 0 < 10),natDegree_le_iff_coeff_eq_zero]
      exact fun i hi => hl j i (by omega)
    · rw [Plane.mass_eq_sum hp,Plane.blocks]
      calc
        _ ≤ ∑ _j ∈ range 10, ∑ _i ∈ range 19, (limit:ℤ) := by
          refine sum_le_sum fun j hj => sum_le_sum fun i hi => ?_
          rw [Plane.lane_eq _ (mem_range.mp hi)]
          apply (hc j i (mem_range.mp hj) (mem_range.mp hi)).trans
          split <;> simp
        _ = ((10*19*limit:ℕ):ℤ) := by simp; ring
    · exact he.trans (Plane.encode_of_coeff width f (by decide : 0 < 10) (by decide : 0 < 19)).symm
  · exact ⟨0,represents_zero,rfl⟩

private lemma abs_eval (hX : |X| ≤ 1) (hY : |Y| ≤ 1) (P : Plane) :
    |Plane.atXY X Y P| ≤ (Plane.mass P : ℝ) := by
  change |eval₂ (eval₂RingHom (Int.castRingHom ℝ) X) Y P| ≤ _
  rw [eval₂_eq_sum,Plane.mass,sum_def,sum_def,Int.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul,abs_pow]
  apply (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hY)).trans
  change |eval₂ (Int.castRingHom ℝ) X (P.coeff j)| ≤ _
  rw [eval₂_eq_sum,sum_def,sum_def,Int.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul,abs_pow,Int.cast_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hX)

private lemma charge_eval {d : Raw} (hp : Models d P) (hX : |X| ≤ 1) (hY : |Y| ≤ 1) :
    |Plane.atXY X Y P| ≤ (d.charge:ℝ) := by
  apply (abs_eval hX hY P).trans
  suffices Plane.mass P ≤ (d.charge:ℤ) by exact_mod_cast this
  unfold Data.charge
  dsimp only
  split
  · rename_i hc
    split
    · rename_i h
      rw [hp.word] at h ⊢
      refine Plane.check_mass ⟨hp.box.hy,fun j hj => (hp.box.hx j hj).trans_le hc.1⟩ ?_ h
      intro j _ i _
      apply lt_of_le_of_lt (add_le_add le_rfl ((Plane.coeff_le_mass P j i).trans hp.mass))
      exact_mod_cast hc.2
    · exact hp.mass
  · exact hp.mass

private lemma ceil_bound (e d : ℕ) (hd : 0 < d) :
    (e:ℝ) ≤ (d:ℝ)*(((e+d-1)/d : ℕ):ℝ) := by
  have hm := Nat.div_add_mod (e+d-1) d
  have hl := Nat.mod_lt (e+d-1) hd
  exact_mod_cast (by omega : e ≤ d*((e+d-1)/d))

private lemma compressed {d : Raw} (hp : Models d P) (hX : |X| ≤ 1) (hY : |Y| ≤ 1)
    {n e : ℕ} (hn : 0 < n) (z : ℤ)
    (he : |(n:ℝ)*((unit:ℝ)*a) - Plane.atXY X Y P| ≤ e) :
    ∃ Q, Represents (compress d n e z) Q ∧
      |(unit:ℝ)*a - Plane.atXY X Y Q| ≤ (compress d n e z).err := by
  obtain ⟨Q,hq,hz⟩ := represents_source z
  refine ⟨Q,⟨hq.model,hq.low⟩,?_⟩
  let loss := (d - (source z).raw.scale n).charge
  have hr := charge_eval (hp.sub (hq.model.scale n)) hX hY
  rw [map_sub,map_mul,map_intCast,Int.cast_natCast] at hr
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  change _ ≤ (((source z).err + (e+loss+n-1)/n : ℕ):ℝ)
  rw [hz,zero_add]
  apply le_of_mul_le_mul_left _ hn'
  conv => lhs; lhs; rw [← abs_of_pos hn']
  rw [← abs_mul,mul_sub]
  apply (abs_sub_le _ (Plane.atXY X Y P) _).trans
  apply (add_le_add he hr).trans
  simpa only [Nat.cast_add] using ceil_bound (e+loss) n hn

namespace Holds

theorem const (z : ℤ) : Holds X Y (Jet.const z) (z:ℝ) := by
  intro _ _
  refine ⟨_,represents_mono 0 0 (unit*z) (by decide),?_⟩
  simp

theorem zero : Holds X Y 0 0 := by
  simpa only [Int.cast_zero] using! (const (X := X) (Y := Y) 0)

theorem one : Holds X Y 1 1 := by
  simpa only [Int.cast_one] using! (const (X := X) (Y := Y) 1)

theorem x : Holds X Y Jet.x X := by
  intro _ _
  refine ⟨_,represents_mono 1 0 unit (by decide),?_⟩
  have h : Plane.atXY X Y (C Polynomial.X) = X := by
    change eval₂ (eval₂RingHom (Int.castRingHom ℝ) X) Y (C Polynomial.X) = _
    rw [eval₂_C]
    exact eval₂_X _ _
  simp [h]

theorem y : Holds X Y Jet.y Y := by
  intro _ _
  refine ⟨_,represents_mono 0 1 unit (by decide),?_⟩
  have h : Plane.atXY X Y Polynomial.X = Y :=
    eval₂_X (eval₂RingHom (Int.castRingHom ℝ) X) Y
  simp [h]

theorem add (hp : Holds X Y p a) (hq : Holds X Y q b) : Holds X Y (p+q) (a+b) := by
  intro hX hY
  obtain ⟨P,hP,h₁⟩ := hp hX hY
  obtain ⟨Q,hQ,h₂⟩ := hq hX hY
  refine ⟨P+Q,⟨hP.model.add hQ.model,fun j i h => ?_⟩,?_⟩
  · rw [coeff_add,coeff_add,hP.low j i h,hQ.low j i h,add_zero]
  change _ ≤ ((p.err+q.err:ℕ):ℝ)
  rw [map_add,mul_add,add_sub_add_comm,Nat.cast_add]
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

theorem neg (hp : Holds X Y p a) : Holds X Y (-p) (-a) := by
  intro hX hY
  obtain ⟨P,hP,h⟩ := hp hX hY
  refine ⟨-P,⟨hP.model.neg,fun j i hi => ?_⟩,?_⟩
  · rw [coeff_neg,coeff_neg,hP.low j i hi,neg_zero]
  rw [map_neg,mul_neg,neg_sub_neg,abs_sub_comm]
  exact h

theorem sub (hp : Holds X Y p a) (hq : Holds X Y q b) : Holds X Y (p-q) (a-b) := by
  have he : p-q = p + -q := by
    change Jet.mk (p.word-q.word) _ _ = Jet.mk (p.word + -q.word) _ _
    rw [sub_eq_add_neg]
    rfl
  rw [he,sub_eq_add_neg]
  exact hp.add hq.neg

theorem scale (hp : Holds X Y p a) (n : ℤ) : Holds X Y (p.scale n) ((n:ℝ)*a) := by
  intro hX hY
  obtain ⟨P,hP,h⟩ := hp hX hY
  refine ⟨(n:Plane)*P,⟨hP.model.scale n,fun j i hi => ?_⟩,?_⟩
  · rw [coeff_intCast_mul,coeff_intCast_mul,hP.low j i hi,mul_zero]
  change _ ≤ ((n.natAbs*p.err:ℕ):ℝ)
  rw [map_mul,map_intCast,mul_left_comm,← mul_sub,abs_mul,Nat.cast_mul,Nat.cast_natAbs,Int.cast_abs]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

theorem ratio (hp : Holds X Y p a) (n : ℤ) {d : ℕ} (hd : 0 < d) :
    Holds X Y (p.ratio n d) ((n:ℝ)*a/d) := by
  intro hX hY
  obtain ⟨P,hP,h⟩ := hp hX hY
  refine compressed (hP.model.scale n) hX hY hd _ ?_
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [mul_left_comm,mul_div_cancel₀ _ hd'.ne',map_mul,map_intCast,mul_left_comm,← mul_sub,
    abs_mul,Nat.cast_mul,Nat.cast_natAbs,Int.cast_abs]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

theorem inflate (hp : Holds X Y p a) {e : ℕ} (he : |b-a| ≤ (e:ℝ)/unit) :
    Holds X Y (p.inflate e) b := by
  intro hX hY
  obtain ⟨P,hP,h⟩ := hp hX hY
  refine ⟨P,⟨hP.model,hP.low⟩,?_⟩
  change _ ≤ ((p.err+e:ℕ):ℝ)
  rw [Nat.cast_add,add_comm]
  apply (abs_sub_le _ ((unit:ℝ)*a) _).trans
  rw [← mul_sub,abs_mul,abs_of_pos unit_pos,mul_comm]
  exact add_le_add ((le_div_iff₀ unit_pos).mp he) h

theorem sum (n : ℕ) {f : ℕ → Jet} {g : ℕ → ℝ} (h : ∀ i < n, Holds X Y (f i) (g i)) :
    Holds X Y (Jet.sum n f) (∑ i ∈ range n, g i) := by
  induction n with
  | zero => rw [Jet.sum,sum_range_zero]; exact zero
  | succ n ih =>
    rw [Jet.sum,sum_range_succ]
    exact (ih (fun i hi => h i (by omega))).add (h n (by omega))

theorem mul (hp : Holds X Y p a) (hq : Holds X Y q b) : Holds X Y (p*q) (a*b) := by
  intro hX hY
  obtain ⟨P,hP,h₁⟩ := hp hX hY
  obtain ⟨Q,hQ,h₂⟩ := hq hX hY
  refine compressed (hP.model.mul hQ.model) hX hY (by decide : 0 < unit)
    (suggest 64 (p.raw*q.raw).word) (e := p.err*q.raw.charge + q.err*p.raw.charge + p.err*q.err) ?_
  rw [map_mul]
  push_cast
  let u := Plane.atXY X Y P
  let v := Plane.atXY X Y Q
  let U := (unit:ℝ)
  have he : U*(U*(a*b))-u*v = ((U*a-u)*v + (U*b-v)*u) + (U*a-u)*(U*b-v) := by ring
  rw [he]
  apply (abs_add_le _ _).trans
  refine add_le_add ((abs_add_le _ _).trans ?_) ?_
  · rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul h₁ (charge_eval hQ.model hX hY) (abs_nonneg _) (Nat.cast_nonneg _))
      (mul_le_mul h₂ (charge_eval hP.model hX hY) (abs_nonneg _) (Nat.cast_nonneg _))
  · rw [abs_mul]
    exact mul_le_mul h₁ h₂ (abs_nonneg _) (Nat.cast_nonneg _)

theorem abs_le (hp : Holds X Y p a) (hX : |X| ≤ 1) (hY : |Y| ≤ 1) :
    |a| ≤ (p.bound:ℝ)/unit := by
  obtain ⟨P,hP,h⟩ := hp hX hY
  rw [le_div_iff₀ unit_pos,mul_comm,← abs_of_pos unit_pos,← abs_mul,bound,Nat.cast_add,add_comm]
  have ht := abs_sub_le ((unit:ℝ)*a) (Plane.atXY X Y P) 0
  rw [sub_zero,sub_zero] at ht
  exact ht.trans (add_le_add h (charge_eval hP.model hX hY))

theorem lowerAt_le (hp : Holds X Y p a) (hX : |X| ≤ 1) (hY : |Y| ≤ 1) (c : ℤ) :
    (p.lowerAt c:ℝ)/unit ≤ a := by
  obtain ⟨P,hP,h⟩ := hp hX hY
  have hr := charge_eval (hP.model.sub (Models.monomial 0 0 c)) hX hY
  rw [map_sub,pow_zero,pow_zero,mul_one,mul_one,map_intCast] at hr
  rw [lowerAt,div_le_iff₀ unit_pos,Int.cast_sub,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,mul_comm a]
  exact (sub_le_sub_right (sub_le_comm.mp (abs_sub_le_iff.mp hr).2) _).trans
    (sub_le_comm.mp (abs_sub_le_iff.mp h).2)

theorem lower_le (hp : Holds X Y p a) (hX : |X| ≤ 1) (hY : |Y| ≤ 1) :
    (p.lower:ℝ)/unit ≤ a :=
  hp.lowerAt_le hX hY ((p.word + 2^width) % (radix width : ℤ) - 2^width)

theorem source (z : ℤ) : ∃ v, Holds X Y (Jet.source z) v := by
  obtain ⟨P,hP,hz⟩ := represents_source z
  refine ⟨Plane.atXY X Y P/unit,fun _ _ => ⟨P,hP,?_⟩⟩
  rw [mul_div_cancel₀ _ unit_pos.ne',sub_self,abs_zero,hz,Nat.cast_zero]

theorem inv (hp : Holds X Y p a) (z : ℤ) {cap : ℕ} (ha : a ≠ 0)
    (hb : |1/a| ≤ (cap:ℝ)) : Holds X Y (p.inv z cap) (1/a) := by
  obtain ⟨c,hc⟩ := source (X := X) (Y := Y) z
  intro hX hY
  refine hc.inflate (e := cap * (1-p*Jet.source z).bound) ?_ hX hY
  have he : 1/a-c = (1/a)*(1-a*c) := by field_simp
  rw [he,abs_mul,Nat.cast_mul,mul_div_assoc]
  exact mul_le_mul hb ((one.sub (hp.mul hc)).abs_le hX hY) (abs_nonneg _) (Nat.cast_nonneg _)

private lemma sqrt_defect {r c : ℝ} (hr : 0 < r) (he : a*r^2 = 1) (hc : 0 ≤ c) :
    |r-c| ≤ r*|1-a*(c*c)| := by
  apply le_of_mul_le_mul_left _ hr
  have hid : (r+c)*(r-c) = r*r*(1-a*(c*c)) := by
    linear_combination c^2*he
  calc
    _ ≤ (r+c)*|r-c| := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hc) (abs_nonneg _)
    _ = r*(r*|1-a*(c*c)|) := by
      rw [← abs_of_pos (add_pos_of_pos_of_nonneg hr hc),← abs_mul,hid,abs_mul,
        abs_of_pos (mul_pos hr hr),mul_assoc]

theorem invSqrt (hp : Holds X Y p a) (z : ℤ) {cap : ℕ} (ha : 0 < a)
    (hb : Real.sqrt (1/a) ≤ (cap:ℝ)) (hz : 0 ≤ (Jet.source z).lower) :
    Holds X Y (p.invSqrt z cap) (Real.sqrt (1/a)) := by
  obtain ⟨c,hc⟩ := source (X := X) (Y := Y) z
  intro hX hY
  have hz' : 0 ≤ ((Jet.source z).lower:ℝ) := by exact_mod_cast hz
  have hc₀ : 0 ≤ c := (div_nonneg hz' unit_pos.le).trans (hc.lower_le hX hY)
  have hr := Real.sqrt_pos.mpr (one_div_pos.mpr ha)
  have he : a*Real.sqrt (1/a)^2 = 1 := by
    rw [Real.sq_sqrt (one_div_pos.mpr ha).le,mul_div_cancel₀ _ ha.ne']
  refine hc.inflate (e := cap * (1-p*(Jet.source z*Jet.source z)).bound) ?_ hX hY
  rw [Nat.cast_mul,mul_div_assoc]
  exact (sqrt_defect hr he hc₀).trans
    (mul_le_mul hb ((one.sub (hp.mul (hc.mul hc))).abs_le hX hY) (abs_nonneg _) (Nat.cast_nonneg _))

end Holds
end
end Jet
end SphericalCovering.AngularLoss.Exterior.FieldCost
