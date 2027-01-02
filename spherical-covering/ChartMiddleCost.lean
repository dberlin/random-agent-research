module

public import ChartMiddleCostPower
public import ChartMiddleRows
public import ChartCompress

@[expose] public section
namespace SphericalCovering.ChartMiddle.Cost
open Real ChartGaussian ChartGaussian.Dirichlet ChartGaussian.Envelope ChartGaussian.Inversion
open ChartGaussian.TestData

variable {n k j N : ℕ} {s : Five Witness}

/-- Endpoint arithmetic uses signed integer multiplicities before taking
magnitudes. In particular a negative coefficient reverses the endpoints. -/
def signed (f : Pattern → Box) (t : Terms) : Box :=
  ⟨(t.map fun a => min ((f a.2).lo*a.1) ((f a.2).hi*a.1)).sum,
   (t.map fun a => max ((f a.2).lo*a.1) ((f a.2).hi*a.1)).sum⟩

def mag (f : Pattern → Box) (t : Terms) := max 0 (max (-(signed f t).lo) (signed f t).hi)

lemma signed_real (f : Pattern → Box) (t : Terms) :
    (signed f t).real = contract (fun p => (f p).real) t := by
  unfold signed contract endpoint Box.real
  simp [Function.comp_def]

/-- `R` is the proposed radius. `Y`, `Z` round up the row endpoint and
square-root factor of the second cubic; `rad` rounds up the radial factor. -/
structure Data where
  R : ℚ
  Y : ℚ
  Z : ℚ
  δ : ℚ
  rad : ℚ
  t : ℕ
  e : Box
  ell : Box
  cubic : Pattern → Box

def rt : ℚ := 14142135623730951/10000000000000000

def Data.entry (d : Data) (n k : ℕ) := min d.R (((n:ℚ)-k+n*d.δ)/((n:ℚ)-1))

def priceQ (R m y z : ℚ) : Row k → ℚ
  | .c1 => 2*m
  | .c2 => y*z
  | .c3 => R*y*y^2
  | .c4 => 2*rt*R
  | .c5 => rt*R*y^2
  | .h1 => 2*m^2
  | .h2 => rt*m*R*y
  | .h3 => R^2+m^2
  | .h4 => R^2
  | .h5 => 2*R^2*y
  | .h6 | .h7 => R^2*y^2
  | .h8 | .h13 => 4*R^2
  | .h9 => R^2*y
  | .h10 | .h14 => 2*R^2*y^2
  | .h11 | .h15 => R^2*(y^2)^2
  | .h12 => rt*R^2*y*y^2

def totalQ {l : ℕ} (d : Data) (n k : ℕ) (f : Pattern → Box) (t : Table l) :=
  ((t.map fun a => (a.2.1:ℚ) * mag f a.2.2 *
    priceQ d.R (d.entry n k) d.Y d.Z a.1).sum) / 2^l

def Data.lead (d : Data) (N j : ℕ) :=
  let a := ((j:ℚ)/N)^2
  d.e.lo*(1-a)+d.ell.lo*a

def radialSq (n k : ℕ) (δ : ℚ) :=
  let v := (n:ℚ)
  (v*(v+2)*(v+4)*(v+6)*(v/k)^4)^2 * (1+(v-k)/((v+1)*k))^n /
    (1-v*δ/k)^(n+8)

def valid (n k N j : ℕ) (s : Five Witness) (d : Data) : Bool :=
  decide (0 < k ∧ k ≤ n ∧ n*d.δ < k ∧ 0 ≤ d.R ∧ 0 ≤ d.entry n k ∧
    0 ≤ d.Y ∧ ((n:ℚ)-2)*((j+1:ℕ)/N:ℚ)^2 ≤ d.Y^2 ∧
    0 ≤ d.Z ∧ (1-4/(n:ℚ))*d.R^2+(d.entry n k)^2 ≤ d.Z^2 ∧
    0 ≤ d.rad ∧ radialSq n k d.δ ≤ d.rad^2 ∧
    d.rad*totalQ d n k (poly n (hats s)) t4 + totalQ d n k d.cubic t3 <
      min (d.lead N j) (d.lead N (j+1)))

noncomputable section
open scoped Classical

/-- The partition is only used to select its sorted list of nonzero
multiplicities. The witness does not depend on a labelling of its blocks. -/
def represents (n : ℕ) (σ : Setoid (Slot 3)) (p : Pattern) : Prop :=
  ∃ a : Label 3 n, Setoid.ker a = σ ∧ p.SortedGE ∧ (∀ i ∈ p, 0 < i) ∧
    (List.ofFn (powers a)).Perm (p ++ List.replicate (n-p.length) 0)

def select (n : ℕ) (f : Pattern → Box) (σ : Setoid (Slot 3)) : Enclosure :=
  if h : ∃ p, represents n σ p then (f h.choose).real else ⟨0,0⟩

lemma select_compatible (n : ℕ) (f : Pattern → Box) :
    Compatible n (select n f) (fun p => (f p).real) := by
  intro a p hs hp hm
  have h : ∃ p, represents n (Setoid.ker a) p := ⟨p,a,rfl,hs,hp,hm⟩
  obtain ⟨b,hb,hs',hp',hm'⟩ := h.choose_spec
  have eq := hm'.symm.trans ((powers_perm hb).trans hm)
  have strip (t : Pattern) (ht : ∀ i ∈ t, 0 < i) :
      (t ++ List.replicate (n-t.length) 0).filter (fun i => decide (0 < i)) = t := by
    have h₁ : t.filter (fun i => decide (0 < i)) = t := List.filter_eq_self.mpr
      fun i hi => decide_eq_true (ht i hi)
    simp [h₁]
  have he := eq.filter (fun i => decide (0 < i))
  rw [strip _ hp',strip _ hp] at he
  rw [select,dite_eq_left h,he.eq_of_pairwise (fun _ _ _ _ h₁ h₂ => le_antisymm h₂ h₁)
    hs'.pairwise hs.pairwise]

def Data.choice (d : Data) (a : Fin 4 ↪ Fin n) : Choice n :=
  ⟨d.t,a,d.e.real,d.ell.real,select n d.cubic⟩

def Data.band (d : Data) (a : Fin 4 ↪ Fin n) (k N j : ℕ) (s : Five Witness) :=
  (d.choice a).band k N j d.δ d.R s

variable {d : Data} {y : ℝ}

structure Upper (n k : ℕ) (d : Data) (y : ℝ) : Prop where
  R : 0 ≤ (d.R:ℝ)
  m : 0 ≤ (d.entry n k:ℝ)
  row : 0 ≤ y
  Y : y ≤ d.Y
  Z : √((1-4/(n:ℝ))*(d.R:ℝ)^2+(d.entry n k:ℝ)^2) ≤ d.Z

lemma Upper.cost {l : ℕ} (u : Upper n k d y) (i : Row l) :
    0 ≤ i.cost n d.R (d.entry n k) y ∧
    i.cost n d.R (d.entry n k) y ≤ (priceQ d.R (d.entry n k) d.Y d.Z i:ℝ) := by
  have h₂ : √2 ≤ (rt:ℝ) := Real.sqrt_le_iff.mpr (by norm_num [rt])
  have hr := u.R
  have hm := u.m
  have hy := u.row
  have hY := u.Y
  have hZ := u.Z
  have ht := (sqrt_nonneg _).trans h₂
  have h₁ := hy.trans hY
  cases i <;> simp only [Row.cost,priceQ] <;> push_cast <;>
    constructor <;> first | positivity | gcongr

lemma Upper.total {l : ℕ} (u : Upper n k d y) (f : Pattern → Box) (t : Table l) :
    sum n d.R (d.entry n k) y (fun p => (f p).real) t ≤ (totalQ d n k f t:ℝ) := by
  unfold sum totalQ
  push_cast
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [List.map_map,Function.comp_def]
  apply List.sum_le_sum
  intro a _
  have h := u.cost a.1
  have hv : magnitude (contract (fun p => (f p).real) a.2.2) ≤ (mag f a.2.2:ℝ) := by
    rw [← signed_real,mag,magnitude,Box.real]; push_cast; exact le_max_right _ _
  push_cast
  exact mul_le_mul (mul_le_mul_of_nonneg_left hv (by positivity)) h.2 h.1
    (mul_nonneg (by positivity) (by unfold mag; push_cast; exact le_max_left _ _))

lemma radial {δ : ℝ} (hk : 0 < (k:ℝ)) (hn : (k:ℝ) ≤ n) (hd : n*δ < k) :
    let a := 1+((n:ℝ)-k)/(((n:ℝ)+1)*k)
    let b := 1-n*δ/k
    (risingEight n*((n:ℝ)/k)^4*a^((n:ℝ)/2)*b^(-((n:ℝ)/2+4)))^2 =
      (risingEight n*((n:ℝ)/k)^4)^2*a^n/b^(n+8) := by
  intro a b
  have ha : 0 < a := add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (sub_nonneg.mpr hn) (by positivity))
  have hb : 0 < b := sub_pos.mpr ((div_lt_one hk).mpr hd)
  have e : (a^((n:ℝ)/2))^2 = a^n := by
    rw [sq,← Real.rpow_add ha,add_halves,Real.rpow_natCast]
  have f : (b^(-((n:ℝ)/2+4)))^2 = (b^(n+8))⁻¹ := by
    rw [sq,← Real.rpow_add hb,show -((n:ℝ)/2+4) + -((n:ℝ)/2+4) = -((n+8:ℕ):ℝ) by push_cast; ring,
      Real.rpow_neg hb.le,Real.rpow_natCast]
  rw [mul_pow,mul_pow,e,f,div_eq_mul_inv _ (b^(n+8))]

/-- Numerical result before replacing the finite census by the partition-lattice sum. -/
def Compressed (d : Data) (a : Fin 4 ↪ Fin n) (k N j : ℕ) (s : Five Witness) : Prop :=
  let b := d.band a k N j s
  b.input.radialFactor * sum n b.R b.m b.y (fun p => (poly n (hats s) p).real) t4 +
    sum n b.R b.m b.y (fun p => (d.cubic p).real) t3 < min (b.second b.a) (b.second b.b)

lemma entry_cast (d : Data) (n k : ℕ) : (d.entry n k:ℝ) =
    min (d.R:ℝ) (((n:ℝ)-k+n*d.δ)/((n:ℝ)-1)) := by unfold Data.entry; push_cast; rfl

theorem sound (h : valid n k N j s d = true) (hn : 8 ≤ n) (a : Fin 4 ↪ Fin n) :
    Compressed d a k N j s := by
  simp only [valid,decide_eq_true_eq] at h
  obtain ⟨hk,hkn,hd,hr,hm,hy,hy',hz,hz',hf,hf',hcmp⟩ := h
  have hp : (2:ℝ) < n := by exact_mod_cast (show 2 < n by omega)
  replace hz' := Rat.cast_le (K := ℝ) |>.mpr hz'
  replace hy' := Rat.cast_le (K := ℝ) |>.mpr hy'
  push_cast at hz' hy'
  have u : Upper n k d (edge n N (j+1)) := by
    refine ⟨by exact_mod_cast hr,by exact_mod_cast hm,by unfold edge; positivity,?_,
      sqrt_le_iff.mpr ⟨by exact_mod_cast hz,hz'⟩⟩
    apply le_of_sq_le_sq _ (by exact_mod_cast hy)
    rw [edge,mul_div_assoc,mul_pow,sq_sqrt (sub_nonneg.mpr hp.le)]
    push_cast
    exact hy'
  have hh : 0 < (k:ℝ) := by exact_mod_cast hk
  have hi : (k:ℝ) ≤ n := by exact_mod_cast hkn
  have hd' : n*(d.δ:ℝ) < k := by exact_mod_cast hd
  let b := d.band a k N j s
  have hb : b.m = (d.entry n k:ℝ) := (entry_cast _ _ _).symm
  have hr₀ : 0 ≤ b.input.radialFactor := by
    change 0 ≤ risingEight n*((n:ℝ)/k)^4*(1+((n:ℝ)-k)/(((n:ℝ)+1)*k))^((n:ℝ)/2)*
      (1-n*(d.δ:ℝ)/k)^(-((n:ℝ)/2+4))
    have h₁ := sub_nonneg.mpr hi
    have h₂ := sub_pos.mpr ((div_lt_one hh).mpr hd')
    unfold risingEight; positivity
  have hrad : b.input.radialFactor ≤ (d.rad:ℝ) := by
    apply le_of_sq_le_sq _ (by exact_mod_cast hf)
    rw [show b.input.radialFactor ^ 2 = _ from radial hh hi hd']
    unfold risingEight
    replace hf' := Rat.cast_le (K := ℝ) |>.mpr hf'
    dsimp only [radialSq] at hf'
    push_cast at hf'
    exact hf'
  have h₁ := u.total (poly n (hats s)) t4
  have h₂ := u.total d.cubic t3
  have h₃ : 0 ≤ (totalQ d n k (poly n (hats s)) t4:ℝ) := by
    unfold totalQ
    push_cast
    apply div_nonneg _ (by positivity)
    simp only [List.map_map,Function.comp_def]
    apply List.sum_nonneg
    intro v hv
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hv
    push_cast
    exact mul_nonneg (mul_nonneg (by positivity) (by unfold mag; push_cast; exact le_max_left _ _))
      ((u.cost v.1).1.trans (u.cost v.1).2)
  unfold Compressed
  change b.input.radialFactor * sum n b.R b.m b.y _ t4 + sum n b.R b.m b.y _ t3 < _
  rw [hb]
  refine lt_of_le_of_lt (add_le_add ((mul_le_mul_of_nonneg_left h₁ hr₀).trans
    (mul_le_mul_of_nonneg_right hrad h₃)) h₂) ?_
  have hc := Rat.cast_lt (K := ℝ) |>.mpr hcmp
  unfold Data.lead at hc
  push_cast at hc
  simpa only [Band.second,Data.band,Choice.band,Choice.input,Data.choice,Box.real,
    Nat.cast_add,Nat.cast_one] using hc

/-- Transfer the checked signed rows to the full partition lattice. -/
theorem comparison (h : valid n k N j s d = true) (hn : 8 ≤ n) (a : Fin 4 ↪ Fin n) :
    let b := d.band a k N j s
    b.input.radialFactor * b.quartic + b.cubic < min (b.second b.a) (b.second b.b) := by
  have hs := sound h hn a
  simp only [valid,decide_eq_true_eq] at h
  obtain ⟨hk,hkn,hd,hr,hm,_⟩ := h
  intro b
  have hR : 0 ≤ b.R := by change 0 ≤ (d.R:ℝ); exact_mod_cast hr
  have hM : 0 ≤ b.m := by
    rw [show b.m = _ from (entry_cast d n k).symm]; exact_mod_cast hm
  have hY : 0 ≤ b.y := by change 0 ≤ edge n N (j+1); unfold edge; positivity
  have hrad : 0 ≤ b.input.radialFactor := by
    have hh : 0 < (k:ℝ) := by exact_mod_cast hk
    have hi : (k:ℝ) ≤ n := by exact_mod_cast hkn
    have hd' : n*(d.δ:ℝ) < k := by exact_mod_cast hd
    have h₁ := sub_nonneg.mpr hi
    have h₂ := sub_pos.mpr ((div_lt_one hh).mpr hd')
    dsimp only [radialFactor,risingEight,b,Data.band,Choice.band,Choice.input]
    positivity
  exact lt_of_le_of_lt (add_le_add
    (mul_le_mul_of_nonneg_left (budget4 hn hR hM hY (quartic_compatible n s)) hrad)
    (budget3 (by omega) hR hM hY (select_compatible n d.cubic))) hs

end
end SphericalCovering.ChartMiddle.Cost
