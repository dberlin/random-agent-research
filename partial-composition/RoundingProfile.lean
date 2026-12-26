module
public import WeightedRounding
public import WeightedReal
public import WeightedComposition
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! The truncated profile of Theorem 1''.  Below the last retained dyadic
class we use a separate linear map in each coordinate. Its degree on a
power of order `e` is proportional to `e + n`, not to the maximum power
of that coordinate in the polynomial. -/
@[expose] public section
noncomputable section
namespace PartialComposition.RoundingProfile
open Weighted WeightedRounding Round Smooth Disk Form Finset
open scoped Classical

variable {Ω I J K : Type} {x : J → Ω → ℝ} {F : Field Ω I} {d m c n : ℕ}

/-! Use larger circles than in the class argument. Stop at the *first*
zero cutoff: each preceding discarded tail has at least two small factors. -/
private def rad (j : ℕ) := 1024 / (u j)^4
private def space (j : ℕ) := (u j)^4/128

private theorem larger (j : ℕ) : R j ≤ rad j := by
  have p := up j
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (pow_le_of_le_one p.le (small _) (by decide))

private theorem room (j : ℕ) : rad j * (2*err j) ≤ space j - space (j+1) := by
  have h : err j=(u j)^8*(1/4:ℝ)^24 := by unfold err u; rw [pow_add,mul_comm 8,pow_mul]
  have p := up j
  rw [rad,h,space,space,us]; field_simp; linarith [pow_nonneg p.le 4]

private theorem tube' (j : ℕ) : space j + err j ≤ (radius j-1)^2/(2*radius j) := by
  have h : err j=(u j)^8*(1/4:ℝ)^24 := by unfold err u; rw [pow_add,mul_comm 8,pow_mul]
  have p := up j
  have l : space j + err j ≤ (u j)^4/16 := by
    rw [space,h]; linarith [pow_le_pow_of_le_one p.le (small j) (show 4≤8 by decide),
      pow_nonneg p.le 4]
  apply l.trans; rw [le_div_iff₀ (by have := radius_gt j; linarith),radius]
  linarith [pow_le_pow_of_le_one p.le (small j) (show 4≤6 by decide),pow_nonneg p.le 4]

private theorem tail_price (M j : ℕ) (pos : 0 < M) (b : ℝ) (hb : 0 ≤ b) :
    b*2^(k M j+1)*(2/rad j)^(k M j+1) ≤
      (b/(M:ℝ)^2) * (if k M j = 0 then 1 else decay j) / 256 := by
  let N := k M j
  have p := up j
  have e : (M:ℝ)^2 * (u j)^4 ≤ (N+1:ℝ)^2 := by
    have l : (M:ℝ) ≤ (16:ℝ)^j * ((N:ℝ)+1) := by
      exact_mod_cast (Nat.lt_mul_div_succ M (by positivity : 0 < 16^j)).le
    have t : (16:ℝ)^j * (u j)^2 = 1 := by
      rw [u,← pow_mul,mul_comm j,pow_mul,← mul_pow]; norm_num
    rw [show 4 = 2*2 by decide,pow_mul,← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    exact (mul_le_mul_of_nonneg_right l (sq_nonneg _)).trans_eq (by rw [mul_right_comm,t,one_mul])
  have a : ((N:ℝ)+1)^2 ≤ 256^N := by
    have l : (N:ℝ)+1 ≤ 16^N := by exact_mod_cast (Nat.lt_pow_self (by decide : 1 < 16) (n:=N))
    exact (pow_le_pow_left₀ (by positivity) l 2).trans_eq (by rw [← pow_mul,mul_comm N,pow_mul]; norm_num)
  have q : ((u j)^4)^N ≤ if k M j = 0 then 1 else decay j := by
    split
    · exact pow_le_one₀ (by positivity) (pow_le_one₀ p.le (small _))
    · rename_i ne
      rw [← pow_mul]
      exact (pow_le_of_le_one p.le (small _) (by unfold N; omega)).trans
        (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  rw [mul_assoc,← mul_pow,show 2*(2/rad j) = (u j)^4/256 by rw [rad,div_div_eq_mul_div]; ring,
    pow_succ,div_pow]
  change b * (((u j)^4)^N / 256^N * _) ≤ _
  apply le_trans (b:=b*((if k M j = 0 then 1 else decay j)/256^N*((u j)^4/256)))
  · gcongr
  have nn : 0 ≤ if k M j = 0 then (1:ℝ) else decay j := by split; exact zero_le_one; exact (decay_pos j).le
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left (e.trans a) (mul_nonneg hb nn)]

variable {A : ℕ → I → Ω → ℝ}

private theorem move' (e : ∀ i t z, |diff A i t z| ≤ 2*err i) (j : ℕ)
    (t : I) (z : Ω) (s : ℂ) (r : ‖s‖ ≤ rad j) :
    ‖(diff A j t z:ℂ)*s‖ ≤ space j-space (j+1) := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_comm]
  exact (mul_le_mul r (e ..) (abs_nonneg _) ((norm_nonneg _).trans r)).trans (room _)

private def Near' (F : Field Ω I) (A : ℕ → I → Ω → ℝ) (M j : ℕ) (b : ℝ) :=
  ∀ i < j, ∀ z w, (∀ t, ‖w t-(A i t z:ℂ)‖ ≤ space i-space j) →
    ‖F z w‖ ≤ b*2^(k M i+1)

set_option maxHeartbeats 600000 in
private theorem cascade' (M j : ℕ) (pos : 0 < M) (active : ∀ i < j, 0 < k M i)
    (D : ∀ j i, Deg x (m*4^j) (A j i)) (e : ∀ i t z, |diff A i t z| ≤ 2*err i)
    (f : Form x d c F) (b : ℝ) (hb : 0 ≤ b) (q : Near' F A M j b) :
    ∀ z, ‖F z (fun i => A j i z) - evaluate A M j F z‖ ≤ b/(M:ℝ)^2*allowance 0 j := by
  induction j generalizing F c b with
  | zero => intro z; simp [evaluate,cascade,allowance,decay]
  | succ j ih =>
    have t := f.truncate _ (diff_degree D j) (k M j)
    have rp : 0 < rad j := by linarith [large j,larger j]
    have sp : 0 < R j := by linarith [large j]
    have pq : Near' (cut F (diff A j) (k M j)) A M j (b*(1+4/R j)) := by
      intro i hi z w g; rw [cut,mul_right_comm b]
      apply Disk.sum_bound _ (large _) (by positivity); intro s r
      rw [(f.line_poly ..).eval]; apply q i (by omega); intro u
      rw [add_sub_right_comm]; apply (norm_add_le ..).trans
      linarith [g u,move' e j u z s (r.trans (larger j))]
    intro z
    have v := ih (fun i hi => active i (by omega)) t _ (by positivity) pq z
    let w := fun i => (A j i z:ℂ)
    have l := f.line_poly (diff A j) z w
    have g : ∀ s : ℂ, ‖s‖ ≤ rad j →
        ‖(series (line F (diff A j) z w)).eval s‖ ≤ b*2^(k M j+1) := by
      intro s r; rw [l.eval]; apply q j (by omega); intro i
      rw [add_sub_cancel_left]; exact move' e j i z s r
    have y : (series (line F (diff A j) z w)).eval 1 = F z (fun i => A (j+1) i z) := by
      rw [l.eval,line]; congr 1; funext i; simp [w,diff]
    have r := (Disk.tail (k M j+1) (by linarith [large j,larger j] : 1 ≤ rad j) g).trans
      (tail_price M j pos b hb)
    rw [y,ite_eq_right (active j (by omega)).ne'] at r
    apply (norm_sub_le_norm_sub_add_norm_sub _ (cut F (diff A j) (k M j) z w) _).trans
    apply (add_le_add r v).trans
    have h := WeightedRounding.error_step 0 0 j (b:=b/(M:ℝ)^2) (by positivity)
    rw [show decay 0 = 1 by simp [decay],mul_one,zero_add] at h
    rwa [mul_div_right_comm b (1+4/R j)]

set_option maxHeartbeats 700000 in
/-- A single slot polynomial, rounded with an inverse-square error at a
linear degree price. The reserve `M` need only dominate its own degree. -/
theorem quadratic_round (M : ℕ) (pos : 0 < M) (dm : d ≤ M)
    (D : ∀ j i, Deg x (m*4^j) (A j i)) (f : Form x d c F)
    (unit : ∀ z, ∀ y : I → ℝ, (∀ i, |y i| ≤ 1) → ‖F z (fun i => y i)‖ ≤ 1)
    (Y : I → Ω → ℝ) (bound : ∀ i z, |Y i z| ≤ 1)
    (e : ∀ j i z, |A j i z - Y i z| ≤ err j) :
    ∃ P, Deg x (c+d*m+8*m*M) P ∧ ∀ z,
      ‖F z (fun i => Y i z) - (P z:ℂ)‖ ≤ 1/(32*(M:ℝ)^2) := by
  let J := Nat.log 16 M + 1
  have stop : k M J = 0 := Nat.div_eq_of_lt (Nat.lt_pow_succ_log_self (by decide : 1<16) M)
  have active (i) (hi : i < J) : 0 < k M i :=
    Nat.div_pos ((Nat.pow_le_pow_right (by decide : 0 < 16) (Nat.le_of_lt_succ hi)).trans
      (Nat.pow_log_le_self 16 pos.ne')) (by positivity)
  have Δ (j : ℕ) (i : I) (z : Ω) : |diff A j i z| ≤ 2*err j := by
    have l := abs_le.mp (e (j+1) i z)
    have u := abs_le.mp (e j i z)
    rw [diff,abs_le]; constructor <;> linarith [err_step j]
  have g (j : ℕ) (z : Ω) (w : I → ℂ) (q : ∀ i, ‖w i-(A j i z:ℂ)‖ ≤ space j) :
      ‖F z w‖ ≤ 1*2^(k M j+1) := by
    rw [one_mul]
    apply le_trans _ (radius_power j M)
    apply Ellipse.growth (f.mono dm le_rfl) z (unit z) _ (radius_gt _) w (fun i => Y i z) (fun i => bound i z)
    intro i
    apply le_trans _ (tube' _)
    apply (norm_sub_le_norm_sub_add_norm_sub _ (A j i z:ℂ) _).trans
    exact add_le_add (q i) (by rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]; exact e ..)
  have l : Near' F A M J 1 := by
    intro j _ z w q; apply g j z w
    exact fun i => (q i).trans (sub_le_self _ (by unfold space; positivity))
  obtain ⟨P,hp,eq⟩ := evaluate_degree D f M J
  refine ⟨P,hp,fun z => ?_⟩
  have q := cascade' M J pos active D Δ f 1 zero_le_one l z
  rw [eq] at q
  let w := fun i => (A J i z:ℂ)
  let y := fun i z => Y i z - A J i z
  have p := f.line_poly y z w
  have t : ∀ s : ℂ, ‖s‖ ≤ rad J →
      ‖(series (line F y z w)).eval s‖ ≤ 1*2^(k M J+1) := by
    intro s hs; rw [p.eval]; apply g J z
    intro i; dsimp only [w,y]
    rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm,mul_comm]
    apply le_trans _ ((room _).trans (sub_le_self _ (by unfold space; positivity)))
    exact mul_le_mul hs (by linarith [e J i z,err_pos J]) (abs_nonneg _) ((norm_nonneg _).trans hs)
  have v := (Disk.tail (k M J+1) (by linarith [large J,larger J] : 1 ≤ rad J) t).trans
    (tail_price M J pos 1 zero_le_one)
  rw [stop,ite_eq_left rfl,partial_succ,p.eval,p.eval] at v
  have e₁ : line F y z w 1 = F z (fun i => Y i z) := by
    rw [line]; congr 1; funext i; simp [w,y]
  have e₀ : line F y z w 0 = F z w := by simp [line]
  simp only [e₁,e₀,partialSum,range_zero,sum_empty,add_zero] at v
  apply (norm_sub_le_norm_sub_add_norm_sub _ (F z w) _).trans
  apply (add_le_add v q).trans
  rw [allowance,show decay 0 = 1 by simp [decay],mul_comm 32,div_mul_eq_div_div]
  linarith [show 0 ≤ 1/(M:ℝ)^2 * decay J by have := decay_pos J; positivity,
    show 0 ≤ 1/(M:ℝ)^2 by positivity]

/-! Finite cosine projection. Averaging the two translates by ±π/(2ω)
annihilates frequency ω, preserves constants and contracts the uniform norm.
This suffices for the coefficient bound without an integration argument. -/

open Real in
private theorem extract (s : Finset K) (w a : K → ℝ) (b : ℝ)
    (h : ∀ t : ℝ, |∑ i ∈ s, a i * cos (w i*t)| ≤ b) :
    |∑ i ∈ s, if w i = 0 then a i else 0| ≤ b := by
  suffices aux : ∀ (r : Finset K) (v : K → ℝ),
      (∀ i ∈ s, w i ≠ 0 → i ∉ r → v i = 0) →
      (∀ i ∈ s, w i = 0 → v i = a i) →
      (∀ t : ℝ, |∑ i ∈ s, v i * cos (w i*t)| ≤ b) →
      |∑ i ∈ s, if w i = 0 then a i else 0| ≤ b from
    aux s a (fun _ hi _ hn => (hn hi).elim) (fun _ _ _ => rfl) h
  intro r
  induction r using Finset.induction_on with
  | empty =>
    intro v z e p
    apply le_trans _ (p 0); apply le_of_eq; congr 1
    exact sum_congr rfl fun i hi => by
      by_cases l : w i = 0
      · simp [l,e i hi l]
      · simp [l,z i hi l (by simp)]
  | insert i r _ ih =>
    intro v z e p
    let u := π/2 / w i
    apply ih (fun j => v j * cos (w j*u))
    · intro j hj ne nr
      by_cases eq : j = i
      · subst j
        rw [show w i*u = π/2 from mul_div_cancel₀ _ ne,Real.cos_pi_div_two,mul_zero]
      · simp [z j hj ne (by simp [eq,nr])]
    · intro j hj eq; simp [eq,e j hj eq]
    · intro t
      have l := abs_le.mp (p (t+u))
      have r' := abs_le.mp (p (t-u))
      have eq : (∑ j ∈ s, v j*cos (w j*(t+u))) + (∑ j ∈ s, v j*cos (w j*(t-u))) =
          2 * ∑ j ∈ s, v j*cos (w j*u)*cos (w j*t) := by
        rw [← sum_add_distrib,Finset.mul_sum]; apply sum_congr rfl; intro j _
        rw [mul_add,mul_sub,cos_add,cos_sub]; ring
      rw [abs_le]; constructor <;> linarith

open Real in
private theorem coefficient (N : ℕ) (a : ℕ → ℝ) (b : ℝ)
    (h : ∀ t : ℝ, |∑ i ∈ range N, a i * cos (i*t)| ≤ b) (k : ℕ) (hk : k < N) :
    |a k| ≤ 2*b := by
  let w (p : ℕ × Bool) : ℝ := if p.2 then p.1 + (k:ℝ) else p.1 - (k:ℝ)
  let s := range N ×ˢ (univ : Finset Bool)
  have q (t : ℝ) : |∑ p ∈ s, a p.1 * cos (w p*t)| ≤ 2*b := by
    have eq : (∑ p ∈ s, a p.1 * cos (w p*t)) =
        2 * (∑ i ∈ range N, a i * cos (i*t)) * cos (k*t) := by
      rw [show s = _ from rfl,sum_product,Finset.mul_sum,sum_mul]
      apply sum_congr rfl; intro i _
      simp [w,add_mul,sub_mul,cos_add,cos_sub]; ring
    rw [eq,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)).trans
      (mul_le_mul_of_nonneg_left (h t) (by norm_num))
  have l := extract s w (fun p => a p.1) _ q
  have e : (∑ p ∈ s, if w p = 0 then a p.1 else 0) =
      (if k = 0 then a k else 0) + a k := by
    unfold s; rw [sum_product]
    calc
      _ = ∑ i ∈ range N, if i = k then (if k = 0 then a k else 0) + a k else 0 := by
        apply sum_congr rfl; intro i _
        simp only [Fintype.sum_bool,w,↓reduceIte,Bool.false_eq_true,sub_eq_zero,Nat.cast_inj]
        by_cases l : i = k
        · subst i; by_cases z : k = 0
          · simp [z]
          · simp [z,show (k:ℝ)+k ≠ 0 by positivity]
        · have ne : (i:ℝ)+k ≠ 0 := by exact_mod_cast (show i+k ≠ 0 by omega)
          simp [ne,l]
      _ = _ := by rw [sum_ite_eq',ite_eq_left (mem_range.mpr hk)]
  rw [e] at l
  split at l
  · rw [← two_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at l
    linarith [abs_nonneg (a k)]
  · simpa using l

open Real in
private theorem expansion (e : ℕ) : ∃ a : ℕ → ℝ,
    (∀ i, e < i → a i = 0) ∧ ∀ N : ℕ, e < N → ∀ t : ℝ,
    cos t ^ e = ∑ i ∈ range N, a i * cos (i*t) := by
  induction e with
  | zero =>
    refine ⟨fun i => if i = 0 then 1 else 0,fun i hi => by simp [hi.ne'],fun N h t => ?_⟩
    simp [ite_mul,h]
  | succ e ih =>
    obtain ⟨a,_,q⟩ := ih
    let v (i j : ℕ) := (if j = i+1 then a i/2 else 0) +
      (if j = (if i = 0 then 1 else i-1) then a i/2 else 0)
    refine ⟨fun j => ∑ i ∈ range (e+1), v i j,?_,?_⟩
    · intro j hj; apply sum_eq_zero; intro i hi
      have := mem_range.mp hi
      unfold v; split_ifs <;> first | omega | ring
    intro N h t
    rw [pow_succ,q (e+1) (by omega),sum_mul]
    simp only [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl; intro i hi
    have l := mem_range.mp hi
    simp only [v,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',
      ite_eq_left (mem_range.mpr (by omega : i+1 < N)),
      ite_eq_left (mem_range.mpr (by split <;> omega : (if i = 0 then 1 else i-1) < N))]
    have eq : cos (↑(if i = 0 then 1 else i-1 : ℕ)*t) = cos (i*t-t) := by
      by_cases z : i = 0
      · simp [z]
      · rw [ite_eq_right z,Nat.cast_sub (by omega),Nat.cast_one,sub_mul,one_mul]
    rw [eq,Nat.cast_add,Nat.cast_one,add_mul,one_mul,cos_add,cos_sub]; ring

private def cheb : ℕ → ℂ → ℂ
  | 0, _ => 1
  | 1, t => t
  | j+2, t => cheb (j+1) t*t*2 + cheb j t*(-1)

private theorem cheb_form (x : J → Ω → ℝ) (j : ℕ) :
    Form x j 0 (fun _ w => cheb j (w ()) : Field Ω Unit) := by
  induction j using Nat.twoStepInduction with
  | zero => simpa [cheb] using (Form.scalar (I:=Unit) (Deg.const (x:=x) 1))
  | one => simpa [cheb] using (Form.scalar (Deg.const (x:=x) 1)).slot ()
  | more j a b =>
    have v := ((b.slot ()).mul (Form.scalar (Deg.const 2))).add
      ((a.mul (Form.scalar (Deg.const (-1)))).mono (by omega) le_rfl)
    simpa only [cheb,Complex.ofReal_ofNat,Complex.ofReal_neg,Complex.ofReal_one] using v

open Real in
private theorem cheb_cos (j : ℕ) (t : ℝ) : cheb j (cos t) = (cos (j*t) : ℝ) := by
  induction j using Nat.twoStepInduction with
  | zero => simp [cheb]
  | one => simp [cheb]
  | more j a b =>
    have eq : cos ((j+1)*t+t) + cos ((j+1)*t-t) = 2*cos ((j+1)*t)*cos t := by
      rw [cos_add,cos_sub]; ring
    rw [show ((j:ℝ)+1)*t+t = (j+2)*t by ring,show ((j:ℝ)+1)*t-t = j*t by ring] at eq
    rw [cheb,b,a]; simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    rw [show cos (((j:ℝ)+2)*t) = 2*cos ((j+1)*t)*cos t - cos (j*t) by linarith]
    push_cast; ring

def offset := Classical.choose Round.sequence

open Real in
private theorem wave (T : Ω → ℝ) (deg : Deg x 1 T) (t : ∀ z, |T z| ≤ 1)
    (h r j : ℕ) (hr : 0 < r) :
    ∃ P, Deg x (9*cost offset h*(j+r+1)) P ∧ ∀ z,
      |cos (j*arccos (plateau (bits h) (T z))) - P z| ≤ 1/(32*((j+r+1:ℕ):ℝ)^2) := by
  let A := fun i (_ : Unit) z => poly offset (bits h) i (T z)
  have D (i : ℕ) (u : Unit) : Deg x (cost offset h*4^i) (A i u) := by
    simpa only [mul_one,cost,A] using poly_degree deg offset (bits h) i
  have unit (z : Ω) (y : Unit → ℝ) (hy : ∀ i, |y i| ≤ 1) : ‖cheb j (y ())‖ ≤ 1 := by
    have l := abs_le.mp (hy ())
    rw [← cos_arccos l.1 l.2,cheb_cos,Complex.norm_real,Real.norm_eq_abs]
    exact abs_cos_le_one _
  obtain ⟨P,p,e⟩ := quadratic_round (j+r+1) (by omega) (by omega : j ≤ j+r+1)
    D (cheb_form x j) unit (fun _ z => plateau (bits h) (T z))
    (fun _ z => plateau_bound (t z) _)
    (fun i _ z => poly_error (Classical.choose_spec Round.sequence) (t z) h i |>.trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)))
  refine ⟨P,p.mono (by nlinarith),fun z => ?_⟩
  have l := abs_le.mp (plateau_bound (t z) (bits h))
  have q := e z
  rw [← cos_arccos l.1 l.2,cheb_cos,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at q
  exact q

private theorem squares (r N : ℕ) (hr : 0 < r) :
    (∑ j ∈ range N, 1/((j+r+1:ℕ):ℝ)^2) ≤ 1/(r:ℝ) := by
  have h : (∑ j ∈ range N, 1/((j+r+1:ℕ):ℝ)^2) + 1/((N+r:ℕ):ℝ) ≤ 1/(r:ℝ) := by
    induction N with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ,add_assoc,Nat.succ_add]
      apply le_trans _ ih
      apply add_le_add le_rfl
      push_cast
      field_simp
      linarith
  exact le_trans (le_add_of_nonneg_right (by positivity)) h

set_option maxHeartbeats 600000 in
open Real in
/-- A single map on all powers simultaneously. Its error estimate applies
to a whole bounded linear combination, with no coefficient norm hypothesis. -/
theorem cheap_round (T : Ω → ℝ) (deg : Deg x 1 T) (t : ∀ z, |T z| ≤ 1)
    (h r : ℕ) (hr : 0 < r) :
    ∃ P : ℕ → Ω → ℝ, (∀ e, Deg x (9*cost offset h*(e+r+1)) (P e)) ∧
    ∀ (K : Type) (s : Finset K) (e : K → ℕ) (q : K → ℝ),
      (∀ y : ℝ, |y| ≤ 1 → |∑ i ∈ s, y^(e i)*q i| ≤ 2) → ∀ z,
      |(∑ i ∈ s, (plateau (bits h) (T z))^(e i)*q i) - ∑ i ∈ s, P (e i) z*q i|
        ≤ 1/(8*(r:ℝ)) := by
  choose W D E using fun j => wave T deg t h r j hr
  choose a vanish form using expansion
  let P := fun e z => ∑ j ∈ range (e+1), a e j*W j z
  refine ⟨P,fun e => ?_,fun K s e q bound z => ?_⟩
  · apply Deg.sum; intro i hi
    have le : i+r+1 ≤ e+r+1 := by have := mem_range.mp hi; omega
    exact ((D i).smul (a e i)).mono (Nat.mul_le_mul_left (9*cost offset h) le)
  let N := s.sup e + 1
  let b := fun j => ∑ i ∈ s, a (e i) j * q i
  have ext (i) (hi : i ∈ s) : e i < N := Nat.lt_succ_of_le (le_sup hi)
  have expand (f : ℕ → ℝ) :
      (∑ i ∈ s, (∑ j ∈ range N, a (e i) j * f j)*q i) = ∑ j ∈ range N, b j*f j := by
    simp only [b,sum_mul]; rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
  have trig (u : ℝ) :
      (∑ i ∈ s, cos u^(e i)*q i) = ∑ j ∈ range N, b j*cos (j*u) := by
    rw [← expand]
    exact sum_congr rfl fun i hi => by rw [form _ _ (ext i hi)]
  have B (j) (hj : j ∈ range N) : |b j| ≤ 4 := by
    have eq := coefficient N b 2 (fun u => by rw [← trig]; exact bound _ (abs_cos_le_one _))
      j (mem_range.mp hj)
    norm_num at eq; exact eq
  have app : (∑ i ∈ s, P (e i) z*q i) = ∑ j ∈ range N, b j*W j z := by
    rw [← expand]
    apply sum_congr rfl; intro i hi
    apply congrArg (· * q i)
    apply sum_subset (range_mono (ext i hi)); intro j _ hn
    rw [vanish _ _ (by simp at hn; omega),zero_mul]
  have l := abs_le.mp (plateau_bound (t z) (bits h))
  let u := arccos (plateau (bits h) (T z))
  have tr := trig u
  rw [show cos u = _ from cos_arccos l.1 l.2] at tr
  rw [app,tr,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ j ∈ range N, (1/8:ℝ)*(1/((j+r+1:ℕ):ℝ)^2) := by
      apply sum_le_sum; intro j hj
      rw [← mul_sub,abs_mul]
      exact (mul_le_mul (B j hj) (E j z) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (squares r N hr) (by norm_num : (0:ℝ) ≤ 1/8)).trans_eq (by ring)

/-! Tensor a collection of pointwise linear rules. In the induction the
remaining polynomial has norm at most two, so errors add. -/
variable {Γ : Type}

private def Rule (s : Finset K) (f : K → (I → ℝ) → ℝ)
    (Y : I → ℝ) (P : K → ℝ) (ε : ℝ) :=
  (∀ i, |Y i| ≤ 1) ∧ ∀ q : K → ℝ,
    (∀ y : I → ℝ, (∀ i, |y i| ≤ 1) → |∑ k ∈ s, f k y*q k| ≤ 2) →
    |(∑ k ∈ s, f k Y*q k) - ∑ k ∈ s, P k*q k| ≤ ε

set_option maxHeartbeats 500000 in
private theorem chain (s : Finset K) (r : Finset Γ) (α : K → ℝ)
    (f : Γ → K → (I → ℝ) → ℝ) (Y : Γ → I → ℝ) (P : Γ → K → ℝ) (ε : Γ → ℝ)
    (nn : ∀ g ∈ r, 0 ≤ ε g) (small : ∑ g ∈ r, ε g ≤ 1)
    (step : ∀ g ∈ r, Rule s (f g) (Y g) (P g) (ε g))
    (unit : ∀ y : Γ → I → ℝ, (∀ g i, |y g i| ≤ 1) →
      |∑ k ∈ s, (∏ g ∈ r, f g k (y g))*α k| ≤ 1) :
    |(∑ k ∈ s, (∏ g ∈ r, f g k (Y g))*α k) -
      ∑ k ∈ s, (∏ g ∈ r, P g k)*α k| ≤ ∑ g ∈ r, ε g := by
  induction r using Finset.induction_on generalizing α with
  | empty => simp
  | insert g r hg ih =>
    have st := step g (mem_insert_self ..)
    have l : ∀ j ∈ r, Rule s (f j) (Y j) (P j) (ε j) :=
      fun j hj => step j (mem_insert_of_mem hj)
    have a : ∑ j ∈ r, ε j ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg (subset_insert ..) (fun i hi _ => nn i hi)).trans small
    let q := fun k => (∏ j ∈ r, P j k)*α k
    let β := fun y k => f g k y*α k
    have u (y : I → ℝ) (hy : ∀ i, |y i| ≤ 1) (v : Γ → I → ℝ)
        (hv : ∀ j i, |v j i| ≤ 1) :
        |∑ k ∈ s, (∏ j ∈ r, f j k (v j))*β y k| ≤ 1 := by
      apply le_trans _ (unit (Function.update v g y) (by
        intro j i; by_cases e : j=g
        · subst j; simpa using hy i
        · simpa [e] using hv j i))
      apply le_of_eq; congr 1; apply sum_congr rfl; intro k _
      rw [prod_insert hg,Function.update_self]
      have e : (∏ j ∈ r, f j k (Function.update v g y j)) = ∏ j ∈ r, f j k (v j) :=
        prod_congr rfl fun j hj => by rw [Function.update_of_ne (by rintro rfl; contradiction)]
      rw [e]; unfold β; ring
    have prev (y : I → ℝ) (hy : ∀ i, |y i| ≤ 1) :
        |(∑ k ∈ s, (∏ j ∈ r, f j k (Y j))*β y k) - ∑ k ∈ s, f g k y*q k| ≤ ∑ j ∈ r, ε j := by
      have e : (∑ k ∈ s, f g k y*q k) = ∑ k ∈ s, (∏ j ∈ r, P j k)*β y k :=
        sum_congr rfl fun k _ => by unfold β q; ring
      rw [e]; exact ih _ (fun j hj => nn j (mem_insert_of_mem hj)) a l (u y hy)
    have bound (y : I → ℝ) (hy : ∀ i, |y i| ≤ 1) : |∑ k ∈ s, f g k y*q k| ≤ 2 := by
      let v := fun j => if j ∈ r then Y j else fun _ => 0
      have hv (j : Γ) (i : I) : |v j i| ≤ 1 := by
        unfold v; split
        · rename_i hj; exact (l j hj).1 i
        · simp
      have eq : (∑ k ∈ s, (∏ j ∈ r, f j k (v j))*β y k) = ∑ k ∈ s, (∏ j ∈ r, f j k (Y j))*β y k := by
        apply sum_congr rfl; intro k _
        exact congrArg (· * β y k) (prod_congr rfl fun j hj => by simp [v,hj])
      have h := u y hy v hv
      rw [eq] at h
      rw [abs_le]; constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2,
        (abs_le.mp (prev y hy)).1,(abs_le.mp (prev y hy)).2]
    have e₁ : (∑ k ∈ s, (∏ j ∈ insert g r, f j k (Y j))*α k) =
        ∑ k ∈ s, (∏ j ∈ r, f j k (Y j))*β (Y g) k :=
      sum_congr rfl fun k _ => by rw [prod_insert hg]; unfold β; ring
    have e₂ : (∑ k ∈ s, (∏ j ∈ insert g r, P j k)*α k) = ∑ k ∈ s, P g k*q k :=
      sum_congr rfl fun k _ => by rw [prod_insert hg,mul_assoc]
    rw [e₁,e₂,sum_insert hg,add_comm]
    exact (abs_sub_le _ _ _).trans (add_le_add (prev _ st.1) (st.2 q bound))

/-! Lift from bounded inputs to actual polynomials on the whole real
space. This step avoids any discretization of the weights. -/
private abbrev Box (I : Type) := {z : I → ℝ // ∀ i, |z i| ≤ 1}

private theorem lift {w : I → ℝ} {b : ℝ} (hb : 0 ≤ b)
    {T : J → Box I → ℝ} (ht : ∀ i, ∃ p, Cost w b p ∧ ∀ z : Box I, p z.val = T i z)
    {p : Box I → ℝ} (h : Deg T d p) :
    ∃ P, Cost w (d*b) P ∧ ∀ z : Box I, P z.val = p z := by
  induction h with
  | const a => exact ⟨_,by simpa using Cost.const (μ:=w) a,fun _ => rfl⟩
  | var i => simpa using ht i
  | add _ _ ih jh =>
    obtain ⟨P,l,e⟩ := ih
    obtain ⟨Q,r,f⟩ := jh
    exact ⟨_,l.add r,fun z => by rw [e,f]⟩
  | mul _ _ ih jh =>
    obtain ⟨P,l,e⟩ := ih
    obtain ⟨Q,r,f⟩ := jh
    rw [Nat.cast_add,add_mul]
    exact ⟨_,l.mul r,fun z => by rw [e,f]⟩
  | mono _ h ih =>
    obtain ⟨P,l,e⟩ := ih
    exact ⟨P,l.mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hb),e⟩

private def partVal (u : Finset I) (e : K → I → ℕ) (k : K) (y : I → ℝ) :=
  ∏ i ∈ u, y i ^ e k i

private def bill (u : Finset I) (w : I → ℝ) (e : K → I → ℕ) (k : K) :=
  ∑ i ∈ u, e k i * w i

private def charge (h : ℕ) : ℝ := 9 * cost offset h

private def Good (s : Finset K) (u : Finset I) (w : I → ℝ) (e : K → I → ℕ)
    (h : ℕ) (reserve ε : ℝ) (P : K → (I → ℝ) → ℝ) :=
  (∀ k ∈ s, Cost w (charge h * (2*bill u w e k + reserve)) (P k)) ∧
  ∀ z : Box I, Rule s (partVal u e) (fun i => plateau (bits h) (z.val i)) (fun k => P k z.val) ε

set_option maxHeartbeats 700000 in
private theorem cheap_rule (s : Finset K) (w : I → ℝ) (e : K → I → ℕ)
    (h r : ℕ) (hr : 0 < r) (b : ℝ) (hb : 0 ≤ b) (i : I) (u : Finset I)
    (one : ∀ j ∈ u, j = i) (price : ∀ j ∈ u, 0 < w j ∧ w j ≤ b) :
    ∃ P, Good s u w e h (((r:ℝ)+1)*b) (1/(8*(r:ℝ))) P := by
  by_cases hi : i ∈ u
  · have eq : u = {i} := by ext j; simp; exact ⟨one j,fun h => h.symm ▸ hi⟩
    have wi := price i hi
    let T := fun (_ : Unit) (z : Box I) => z.val i
    obtain ⟨W,D,E⟩ := cheap_round (T ()) (Deg.var (x:=T) ()) (fun z => z.property i) h r hr
    choose P p a using fun k => lift wi.1.le (T:=T) (fun _ => ⟨_,Cost.var i,fun _ => rfl⟩)
      (D (e k i))
    subst u
    refine ⟨P,fun k _ => (p k).mono ?_,fun z => ⟨fun j => plateau_bound (z.property j) _,?_⟩⟩
    · simp only [bill,sum_singleton,charge]; push_cast
      rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [mul_nonneg (Nat.cast_nonneg (e k i)) wi.1.le,
        mul_le_mul_of_nonneg_left wi.2 (Nat.cast_nonneg r)]
    intro q unit
    simp only [partVal,prod_singleton,a] at unit ⊢
    exact E K s (fun k => e k i) q (fun y hy => unit (fun _ => y) (fun _ => hy)) z
  · have eq : u = ∅ := eq_empty_iff_forall_notMem.mpr fun j hj => hi ((one j hj) ▸ hj)
    subst u
    refine ⟨fun _ _ => 1,fun k _ => (Cost.const _).mono ?_,fun z =>
      ⟨fun j => plateau_bound (z.property j) _,fun q _ => ?_⟩⟩
    · simp only [bill,sum_empty,charge]; positivity
    · simp only [partVal,prod_empty,sub_self,abs_zero]; positivity

set_option maxHeartbeats 900000 in
private theorem heavy_rule (s : Finset K) (w : I → ℝ) (e : K → I → ℕ)
    (h a D : ℕ) (b : ℝ) (hb : 0 ≤ b) (u : Finset I)
    (price : ∀ i ∈ u, b ≤ 2*w i ∧ w i ≤ b)
    (bound : ∀ k ∈ s, (∑ i ∈ u, e k i) ≤ D) :
    ∃ P, Good s u w e h (b*cap D h a) (decay a/32) P := by
  let T := fun i (z : Box I) => if i ∈ u then z.val i else 0
  have t (i) (z : Box I) : |T i z| ≤ 1 := by
    unfold T; split; exact z.property i; simp
  have ht (i) : ∃ p, Cost w b p ∧ ∀ z : Box I, p z.val = T i z := by
    by_cases hi : i ∈ u
    · exact ⟨_,(Cost.var i).mono (price i hi).2,fun _ => by simp [T,hi]⟩
    · exact ⟨_,(Cost.const 0).mono hb,fun _ => by simp [T,hi]⟩
  let U := fun k => u.sigma fun i => range (e k i)
  let σ : (Σ _ : I, ℕ) → I := Sigma.fst
  have card (k) : (U k).card = ∑ i ∈ u, e k i := by simp [U,card_sigma]
  let M := fun k => (monomial σ (U k) : Field (Box I) I)
  have form (k) : Form T (U k).card 0 (M k) := monomial_form T _ _
  have form' (k) (hk : k ∈ s) : Form T D 0 (M k) :=
    (form k).mono ((card k).trans_le (bound k hk)) le_rfl
  have val (k) (z : Box I) (y : I → ℝ) :
      M k z (fun i => y i) = (partVal u e k y:ℂ) := by
    simp [M,monomial,U,prod_sigma,σ,partVal]
  have deg (i) : Deg T 1 (T i) := Deg.var _
  choose P p eq using fun k => lift hb ht (operator_degree offset h a D T deg (form k))
  refine ⟨P,fun k _ => (p k).mono ?_,fun z => ⟨fun i => plateau_bound (z.property i) _,?_⟩⟩
  · have l : ((U k).card:ℝ)*b ≤ 2*bill u w e k := by
      rw [card,Nat.cast_sum,sum_mul,bill,Finset.mul_sum]
      apply sum_le_sum; intro i hi
      linarith [mul_le_mul_of_nonneg_left (price i hi).1 (Nat.cast_nonneg (e k i))]
    unfold charge; push_cast
    have v : 0 ≤ (cost offset h:ℝ) := Nat.cast_nonneg _
    linarith [mul_le_mul_of_nonneg_left l v,
      mul_nonneg (mul_nonneg v hb) (Nat.cast_nonneg (cap D h a)),
      mul_nonneg v (mul_nonneg (Nat.cast_nonneg (U k).card) hb)]
  intro q unit
  let Q : K → Field (Box I) I := fun k z y => M k z y * (q k:ℂ)
  let L : Field (Box I) I := fun z y => ∑ k ∈ s, Q k z y
  have fq (k) (hk : k ∈ s) : Form T D 0 (Q k) :=
    (form' k hk).mul (Form.scalar (Deg.const (q k)))
  have fl : Form T D 0 L := Form.sum s Q fq
  have ev (z : Box I) (y : I → ℝ) : L z (fun i => y i) = ((∑ k ∈ s, partVal u e k y*q k:ℝ):ℂ) := by
    simp only [L,Q,val,Complex.ofReal_sum,Complex.ofReal_mul]
  have norm (z : Box I) (y : I → ℝ) (hy : ∀ i, |y i| ≤ 1) : ‖L z (fun i => y i)‖ ≤ 2 := by
    rw [ev,Complex.norm_real,Real.norm_eq_abs]; exact unit y hy
  let A := fun j i z => poly offset (bits h) j (T i z)
  have ad : ∀ j i, Deg T (cost offset h*1*4^j) (A j i) := fun j i => poly_degree (deg i) offset _ _
  have er := evaluate_error h a ad fl 2 (by norm_num) norm (fun i z => plateau (bits h) (T i z))
    (fun i z => plateau_bound (t i z) _) (fun j i z => poly_error (Classical.choose_spec Round.sequence)
      (t i z) h j) z
  have v := (Complex.abs_re_le_norm _).trans er
  rw [Complex.sub_re,ev,Complex.ofReal_re] at v
  have id₁ (k) : partVal u e k (fun i => plateau (bits h) (T i z)) =
      partVal u e k (fun i => plateau (bits h) (z.val i)) :=
    prod_congr rfl fun i hi => by simp [T,hi]
  have id₂ : operator offset h a D T L z = ∑ k ∈ s, P k z.val * q k := by
    unfold L; rw [operator_sum s offset h a D T deg Q fq]
    apply sum_congr rfl; intro k hk
    rw [eq]; exact operator_scale offset h a D T deg (form' k hk) (fun _ => q k) z
  simp only [id₁] at v
  rw [← id₂]
  exact v.trans_eq (by ring)

/-! Quantitative profile estimates. All class widths are real. -/
def cutoffIndex (n : ℕ) := Nat.clog 2 (n^2)

def profile (D : ℕ → ℕ) (G : ℕ) : ℝ :=
  1 + ∑ g ∈ range G, decay g * D g

def depth (L : ℝ) := Nat.log 16 ⌊L⌋₊ + 1

theorem profile_one (D : ℕ → ℕ) (G : ℕ) : 1 ≤ profile D G :=
  le_add_of_nonneg_right (sum_nonneg fun g _ => mul_nonneg (decay_pos g).le (Nat.cast_nonneg _))

private theorem dec (g : ℕ) : decay g = 1/(2:ℝ)^g := by rw [decay,div_pow,one_pow]

private theorem depth_cover {L : ℝ} (l : 1 ≤ L) : L < 16^(depth L) := by
  have t := Nat.lt_pow_succ_log_self (by decide : 1 < 16) ⌊L⌋₊
  have e := (Nat.floor_lt (by linarith : 0 ≤ L)).mp t
  push_cast at e; exact e

private def shift (g : ℕ) := g/8+5

private theorem paid (D : ℕ → ℕ) (G : ℕ) :
    (∑ g ∈ range G, decay g * cap (D g) (depth (profile D G)) (shift g)) ≤ 16777217 := by
  let h := depth (profile D G)
  have l : (∑ g ∈ range G, decay g*D g)/16^h ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul]
    have q : profile D G < 16^h := depth_cover (profile_one D G)
    unfold profile at q; linarith
  have price (g : ℕ) : decay g * 16^(shift g) ≤ 16^5 * decay (g/8) := by
    have a : (16:ℝ)^(g/8)*2^(g/8) ≤ 2^g := by
      rw [← mul_pow,show (16:ℝ)*2=2^5 by norm_num,← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    rw [dec,dec,shift,pow_add]
    field_simp
    linarith
  calc
    _ ≤ ∑ g ∈ range G, (decay g*D g/16^h + 16^5*decay (g/8)) := by
      apply sum_le_sum; intro g _
      change decay g * (↑(D g / 16^h + 16^shift g)) ≤ _
      rw [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,mul_add,mul_div_assoc]
      apply add_le_add _ (price g)
      apply mul_le_mul_of_nonneg_left _ (decay_pos g).le
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using
        (Nat.cast_div_le (α:=ℝ) (m:=D g) (n:=16^h))
    _ ≤ _ := by
      rw [sum_add_distrib,← Finset.sum_div,← Finset.mul_sum]
      linarith [decay_sum G]

private theorem schedule_small (G : ℕ) :
    (∑ g ∈ range G, decay (shift g)/32) ≤ 1/64 := by
  have e (g : ℕ) : decay (shift g)/32 = decay (g/8)/1024 := by
    rw [shift,decay,pow_add,decay]; ring
  simp_rw [e]; rw [← Finset.sum_div]; linarith [decay_sum G]

theorem profile_linear (D : ℕ → ℕ) (G : ℕ)
    (bound : ∀ g, decay g * D g ≤ 2) : profile D G ≤ 1+2*(G:ℝ) := by
  unfold profile
  apply add_le_add le_rfl
  exact (sum_le_sum (s:=range G) (fun g _ => bound g)).trans_eq (by simp [mul_comm])

theorem profile_multilinear (D : ℕ → ℕ) (G n : ℕ)
    (bound : ∀ g, decay g * D g ≤ 2) (ml : ∀ g, D g ≤ n) :
    profile D G ≤ 3+2*(Nat.clog 2 n:ℝ) := by
  let L := Nat.clog 2 n
  have l : decay L * n ≤ 1 := by
    rw [dec,one_div,inv_mul_le_iff₀ (by positivity),mul_one]
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) n
  have tail : (∑ g ∈ range G, decay (L+g)*D (L+g)) ≤ 2 := by
    have a : (∑ g ∈ range G, decay g) + 2*decay G = 2 := by
      induction G with
      | zero => simp [decay]
      | succ j ih =>
        rw [sum_range_succ,show decay (j+1) = decay j/2 by rw [decay,pow_succ,decay]; ring]
        linarith
    apply le_trans _ (show (∑ g ∈ range G, decay g) ≤ 2 by linarith [decay_pos G])
    apply sum_le_sum; intro g _
    rw [show decay (L+g) = decay g * decay L by rw [decay,add_comm,pow_add,decay,decay],mul_assoc]
    exact mul_le_of_le_one_right (decay_pos _).le
      ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (ml _)) (decay_pos _).le).trans l)
  have mono : profile D G ≤ profile D (L+G) := by
    unfold profile; apply add_le_add le_rfl
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun g _ _ =>
      mul_nonneg (decay_pos g).le (Nat.cast_nonneg _)
  apply mono.trans
  rw [profile,sum_range_add,← add_assoc]
  change profile D L + _ ≤ 3+2*(L:ℝ)
  linarith [profile_linear D L bound]

variable [Fintype I] {w : I → ℝ} {B : ℝ}

/-- The half-open dyadic class `B/2^(g+1) < w i ≤ B/2^g`. -/
def band (B : ℝ) (w : I → ℝ) (g : ℕ) := univ.filter fun i =>
  B*decay (g+1) < w i ∧ w i ≤ B*decay g

def classDegree (s : Finset K) (e : K → I → ℕ) (B : ℝ) (w : I → ℝ) (g : ℕ) :=
  s.sup fun k => ∑ i ∈ band B w g, e k i

def value (s : Finset K) (α : K → ℝ) (e : K → I → ℕ) (y : I → ℝ) :=
  ∑ k ∈ s, (∏ i, y i ^ e k i)*α k

def weight (w : I → ℝ) (v : I → ℕ) := ∑ i, v i * w i

private theorem class_price (g : ℕ) (i : I) (hi : i ∈ band B w g) :
    B*decay g ≤ 2*w i ∧ w i ≤ B*decay g := by
  obtain ⟨l,r⟩ := (mem_filter.mp hi).2
  rw [decay,pow_succ] at l
  exact ⟨by rw [decay]; linarith,r⟩

theorem class_bound (s : Finset K) (e : K → I → ℕ) (hb : 0 < B)
    (pos : ∀ i, 0 < w i) (price : ∀ k ∈ s, weight w (e k) ≤ B) (g : ℕ) :
    decay g * classDegree s e B w g ≤ 2 := by
  have single (k : K) (hk : k ∈ s) : decay g * (↑(∑ i ∈ band B w g, e k i) : ℝ) ≤ 2 := by
    apply (mul_le_mul_iff_of_pos_left hb).mp
    rw [← mul_assoc,Nat.cast_sum,Finset.mul_sum]
    calc
      _ ≤ ∑ i ∈ band B w g, 2 * (e k i * w i) := by
        apply sum_le_sum; intro i hi
        linarith [mul_le_mul_of_nonneg_right (class_price g i hi).1 (Nat.cast_nonneg (e k i))]
      _ ≤ 2 * weight w (e k) := by
        rw [← Finset.mul_sum,weight]; apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
          mul_nonneg (Nat.cast_nonneg _) (pos i).le
      _ ≤ _ := by linarith [price k hk]
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [classDegree]
  obtain ⟨k,hk,q⟩ := exists_mem_eq_sup s hs (fun k => ∑ i ∈ band B w g, e k i)
  rw [classDegree,q]; exact single k hk

theorem class_multilinear (s : Finset K) (e : K → I → ℕ)
    (ml : ∀ k ∈ s, ∀ i, e k i ≤ 1) (g : ℕ) :
    classDegree s e B w g ≤ Fintype.card I := by
  apply Finset.sup_le; intro k hk
  apply le_trans (sum_le_sum (fun i _ => ml k hk i))
  simpa using card_le_univ (band B w g)

private def level (B w : ℝ) := Nat.log 2 ⌊B/w⌋₊

private theorem level_iff {u : ℝ} (hu : 0 < u) (le : u ≤ B) (g : ℕ) :
    g ≤ level B u ↔ u ≤ B*decay g := by
  have p := Nat.le_floor (show (↑(1:ℕ):ℝ) ≤ B/u by rw [Nat.cast_one,le_div_iff₀ hu,one_mul]; exact le)
  rw [dec,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),mul_comm]
  constructor
  · intro h
    have l := (Nat.pow_le_pow_right (by decide : 0 < 2) h).trans (Nat.pow_log_le_self 2 (by omega : ⌊B/u⌋₊ ≠ 0))
    apply (le_div_iff₀ hu).mp
    apply le_trans _ (Nat.floor_le (by have := hu.trans_le le; positivity : 0 ≤ B/u))
    exact_mod_cast l
  intro h
  have l : 2^g ≤ ⌊B/u⌋₊ := Nat.le_floor (by push_cast; exact (le_div_iff₀ hu).mpr h)
  by_contra! ne
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊B/u⌋₊).not_ge
    ((Nat.pow_le_pow_right (by decide : 0<2) (show level B u+1 ≤ g by omega)).trans l)

private def group (B : ℝ) (w : I → ℝ) (G : ℕ) (i : I) : ℕ ⊕ I :=
  if level B (w i) < G then .inl (level B (w i)) else .inr i

private def active (B : ℝ) (w : I → ℝ) := univ.filter fun i => w i ≤ B

private def slice (B : ℝ) (w : I → ℝ) (G : ℕ) (j : ℕ ⊕ I) :=
  (active B w).filter fun i => group B w G i = j

private theorem slice_band (hb : 0 < B) (pos : ∀ i, 0 < w i) {G g : ℕ} (hg : g < G) :
    slice B w G (.inl g) = band B w g := by
  ext i
  simp only [slice,active,mem_filter,mem_univ,true_and,band]
  constructor
  · rintro ⟨le,h⟩
    unfold group at h
    split at h
    · have eq := Sum.inl.inj h
      exact ⟨lt_of_not_ge (fun t => by have := (level_iff (pos i) le (g+1)).mpr t; omega),
        (level_iff (pos i) le g).mp eq.ge⟩
    · contradiction
  rintro ⟨l,r⟩
  have le := r.trans (mul_le_of_le_one_right hb.le (decay_le g))
  have a := (level_iff (pos i) le g).mpr r
  have t : ¬g+1 ≤ level B (w i) := fun h => l.not_ge ((level_iff (pos i) le _).mp h)
  exact ⟨le,by rw [group,ite_eq_left (by omega),show level B (w i)=g by omega]⟩

private theorem slice_cheap (pos : ∀ i, 0 < w i) (G : ℕ) (i : I) :
    (∀ j ∈ slice B w G (.inr i), j = i) ∧
    ∀ j ∈ slice B w G (.inr i), 0 < w j ∧ w j ≤ B*decay G := by
  have aux (j) (hj : j ∈ slice B w G (.inr i)) : j = i ∧ w j ≤ B*decay G := by
    obtain ⟨h,t⟩ := mem_filter.mp hj
    unfold group at t
    split at t
    · contradiction
    · rename_i ne
      exact ⟨Sum.inr.inj t,(level_iff (pos j) (mem_filter.mp h).2 _).mp (le_of_not_gt ne)⟩
  exact ⟨fun j hj => (aux j hj).1,fun j hj => ⟨pos j,(aux j hj).2⟩⟩

private def parts (I : Type) [Fintype I] (G : ℕ) : Finset (ℕ ⊕ I) := (range G).disjSum univ

private def extra (I : Type) [Fintype I] (B : ℝ) (D : ℕ → ℕ) (G h : ℕ) : ℕ ⊕ I → ℝ
  | .inl g => B*decay g*cap (D g) h (shift g)
  | .inr _ => (((16*Fintype.card I:ℕ):ℝ)+1)*(B*decay G)

private def loss (I : Type) [Fintype I] : ℕ ⊕ I → ℝ
  | .inl g => decay (shift g)/32
  | .inr _ => 1/(8*((16*Fintype.card I:ℕ):ℝ))

private theorem total_loss (G : ℕ) (hn : 0 < Fintype.card I) :
    (∑ g ∈ parts I G, loss I g) ≤ 3/128 := by
  rw [parts,sum_disjSum]
  simp only [loss,sum_const,card_univ,nsmul_eq_mul]
  have q : (Fintype.card I:ℝ) * (1/(8*((16*Fintype.card I:ℕ):ℝ))) = 1/128 := by
    push_cast; field_simp; ring
  rw [q]; linarith [schedule_small G]

private theorem total_extra (D : ℕ → ℕ) (hb : 0 < B) (hn : 0 < Fintype.card I)
    (G : ℕ) (hg : cutoffIndex (Fintype.card I) ≤ G) :
    (∑ g ∈ parts I G, extra I B D G (depth (profile D G)) g) ≤ 16777234*B := by
  have scale : (Fintype.card I:ℝ)^2 * decay G ≤ 1 := by
    rw [dec,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast (Nat.clog_le_iff_le_pow (by decide : 1<2)).mp hg
  have q : (Fintype.card I:ℝ) * (16*(Fintype.card I:ℝ)+1) ≤ 17*(Fintype.card I:ℝ)^2 := by
    nlinarith [show (1:ℝ) ≤ Fintype.card I by exact_mod_cast hn]
  rw [parts,sum_disjSum]
  simp only [extra,sum_const,card_univ,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,mul_assoc B,
    ← Finset.mul_sum]
  linarith [mul_le_mul_of_nonneg_left (paid D G) hb.le,
    mul_le_mul_of_nonneg_right q (mul_nonneg hb.le (decay_pos G).le),
    mul_le_mul_of_nonneg_left scale hb.le]

private theorem build_rules (s : Finset K) (e : K → I → ℕ) (hb : 0 < B)
    (pos : ∀ i, 0 < w i) (hn : 0 < Fintype.card I) (G h : ℕ) :
    ∃ P : ℕ ⊕ I → K → (I → ℝ) → ℝ, ∀ g ∈ parts I G,
      Good s (slice B w G g) w e h (extra I B (classDegree s e B w) G h g) (loss I g) (P g) := by
  have single (g : ℕ ⊕ I) : ∃ P, g ∈ parts I G →
      Good s (slice B w G g) w e h (extra I B (classDegree s e B w) G h g) (loss I g) P := by
    by_cases hg : g ∈ parts I G
    · suffices ∃ P, Good s (slice B w G g) w e h
          (extra I B (classDegree s e B w) G h g) (loss I g) P by
        obtain ⟨P,p⟩ := this; exact ⟨P,fun _ => p⟩
      cases g with
      | inl g =>
        have l := mem_range.mp (inl_mem_disjSum.mp hg)
        rw [slice_band hb pos l]
        exact heavy_rule s w e h (shift g) (classDegree s e B w g) _ (mul_nonneg hb.le (decay_pos g).le)
          _ (class_price g) (fun k hk => le_sup (f:=fun k => ∑ i ∈ band B w g, e k i) hk)
      | inr i =>
        have a := slice_cheap (B:=B) pos G i
        exact cheap_rule s w e h (16*Fintype.card I) (by positivity) _ (mul_nonneg hb.le (decay_pos G).le)
          i _ a.1 a.2
    exact ⟨fun _ _ => 0,fun h => (hg h).elim⟩
  choose P hp using single; exact ⟨P,hp⟩

private theorem assigned (G : ℕ) (i : I) (_hi : i ∈ active B w) :
    group B w G i ∈ parts I G := by
  unfold group parts; split
  · rename_i h; exact inl_mem_disjSum.mpr (mem_range.mpr h)
  · exact inr_mem_disjSum.mpr (mem_univ i)

private theorem split_value (s : Finset K) (α : K → ℝ) (e : K → I → ℕ)
    (pos : ∀ i, 0 < w i) (price : ∀ k ∈ s, weight w (e k) ≤ B)
    (G : ℕ) (y : ℕ ⊕ I → I → ℝ) :
    (∑ k ∈ s, (∏ g ∈ parts I G, partVal (slice B w G g) e k (y g))*α k) =
      value s α e (fun i => y (group B w G i) i) := by
  apply sum_congr rfl; intro k hk
  apply congrArg (· * α k)
  let f := fun i => y (group B w G i) i ^ e k i
  calc
    _ = ∏ g ∈ parts I G, ∏ i ∈ slice B w G g, f i := by
      apply prod_congr rfl; intro g _
      apply prod_congr rfl; intro i hi
      unfold f; rw [(mem_filter.mp hi).2]
    _ = ∏ i ∈ active B w, f i := prod_fiberwise_of_maps_to (assigned G) f
    _ = ∏ i, f i := by
      apply prod_subset (subset_univ _); intro i _ hn
      have q : e k i = 0 := by
        by_contra! ne
        have le : w i ≤ (e k i:ℝ)*w i := le_mul_of_one_le_left (pos i).le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ne)
        have b : (e k i:ℝ)*w i ≤ weight w (e k) :=
          single_le_sum (f:=fun j => e k j * w j)
            (fun j _ => mul_nonneg (Nat.cast_nonneg _) (pos j).le) (mem_univ i)
        exact hn (mem_filter.mpr ⟨mem_univ i,le.trans (b.trans (price k hk))⟩)
      simp [f,q]

omit [Fintype I] in
private theorem cost_prod (r : Finset Γ) (p : Γ → (I → ℝ) → ℝ) (a : Γ → ℝ)
    (h : ∀ i ∈ r, Cost w (a i) (p i)) :
    Cost w (∑ i ∈ r, a i) (fun z => ∏ i ∈ r, p i z) := by
  induction r using Finset.induction_on with
  | empty => simp only [sum_empty,prod_empty]; exact Cost.const _
  | insert i r hi ih =>
    simp only [sum_insert hi,prod_insert hi]
    exact (h _ (mem_insert_self ..)).mul (ih fun j hj => h _ (mem_insert_of_mem hj))

omit [Fintype I] in
private theorem cost_sum (s : Finset K) (p : K → (I → ℝ) → ℝ) (hb : 0 ≤ B)
    (h : ∀ k ∈ s, Cost w B (p k)) :
    Cost w B (fun z => ∑ k ∈ s, p k z) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact (Cost.const _).mono hb
  | insert i r hi ih =>
    simp only [sum_insert hi]
    exact (h _ (mem_insert_self ..)).add (ih fun j hj => h _ (mem_insert_of_mem hj))

set_option maxHeartbeats 700000 in
private theorem assemble (s : Finset K) (α : K → ℝ) (e : K → I → ℕ) (hb : 0 < B)
    (pos : ∀ i, 0 < w i) (hn : 0 < Fintype.card I) (G : ℕ) (hg : cutoffIndex (Fintype.card I) ≤ G)
    (price : ∀ k ∈ s, weight w (e k) ≤ B)
    (unit : ∀ y : I → ℝ, (∀ i, |y i| ≤ 1) → |value s α e y| ≤ 1) :
    let h := depth (profile (classDegree s e B w) G)
    ∃ R, Cost w (charge h * (16777236*B)) R ∧ ∀ z : I → ℝ, (∀ i, |z i| ≤ 1) →
      |value s α e (fun i => plateau (bits h) (z i)) - R z| ≤ 3/128 := by
  intro h
  let D := classDegree s e B w
  let r := parts I G
  obtain ⟨P,hP⟩ := build_rules s e hb pos hn G h
  refine ⟨fun z => ∑ k ∈ s, (∏ g ∈ r, P g k z)*α k,?_,?_⟩
  · have cp : 0 ≤ charge h := by unfold charge; positivity
    apply cost_sum _ _ (by positivity); intro k hk
    let a := fun g => charge h * (2*bill (slice B w G g) w e k + extra I B D G h g)
    have p := cost_prod (w:=w) r (fun g => P g k) a (fun g hg => (hP g hg).1 k hk)
    apply (p.mul (Cost.const (α k))).mono
    have joint : ∑ g ∈ r, bill (slice B w G g) w e k ≤ B := by
      apply le_trans _ (price k hk)
      unfold bill slice r
      rw [sum_fiberwise_of_maps_to (assigned (w:=w) (B:=B) G)]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
        mul_nonneg (Nat.cast_nonneg _) (pos i).le
    have q : ∑ g ∈ r, extra I B D G h g ≤ 16777234*B := total_extra D hb hn G hg
    unfold a
    rw [add_zero,← Finset.mul_sum,sum_add_distrib,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (by linarith) cp
  intro z hz
  have q := total_loss G hn
  have nn (g) (_ : g ∈ r) : 0 ≤ loss I g := by
    cases g with
    | inl g => exact div_nonneg (decay_pos _).le (by norm_num)
    | inr i => unfold loss; positivity
  have res := chain s (parts I G) α (fun g => partVal (slice B w G g) e)
    (fun _ i => plateau (bits h) (z i)) (fun g k => P g k z) (loss I) nn
    (q.trans (by norm_num)) (fun g hg => (hP g hg).2 ⟨z,hz⟩)
    (fun y hy => by rw [split_value s α e pos price G]; exact unit _ (fun i => hy _ i))
  rw [split_value s α e pos price G] at res
  exact res.trans q

/-! Convert the finite estimates to the natural logarithms in the statement.
`cutoffIndex n` is the ceiling of log base two of `n²`. -/
open Real

private theorem log_lower {x : ℝ} (hx : 0 < x) : 1-x⁻¹ ≤ log x := by
  have h := log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [log_inv] at h; linarith

private theorem log_two : (7:ℝ)/12 ≤ log 2 := by
  rw [show (2:ℝ) = 4/3*(3/2) by norm_num,log_mul (by norm_num) (by norm_num)]
  linarith [log_lower (by norm_num : (0:ℝ)<4/3),log_lower (by norm_num : (0:ℝ)<3/2)]

theorem depth_log {L : ℝ} (hl : 1 ≤ L) : (depth L:ℝ)+1 ≤ 4*log (2*L) := by
  let k := Nat.log 16 ⌊L⌋₊
  have nn : 0 < L := by linarith
  have nz : ⌊L⌋₊ ≠ 0 := Nat.ne_of_gt (Nat.le_floor (by simpa using hl : (↑(1:ℕ):ℝ) ≤ L))
  have le : (2:ℝ)^k ≤ L := by
    apply le_trans _ (Nat.floor_le nn.le)
    exact_mod_cast (Nat.pow_le_pow_left (by decide : 2 ≤ 16) k).trans (Nat.pow_log_le_self _ nz)
  have r := log_le_log (by positivity) le
  rw [log_pow] at r
  rw [log_mul (by norm_num) nn.ne',depth,Nat.cast_add,Nat.cast_one]
  change (k:ℝ)+1+1 ≤ _
  linarith [mul_le_mul_of_nonneg_left log_two (Nat.cast_nonneg k),log_two,log_nonneg hl]

private theorem log_base (n : ℕ) : 7/6 ≤ log (4+(n:ℝ)) := by
  have h := log_le_log (by norm_num : (0:ℝ)<2^2)
    (show (2:ℝ)^2 ≤ 4+n by linarith [Nat.cast_nonneg (α:=ℝ) n])
  rw [log_pow] at h; norm_num at h; linarith [log_two]

theorem cutoff_log (n : ℕ) (hn : 0 < n) : (cutoffIndex n:ℝ) ≤ 1+4*log (4+(n:ℝ)) := by
  by_cases h : 1 < n^2
  · let k := (Nat.clog 2 (n^2)).pred
    have r : (2:ℝ)^k ≤ (n:ℝ)^2 := by exact_mod_cast (Nat.pow_pred_clog_lt_self 2 h).le
    have b := log_le_log (by positivity) r
    rw [log_pow,log_pow] at b
    have q : cutoffIndex n ≤ k+1 := by unfold cutoffIndex k; rw [Nat.pred_eq_sub_one]; omega
    have l : (cutoffIndex n:ℝ) ≤ k+1 := by exact_mod_cast q
    push_cast at b
    linarith [mul_le_mul_of_nonneg_left log_two (Nat.cast_nonneg k),Nat.cast_nonneg (α:=ℝ) k,
      log_le_log (by positivity : 0 < (n:ℝ)) (show (n:ℝ) ≤ 4+n by linarith)]
  have z : cutoffIndex n ≤ 0 := (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr (by simpa using not_lt.mp h)
  rw [Nat.eq_zero_of_le_zero z,Nat.cast_zero]; linarith [log_base n]

theorem profile_loglog (D : ℕ → ℕ) (n : ℕ) (hn : 0 < n)
    (bound : ∀ g, decay g * D g ≤ 2) :
    log (2*profile D (cutoffIndex n)) ≤ 148*log (log (4+(n:ℝ))) := by
  have b := log_base n
  have pos : 0 < log (4+(n:ℝ)) := by linarith
  have l : 1/7 ≤ log (log (4+(n:ℝ))) := by
    have h := log_le_log (by norm_num : (0:ℝ)<7/6) b
    linarith [log_lower (by norm_num : (0:ℝ)<7/6)]
  apply le_trans (log_le_log (by linarith [profile_one D (cutoffIndex n)])
    (show 2*profile D (cutoffIndex n) ≤ 22*log (4+(n:ℝ)) by
      linarith [profile_linear D (cutoffIndex n) bound,cutoff_log n hn]))
  rw [log_mul (by norm_num) pos.ne']
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<22)]

def constant : ℝ := 9*29*(WeightedRounding.scale offset:ℝ)*16777236*4

theorem constant_nonneg : 0 ≤ constant := by unfold constant; positivity

theorem profile_round (s : Finset K) (α : K → ℝ) (e : K → I → ℕ) (hb : 0 < B)
    (pos : ∀ i, 0 < w i) (hn : 0 < Fintype.card I) (G : ℕ) (hg : cutoffIndex (Fintype.card I) ≤ G)
    (price : ∀ k ∈ s, weight w (e k) ≤ B)
    (unit : ∀ y : I → ℝ, (∀ i, |y i| ≤ 1) → |value s α e y| ≤ 1) :
    let L := profile (classDegree s e B w) G
    ∃ R, Cost w (constant * B * log (2*L)) R ∧ ∀ z : I → ℝ, (∀ i, |z i| ≤ 1) →
      |value s α e (fun i => plateau (bits (depth L)) (z i)) - R z| ≤ 3/128 := by
  intro L
  obtain ⟨R,p,q⟩ := assemble s α e hb pos hn G hg price unit
  refine ⟨R,p.mono ?_,q⟩
  have c : (cost offset (depth L):ℝ) ≤ 29*(WeightedRounding.scale offset:ℝ)*((depth L:ℝ)+1) := by
    exact_mod_cast cost_linear offset (depth L)
  have l : 1 ≤ L := profile_one _ _
  have b := c.trans (mul_le_mul_of_nonneg_left (depth_log l) (by positivity))
  change charge (depth L) * (16777236*B) ≤ _
  unfold charge constant
  linarith only [mul_le_mul_of_nonneg_right b hb.le]

/-- The truncated profile and dimension-only prices for one and the same
approximant, including arbitrarily large powers at arbitrarily small costs. -/
theorem truncated_round (s : Finset K) (α : K → ℝ) (e : K → I → ℕ) (hb : 0 < B)
    (pos : ∀ i, 0 < w i) (hn : 0 < Fintype.card I)
    (price : ∀ k ∈ s, weight w (e k) ≤ B)
    (unit : ∀ y : I → ℝ, (∀ i, |y i| ≤ 1) → |value s α e y| ≤ 1) :
    let L := profile (classDegree s e B w) (cutoffIndex (Fintype.card I))
    ∃ R, Cost w (constant * B * log (2*L)) R ∧
      Cost w (148 * constant * B * log (log (4+(Fintype.card I:ℝ)))) R ∧
      ∀ z : I → ℝ, (∀ i, |z i| ≤ 1) →
      |value s α e (fun i => plateau (bits (depth L)) (z i)) - R z| ≤ 3/128 := by
  intro L
  obtain ⟨R,p,q⟩ := profile_round s α e hb pos hn _ le_rfl price unit
  refine ⟨R,p,p.mono ?_,q⟩
  have l := profile_loglog _ _ hn (class_bound s e hb pos price)
  exact (mul_le_mul_of_nonneg_left l (mul_nonneg constant_nonneg hb.le)).trans_eq (by ring)

/-- For multilinear powers even the untruncated profile is logarithmic,
uniformly over the finite endpoint of the sum. -/
theorem multilinear_profile (s : Finset K) (e : K → I → ℕ) (hb : 0 < B)
    (pos : ∀ i, 0 < w i) (price : ∀ k ∈ s, weight w (e k) ≤ B)
    (ml : ∀ k ∈ s, ∀ i, e k i ≤ 1) (G : ℕ) :
    profile (classDegree s e B w) G ≤ 3+2*(Nat.clog 2 (Fintype.card I):ℝ) :=
  profile_multilinear _ G _ (class_bound s e hb pos price) (class_multilinear s e ml)

/-- Expand a weighted polynomial without imposing a common degree on
all the coordinates or assuming its monomials are square-free. -/
theorem presentation {p : (I → ℝ) → ℝ} (hp : Cost w B p) :
    ∃ (K : Type) (s : Finset K) (α : K → ℝ) (e : K → I → ℕ),
      (∀ k ∈ s, weight w (e k) ≤ B) ∧ p = value s α e := by
  induction hp with
  | const a =>
    refine ⟨Unit,univ,fun _ => a,fun _ _ => 0,by simp [weight],?_⟩
    funext y; simp [value]
  | var i =>
    refine ⟨Unit,univ,fun _ => 1,fun _ j => if i = j then 1 else 0,?_,?_⟩
    · simp [weight,ite_mul]
    · funext y; simp [value]
  | add _ _ ih jh =>
    obtain ⟨A,s,a,e,ha,rfl⟩ := ih
    obtain ⟨C,t,b,f,hb,rfl⟩ := jh
    refine ⟨A ⊕ C,s.disjSum t,Sum.elim a b,Sum.elim e f,?_,?_⟩
    · rintro (i|i) hi
      · exact ha _ (inl_mem_disjSum.mp hi)
      · exact hb _ (inr_mem_disjSum.mp hi)
    · funext y; simp only [value,sum_disjSum,Sum.elim_inl,Sum.elim_inr]
  | mul _ _ ih jh =>
    obtain ⟨A,s,a,e,ha,rfl⟩ := ih
    obtain ⟨C,t,b,f,hb,rfl⟩ := jh
    refine ⟨A × C,s ×ˢ t,fun p => a p.1*b p.2,fun p i => e p.1 i + f p.2 i,?_,?_⟩
    · rintro ⟨i,j⟩ h
      obtain ⟨l,r⟩ := mem_product.mp h
      simp only [weight,Nat.cast_add,add_mul,sum_add_distrib]
      exact add_le_add (ha i l) (hb j r)
    · funext y; unfold value
      rw [sum_product,sum_mul]; apply sum_congr rfl; intro i _
      rw [Finset.mul_sum]; apply sum_congr rfl; intro j _
      simp only [pow_add,prod_mul_distrib]; ring
  | mono _ le ih =>
    obtain ⟨A,s,a,e,ha,rfl⟩ := ih
    exact ⟨A,s,a,e,fun k hk => (ha k hk).trans le,rfl⟩

/-- The dimension-only estimate uses the project's `Cost` predicate on
both sides. Thus the result applies also to polynomials supplied as circuits. -/
theorem real_round {p : (I → ℝ) → ℝ} (hp : Cost w B p) (hb : 0 < B)
    (pos : ∀ i, 0 < w i) (hn : 0 < Fintype.card I)
    (unit : ∀ y : I → ℝ, (∀ i, |y i| ≤ 1) → |p y| ≤ 1) :
    ∃ h R, Cost w (148*constant*B*log (log (4+(Fintype.card I:ℝ)))) R ∧
      ∀ z : I → ℝ, (∀ i, |z i| ≤ 1) →
      |p (fun i => plateau (bits h) (z i)) - R z| ≤ 3/128 := by
  obtain ⟨K,s,α,e,price,rfl⟩ := presentation hp
  obtain ⟨R,_,b,q⟩ := truncated_round s α e hb pos hn price unit
  exact ⟨_,R,b,q⟩

/-! The analytic construction used a finite-order spline. Spend the spare
`1/128` of error on a C∞ replacement, without altering the polynomial. -/
open scoped ContDiff

private theorem poly_smooth {p : ℝ → ℝ} (hp : Deg (fun (_ : Unit) t => t) d p) :
    ContDiff ℝ ∞ p := by
  induction hp with
  | const => exact contDiff_const
  | var => exact contDiff_id
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => exact ih.mul jh
  | mono _ _ ih => exact ih

private theorem early {t : ℝ} (ht : |t| ≤ 1) (l : 5/16 ≤ t) (k : ℕ) :
    plateau k t = 1 := by
  have a := boost (t:=(t-1/4)/2) (by linarith) (by linarith [(abs_le.mp ht).2])
  have q : cutoff t = 1 := by rw [cutoff,outside (show 1/3 ≤ arg t from a)]; norm_num
  rw [plateau,splice,splice,q,cutoff_zero (by simpa using ht) (by linarith)]; ring

private def sw (t : ℝ) := smoothTransition (48*(t-5/16))

private theorem sw_zero {t : ℝ} (l : t ≤ 5/16) : sw t = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

private theorem sw_one {t : ℝ} (l : 1/3 ≤ t) : sw t = 1 :=
  smoothTransition.one_of_one_le (by linarith)

set_option maxHeartbeats 600000 in
theorem smooth_plateau (h : ℕ) {δ : ℝ} (p : 0 < δ) :
    ∃ H : ℝ → ℝ, ContDiff ℝ ∞ H ∧ (∀ t, 1/3 ≤ t → H t = 1) ∧
      (∀ t, t ≤ -(1/3) → H t = -1) ∧
      ∀ t, |t| ≤ 1 → |H t| ≤ 1 ∧ |H t - plateau (bits h) t| ≤ δ := by
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one (show 0 < δ/2 by positivity) (by norm_num : (1/4:ℝ)<1)
  have l : err j ≤ δ/2 := (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)).trans hj.le
  let Q := fun t => poly offset (bits h) j t / (1+err j)
  have q : ContDiff ℝ ∞ Q :=
    (poly_smooth (poly_degree (Deg.var (x:=fun (_ : Unit) (t : ℝ) => t) ()) offset (bits h) j)).div_const _
  let H := fun t => Q t+(1-Q t)*sw t-(1+Q t)*sw (-t)
  have ss : ContDiff ℝ ∞ sw := by unfold sw; fun_prop
  refine ⟨H,by unfold H; fun_prop,?_,?_,?_⟩
  · intro t ht; unfold H; rw [sw_one ht,sw_zero (by linarith)]; ring
  · intro t ht; unfold H; rw [sw_zero (t:=t) (by linarith),sw_one (by linarith)]; ring
  intro t ht
  have a := abs_le.mp (plateau_bound ht (bits h))
  have b := abs_le.mp (poly_error (Classical.choose_spec Round.sequence) ht h j)
  have r : err (h+j) ≤ err j := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have d : 0 < 1+err j := by linarith [err_pos j]
  have eq : Q t * (1+err j) = poly (Classical.choose Round.sequence) (bits h) j t :=
    div_mul_cancel₀ _ d.ne'
  have lo : -1 ≤ Q t := (mul_le_mul_iff_of_pos_right d).mp (by linarith)
  have hi : Q t ≤ 1 := (mul_le_mul_iff_of_pos_right d).mp (by linarith)
  have close : |Q t - plateau (bits h) t| ≤ δ := by
    rw [abs_le]; constructor <;> linarith [mul_le_mul_of_nonneg_right lo (err_pos j),
      mul_le_mul_of_nonneg_right hi (err_pos j)]
  have a₁ (s) : 0 ≤ sw s := smoothTransition.nonneg _
  have a₂ (s) : sw s ≤ 1 := smoothTransition.le_one _
  constructor
  · unfold H; rw [abs_le]
    constructor <;> nlinarith [a₁ t,a₁ (-t),a₂ t,a₂ (-t)]
  by_cases u : 5/16 ≤ t
  · unfold H; rw [early ht u,sw_zero (t:=-t) (by linarith),mul_zero,sub_zero]
    rw [early ht u,abs_le] at close
    rw [abs_le]; constructor <;> nlinarith [a₁ t,a₂ t]
  by_cases v : 5/16 ≤ -t
  · have en := early (t:=-t) (by simpa using ht) v (bits h)
    rw [plateau_odd] at en
    unfold H; rw [sw_zero (by linarith),mul_zero,add_zero,abs_le]
    rw [abs_le] at close
    constructor <;> nlinarith [a₁ (-t),a₂ (-t)]
  simpa only [H,sw_zero (le_of_not_ge u),sw_zero (le_of_not_ge v),mul_zero,add_zero,sub_zero] using close

/-- The freely chosen smooth-map conclusion of Theorem 1''. Both prices
hold for a single polynomial even when the exponents are unrestricted. -/
theorem smooth_round (s : Finset K) (α : K → ℝ) (e : K → I → ℕ) (hb : 0 < B)
    (pos : ∀ i, 0 < w i) (hn : 0 < Fintype.card I)
    (price : ∀ k ∈ s, weight w (e k) ≤ B)
    (unit : ∀ y : I → ℝ, (∀ i, |y i| ≤ 1) → |value s α e y| ≤ 1) :
    let L := profile (classDegree s e B w) (cutoffIndex (Fintype.card I))
    ∃ H : ℝ → ℝ, ContDiff ℝ ∞ H ∧ (∀ t, |t| ≤ 1 → |H t| ≤ 1) ∧
      (∀ t, 1/3 ≤ t → H t = 1) ∧ (∀ t, t ≤ -(1/3) → H t = -1) ∧
      ∃ R, Cost w (constant*B*log (2*L)) R ∧
        Cost w (148*constant*B*log (log (4+(Fintype.card I:ℝ)))) R ∧
        ∀ z : I → ℝ, (∀ i, |z i| ≤ 1) →
        |value s α e (fun i => H (z i)) - R z| ≤ 1/32 := by
  intro L
  obtain ⟨R,c,b,q⟩ := truncated_round s α e hb pos hn price unit
  let S := Set.univ.pi fun _ : I => Set.Icc (-1:ℝ) 1
  have compact : IsCompact S := isCompact_univ_pi fun _ => isCompact_Icc
  have cont : Continuous (value s α e) := by unfold value; fun_prop
  obtain ⟨δ,p,near⟩ := Metric.uniformContinuousOn_iff_le.mp
    (compact.uniformContinuousOn_of_continuous cont.continuousOn) (1/128) (by norm_num)
  obtain ⟨H,a,l,r,u⟩ := smooth_plateau (depth L) p
  refine ⟨H,a,fun t ht => (u t ht).1,l,r,R,c,b,fun z hz => ?_⟩
  have v := near (fun i => H (z i)) (fun i _ => abs_le.mp (u _ (hz i)).1)
    (fun i => plateau (bits (depth L)) (z i)) (fun i _ => abs_le.mp (plateau_bound (hz i) _))
    ((dist_pi_le_iff p.le).mpr (fun i => by rw [Real.dist_eq]; exact (u _ (hz i)).2))
  rw [Real.dist_eq] at v
  exact (abs_sub_le _ _ _).trans ((add_le_add v (q z hz)).trans (by norm_num))

/-! Boolean multilinearization and substitution. -/
omit [Fintype I] in
private theorem extend {v : I → ℕ} {p : Cube I → ℝ} (hp : Budget v bit d p) :
    ∃ P, Cost (fun i => (v i:ℝ)) d P ∧ ∀ z, p z = P (fun i => bit i z) := by
  induction hp with
  | const a => exact ⟨_,by simpa using Cost.const (μ:=fun i => (v i:ℝ)) a,fun _ => rfl⟩
  | var i => exact ⟨_,Cost.var i,fun _ => rfl⟩
  | add _ _ ih jh =>
    obtain ⟨P,a,b⟩ := ih; obtain ⟨Q,c,e⟩ := jh
    exact ⟨_,a.add c,fun z => congrArg₂ (· + ·) (b z) (e z)⟩
  | mul _ _ ih jh =>
    obtain ⟨P,a,b⟩ := ih; obtain ⟨Q,c,e⟩ := jh
    rw [Nat.cast_add]; exact ⟨_,a.mul c,fun z => congrArg₂ (· * ·) (b z) (e z)⟩
  | mono _ h ih =>
    obtain ⟨P,a,b⟩ := ih; exact ⟨P,a.mono (Nat.cast_le.mpr h),b⟩

private theorem parity_power (x : ℝ) (e : ℕ) : x^(e%2) = if e%2=1 then x else 1 := by
  split
  · rename_i h; rw [h,pow_one]
  · rename_i h; rw [show e%2=0 by omega,pow_zero]

private theorem parity_bit (b : Bool) (e : ℕ) : sgn b^e = sgn b^(e%2) := by
  conv_lhs => rw [← Nat.mod_add_div e 2,pow_add,pow_mul,sgn_sq,one_pow,mul_one]

/-- Obtain a real-cube multilinear presentation from the weighted Boolean
degree predicate. Cancellation of repeated powers only decreases price. -/
theorem multilinearize {v : I → ℕ} {p : Cube I → ℝ} (hp : Budget v bit d p) :
    ∃ (K : Type) (s : Finset K) (α : K → ℝ) (e : K → I → ℕ),
      (∀ k ∈ s, weight (fun i => (v i:ℝ)) (e k) ≤ d) ∧ (∀ k ∈ s, ∀ i, e k i ≤ 1) ∧
      Interpolate.value p = value s α e := by
  obtain ⟨P,q,eq⟩ := extend hp
  obtain ⟨K,s,α,e,price,rfl⟩ := presentation q
  refine ⟨K,s,α,fun k i => e k i % 2,fun k hk => ?_,fun k _ i => by dsimp; omega,?_⟩
  · apply le_trans _ (price k hk)
    apply sum_le_sum; intro i _
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.mod_le _ _)) (Nat.cast_nonneg _)
  let U := fun k => univ.filter fun i => e k i%2 = 1
  have char (k : K) (z : Cube I) : (∏ i, bit i z ^ e k i) = Interpolate.χ (U k) z := by
    unfold Interpolate.χ U; rw [prod_filter]
    exact prod_congr rfl fun i _ => (parity_bit _ _).trans (parity_power _ _)
  funext y
  unfold Interpolate.value
  simp only [eq,value,Finset.mul_sum,char,← mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl; intro k _
  rw [← sum_mul]
  change Interpolate.value (Interpolate.χ (U k)) y * _ = _
  rw [Interpolate.char_value]; unfold U; rw [prod_filter]
  exact congrArg (· * α k) (prod_congr rfl fun i _ => (parity_power _ _).symm)

variable {J' : I → Type} [∀ i, Fintype (J' i)]

set_option maxHeartbeats 600000 in
private theorem substitute (f : Promise (Cube I)) (g : ∀ i, Promise (Cube (J' i)))
    (p : Cube I → ℝ) (unit : ∀ z, |p z| ≤ 1) (legal : ∀ z b, f z = some b → 1/3 ≤ sgn b*p z)
    (h : ℕ) {R : (I → ℝ) → ℝ}
    (c : Cost (fun i => (bdeg (g i):ℝ)) B R)
    (q : ∀ z : I → ℝ, (∀ i, |z i| ≤ 1) →
      |Interpolate.value p (fun i => plateau (bits h) (z i)) - R z| ≤ 1/32) :
    (degree (blocks J') (wildcard f g):ℝ) ≤ 3*B := by
  choose P hp using fun i => optimal (ordinary _) (g i)
  let t := fun (z : Blocks J') i => P i (z i)
  have u (z : Blocks J') (i) : |t z i| ≤ 1 := (hp i).2.1 _
  have deg (i : I) : Deg (blocks J').coord (bdeg (g i)) (fun z => t z i) := by
    have l := (hp i).1.subst (y:=(blocks J').coord) (fun x => x i) (a:=1)
      (fun j => Deg.var (x:=(blocks J').coord) (Sigma.mk i j))
    rwa [mul_one] at l
  obtain ⟨k,price,D⟩ := c.subst (x:=(blocks J').coord) t zero_le_one
    (fun i => ⟨_,by rw [one_mul],deg i⟩)
  rw [one_mul] at price
  let Z := fun z => R (t z)/(33/32)
  let Y := fun z i => plateau (bits h) (t z i)
  have valid (z i) : |Y z i| ≤ 1 := plateau_bound (u z i) _
  have err (z) : |Interpolate.value p (Y z) - R (t z)| ≤ 1/32 := q _ (u z)
  have norm (z) : |Z z| ≤ 1 := by
    have a := abs_le.mp (err z)
    have b := abs_le.mp (Interpolate.bounded (valid z) unit)
    unfold Z; rw [abs_le]; constructor <;> linarith
  have b : degree (blocks J') (wildcard f g) ≤ 3^1*k := by
    apply minimum (p:=fun z => cubic (Z z))
    refine ⟨iter_deg (D.div (33/32)) 1,fun z => preserves (norm z) 1,?_⟩
    intro z w hz
    have agree (i) (b) (l : g i (z i) = some b) : Y z i = sgn b := by
      have a : 1/3 ≤ sgn b*t z i := (hp i).2.2 _ _ l
      unfold Y
      cases b <;> simp only [sgn,Bool.false_eq_true,ite_true,ite_false,one_mul,neg_one_mul] at a ⊢
      · rw [← neg_eq_iff_eq_neg,← plateau_odd]; exact plateau_one (by simpa using u z i) a _
      · exact plateau_one (u z i) a _
    have l := combine_legal f g p legal z (Y z) (valid z) agree w hz
    have a := abs_le.mp (err z); have r := abs_le.mp (norm z)
    cases w <;> simp only [sgn,Bool.false_eq_true,ite_true,ite_false,one_mul,neg_one_mul] at l ⊢
    · rw [← show cubic (-Z z) = -cubic (Z z) from odd 1 _]
      apply amplify_quarter _ (by linarith); unfold Z; linarith
    · apply amplify_quarter _ r.2; unfold Z; linarith
  apply (Nat.cast_le.mpr b).trans
  push_cast; linarith

/-- The profile price for *any* supplied presentation of an outer
multilinear interpolant, and the dimension price for the same witness. -/
theorem composition_profile (f : Promise (Cube I)) (g : ∀ i, Promise (Cube (J' i)))
    (pos : ∀ i, 0 < bdeg (g i)) (hn : 0 < Fintype.card I) (hb : 0 < B)
    (p : Cube I → ℝ) (unit : ∀ z, |p z| ≤ 1) (legal : ∀ z b, f z = some b → 1/3 ≤ sgn b*p z)
    (s : Finset K) (α : K → ℝ) (e : K → I → ℕ)
    (price : ∀ k ∈ s, weight (fun i => (bdeg (g i):ℝ)) (e k) ≤ B)
    (repr : Interpolate.value p = value s α e) :
    let L := profile (classDegree s e B (fun i => (bdeg (g i):ℝ))) (cutoffIndex (Fintype.card I))
    degree (blocks J') (composition f g) ≤ degree (blocks J') (wildcard f g) ∧
    (degree (blocks J') (wildcard f g):ℝ) ≤ 3*(constant*B*log (2*L)) ∧
    (degree (blocks J') (wildcard f g):ℝ) ≤ 3*(148*constant*B*log (log (4+(Fintype.card I:ℝ)))) := by
  intro L
  obtain ⟨R,c,a,q⟩ := truncated_round s α e hb (fun i => Nat.cast_pos.mpr (pos i)) hn price
    (fun y hy => by rw [← repr]; exact Interpolate.bounded hy unit)
  rw [← repr] at q
  have err := fun z hz => (q z hz).trans (by norm_num : (3:ℝ)/128 ≤ 1/32)
  exact ⟨degree_mono _ (composition_le_wildcard f g),substitute f g p unit legal (depth L) c err,
    substitute f g p unit legal (depth L) a err⟩

theorem composition_budget (f : Promise (Cube I)) (g : ∀ i, Promise (Cube (J' i)))
    (pos : ∀ i, 0 < bdeg (g i)) (hn : 0 < Fintype.card I)
    (p : Cube I → ℝ) (hp : Budget (fun i => bdeg (g i)) bit d p)
    (unit : ∀ z, |p z| ≤ 1) (legal : ∀ z b, f z = some b → 1/3 ≤ sgn b*p z) :
    (degree (blocks J') (wildcard f g):ℝ) ≤
      3*(148*constant*d*log (log (4+(Fintype.card I:ℝ)))) := by
  obtain ⟨K,s,α,e,price,_,repr⟩ := multilinearize hp
  by_cases h : 0 < d
  · exact (composition_profile f g pos hn (Nat.cast_pos.mpr h) p unit legal s α e price repr).2.2
  have eq : d=0 := by omega
  subst d
  have z (k : K) (hk : k ∈ s) (i) : e k i = 0 := by
    have l : (e k i:ℝ)*(bdeg (g i):ℝ) ≤ weight (fun j => (bdeg (g j):ℝ)) (e k) :=
      single_le_sum (f:=fun j => (e k j:ℝ)*(bdeg (g j):ℝ)) (fun _ _ => by positivity) (mem_univ i)
    have r := l.trans (price k hk)
    rw [Nat.cast_zero] at r
    by_contra ne
    exact (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero ne)) (Nat.cast_pos.mpr (pos i))).not_ge r
  rw [Nat.cast_zero,mul_zero,zero_mul]
  apply substitute f g p unit legal 0 (Cost.const (∑ k ∈ s, α k))
  intro y _
  rw [repr,value]
  have eq : (∑ k ∈ s, (∏ i, plateau (bits 0) (y i) ^ e k i)*α k) = ∑ k ∈ s, α k :=
    sum_congr rfl fun k hk => by simp [z k hk]
  rw [eq]; norm_num

/-- The weighted composition bound with the least Boolean outer cost and
the actual positive block costs. The case of zero outer cost is included. -/
theorem composition_upper {V : Fin n → Type} [∀ i, Fintype (V i)] (hn : 0 < n)
    (f : Promise (Cube (Fin n))) (g : ∀ i, Promise (Cube (V i))) (pos : ∀ i, 0 < bdeg (g i)) :
    ∃ d, IsLeast (outerApprox (fun i => bdeg (g i)) f) d ∧
      degree (blocks V) (composition f g) ≤ degree (blocks V) (wildcard f g) ∧
      (degree (blocks V) (wildcard f g):ℝ) ≤ 3*(148*constant*d*log (log (4+(n:ℝ)))) := by
  let v := fun i => bdeg (g i)
  have least : ∃ d, IsLeast (outerApprox v f) d :=
    ⟨_,(parity_degree_iff v pos f _).mp le_rfl,fun d hd => (parity_degree_iff v pos f d).mpr hd⟩
  obtain ⟨d,l⟩ := least
  obtain ⟨p,hp,u,b⟩ := l.1
  refine ⟨d,l,degree_mono _ (composition_le_wildcard f g),?_⟩
  have q := composition_budget f g pos (by simpa using hn) p hp u b
  rw [Fintype.card_fin] at q
  have same (F F' : Fintype (Blocks V)) :
      @degree _ _ _ F (blocks V) (wildcard f g) = @degree _ _ _ F' (blocks V) (wildcard f g) := by
    rw [Subsingleton.elim F F']
  apply le_trans _ q
  exact Nat.cast_le.mpr (same _ _).le

#check smooth_round
#print axioms smooth_round
#check truncated_round
#print axioms truncated_round
#print axioms quadratic_round
#print axioms cheap_round
#print axioms multilinear_profile
#print axioms profile_round
#check real_round
#print axioms real_round
#check composition_profile
#print axioms composition_profile
#check composition_upper
#print axioms composition_upper
end PartialComposition.RoundingProfile
