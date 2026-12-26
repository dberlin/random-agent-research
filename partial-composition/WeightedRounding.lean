module
public import SignedWitness
public import WeightedRadical

/-! The free choice of rounding in Theorem 1''.  A biased walk supplies
exponentially good polynomial gates.  We localize the approximants to a
fixed spline by a second gate: on the support of the spline the gate is
already near one, and near the origin it suppresses the approximation
error. This avoids differentiating a cutoff or taking a Chebyshev series. -/
@[expose] public section
noncomputable section
namespace PartialComposition.WeightedRounding
open Round Smooth Finset
open scoped Classical

variable {Ω I J : Type} {x : J → Ω → ℝ} {p : Ω → ℝ} {d : ℕ}

/-- The state is the multiplicative likelihood statistic of the walk. -/
def walk : ℕ → ℝ → ℝ → ℝ
  | 0, r, _ => if r ≤ 1 then 1 else 0
  | n+1, r, t => (1+t)/2 * walk n (r*(4/5)) t + (1-t)/2 * walk n (r*(5/4)) t

theorem walk_degree (hp : Deg x d p) (n : ℕ) (r : ℝ) :
    Deg x (n*d) (fun z => walk n r (p z)) := by
  induction n generalizing r with
  | zero => exact Deg.constant _
  | succ n ih =>
    rw [Nat.succ_mul, Nat.add_comm]; simp only [walk]
    exact ((((Deg.constant 1).add hp).div 2).mul (ih _)).add
      ((((Deg.constant 1).sub hp).div 2).mul (ih _))

theorem walk_bound {t : ℝ} (ht : |t| ≤ 1) (n : ℕ) (r : ℝ) (hr : 0 < r) :
    0 ≤ walk n r t ∧ walk n r t ≤ 1 ∧
    (1/3 ≤ t → 1 - walk n r t ≤ r*(19/20)^n) ∧
    (t ≤ -(1/3) → walk n r t ≤ (19/20)^n/r) := by
  induction n generalizing r with
  | zero =>
    rw [walk]; split
    · rename_i h; refine ⟨zero_le_one,le_rfl,fun _ => by simp [hr.le],fun _ => ?_⟩
      rw [pow_zero,le_div_iff₀ hr,one_mul]; exact h
    · refine ⟨le_rfl,zero_le_one,fun _ => by simp; linarith,fun _ => by positivity⟩
  | succ n ih =>
    obtain ⟨a,b,c,e⟩ := ih (r*(4/5)) (by positivity)
    obtain ⟨a',b',c',e'⟩ := ih (r*(5/4)) (by positivity)
    have h₁ : 0 ≤ (1+t)/2 := by linarith [(abs_le.mp ht).1]
    have h₂ : 0 ≤ (1-t)/2 := by linarith [(abs_le.mp ht).2]
    rw [walk,pow_succ]
    refine ⟨add_nonneg (mul_nonneg h₁ a) (mul_nonneg h₂ a'),?_,?_,?_⟩
    · linarith [mul_le_mul_of_nonneg_left b h₁,mul_le_mul_of_nonneg_left b' h₂]
    · intro h
      linarith [mul_le_mul_of_nonneg_left (c h) h₁,mul_le_mul_of_nonneg_left (c' h) h₂,
        mul_le_mul_of_nonneg_right h (show 0 ≤ r*(19/20)^n by positivity)]
    · intro h
      have l := mul_le_mul_of_nonneg_left (e h) h₁
      have u := mul_le_mul_of_nonneg_left (e' h) h₂
      rw [div_mul_eq_div_div] at l u
      linarith [mul_le_mul_of_nonneg_right h (show 0 ≤ (19/20)^n/r by positivity),
        show (19/20:ℝ)^n * (19/20) / r = ((19/20)^n/r)*(19/20) by ring]

/-- Choose the same fixed walk length multiplier for every accuracy. -/
def speed : ℕ := (exists_pow_lt_of_lt_one (by norm_num : (0:ℝ)<1/4)
  (by norm_num : (19/20:ℝ)<1)).choose

def gate (k : ℕ) (t : ℝ) := walk (speed*k) 1 (iter 12 t)

theorem gate_degree (hp : Deg x d p) (k : ℕ) :
    Deg x (speed*k*(3^12*d)) (fun z => gate k (p z)) := walk_degree (iter_deg hp 12) _ _

theorem gate_bound {t : ℝ} (ht : |t| ≤ 1) (k : ℕ) :
    0 ≤ gate k t ∧ gate k t ≤ 1 ∧ (1/32 ≤ t → 1-gate k t ≤ u k) ∧
    (t ≤ -(1/32) → gate k t ≤ u k) := by
  have v : (19/20:ℝ)^speed ≤ 1/4 :=
    (exists_pow_lt_of_lt_one (by norm_num : (0:ℝ)<1/4) (by norm_num : (19/20:ℝ)<1)).choose_spec.le
  have q : (19/20:ℝ)^(speed*k) ≤ u k := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) v _
  obtain ⟨l,r,a,b⟩ := walk_bound (preserves ht 12) (speed*k) 1 one_pos
  rw [abs_le] at ht
  refine ⟨l,r,fun h => (a (boost h ht.2)).trans (by rwa [one_mul]),fun h => ?_⟩
  have g := boost (t:=-t) (by linarith) (by linarith)
  rw [odd] at g
  exact (b (by linarith)).trans (by rwa [div_one])

def base (k : ℕ) (t : ℝ) := gate k t - gate k (-t)

def arg (t : ℝ) := iter 12 ((t-1/4)/2)

def cutoff (t : ℝ) := (1 + H (arg t))/2

def splice (k : ℕ) (t : ℝ) := (1-base k t)*cutoff t

def plateau (k : ℕ) (t : ℝ) := base k t + splice k t - splice k (-t)

theorem base_odd (k : ℕ) (t : ℝ) : base k (-t) = -base k t := by simp [base]

theorem base_bound {t : ℝ} (ht : |t| ≤ 1) (k : ℕ) :
    |base k t| ≤ 1 ∧ (1/32 ≤ t → 1-base k t ≤ 2*u k) := by
  obtain ⟨a,b,c,_⟩ := gate_bound ht k
  obtain ⟨l,r,_,e⟩ := gate_bound (t:=-t) (by simpa using ht) k
  unfold base; rw [abs_le]; exact ⟨⟨by linarith,by linarith⟩,fun h => by linarith [c h,e (by linarith)]⟩

theorem cutoff_bound (t : ℝ) : 0 ≤ cutoff t ∧ cutoff t ≤ 1 := by
  have := abs_le.mp (range_H (arg t)); unfold cutoff; constructor <;> linarith

theorem cutoff_zero {t : ℝ} (ht : |t| ≤ 1) (l : t ≤ 3/16) : cutoff t = 0 := by
  have h := boost (t:=-((t-1/4)/2)) (by linarith) (by linarith [(abs_le.mp ht).1])
  rw [odd] at h
  have e := outside (t:=-arg t) h
  rw [Hodd] at e; unfold cutoff; linarith

theorem plateau_bound {t : ℝ} (ht : |t| ≤ 1) (k : ℕ) : |plateau k t| ≤ 1 := by
  have a := abs_le.mp (base_bound ht k).1
  have b := cutoff_bound t
  have c := cutoff_bound (-t)
  unfold plateau splice; rw [base_odd,abs_le]
  constructor <;> nlinarith [a.1,a.2,b.1,b.2,c.1,c.2]

theorem plateau_one {t : ℝ} (ht : |t| ≤ 1) (l : 1/3 ≤ t) (k : ℕ) : plateau k t = 1 := by
  have a := boost (t:=(t-1/4)/2) (by linarith) (by linarith [(abs_le.mp ht).2])
  have q : cutoff t = 1 := by rw [cutoff,outside (show 1/3 ≤ arg t from a)]; norm_num
  rw [plateau,splice,splice,q,cutoff_zero (by simpa using ht) (by linarith)]; ring

theorem plateau_odd (k : ℕ) (t : ℝ) : plateau k (-t) = -plateau k t := by
  rw [plateau,plateau,base_odd,neg_neg]; ring

/-- The auxiliary gate switches strictly to the left of the support of `cutoff`.
Its degree grows only linearly in the requested number of bits. -/
def piece (B k j : ℕ) (t : ℝ) :=
  (1-base k t)*(gate (k+8*j+40) ((t-1/8)/2)*((1+approx (B+(j+2)) (arg t))/2))

def poly (B k : ℕ) : ℕ → ℝ → ℝ
  | 0, t => base k t
  | j+1, t => base k t + piece B k j t - piece B k j (-t)

theorem base_degree (hp : Deg x d p) (k : ℕ) :
    Deg x (speed*k*(3^12*d)) (fun z => base k (p z)) :=
  (gate_degree hp k).sub (gate_degree hp.neg k)

def scale (B : ℕ) := (50*speed + 1458*16*4^B)*3^12

theorem piece_degree (hp : Deg x d p) (B k j : ℕ) :
    Deg x (scale B*(k+1)*d*4^(j+1)) (fun z => piece B k j (p z)) := by
  have q := approx_deg (iter_deg ((hp.sub (Deg.constant (1/4))).div 2) 12) (B+(j+2))
  apply (((Deg.constant 1).sub (base_degree hp k)).mul
    ((gate_degree ((hp.sub (Deg.constant (1/8))).div 2) (k+8*j+40)).mul
      (((Deg.constant 1).add q).div 2))).mono
  have h : 1 ≤ (4:ℕ)^j := Nat.one_le_pow _ _ (by decide)
  have t : j < (4:ℕ)^j := Nat.lt_pow_self (by decide)
  have s : k+k+8*j+40 ≤ 50*(k+1)*4^j := by nlinarith
  unfold scale
  rw [pow_add,pow_add]
  apply le_trans _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 4) j.le_succ))
  have g := Nat.mul_le_mul_right (speed*(3^12*d)) s
  linarith [Nat.zero_le (1458*16*4^B*3^12*k*d*4^j)]

theorem poly_degree (hp : Deg x d p) (B k j : ℕ) :
    Deg x (scale B*(k+1)*d*4^j) (fun z => poly B k j (p z)) := by
  have h : speed*k*(3^12*d) ≤ scale B*(k+1)*d*4^j := by
    apply le_trans _ (Nat.le_mul_of_pos_right _ (by positivity))
    rw [show speed*k*(3^12*d) = speed*3^12*k*d by ring,scale]
    gcongr <;> omega
  cases j with
  | zero => exact (base_degree hp k).mono h
  | succ j =>
    exact (((base_degree hp k).mono h).add (piece_degree hp B k j)).sub (piece_degree hp.neg B k j)

theorem splice_small {t : ℝ} (ht : |t| ≤ 1) (k : ℕ) :
    |splice k t| ≤ 2*u k := by
  have b := base_bound ht k
  by_cases h : t ≤ 3/16
  · rw [splice,cutoff_zero ht h,mul_zero,abs_zero]; exact mul_nonneg (by norm_num) (up k).le
  have a := cutoff_bound t
  have p : 0 ≤ 1-base k t := sub_nonneg.mpr (abs_le.mp b.1).2
  rw [splice,abs_of_nonneg (mul_nonneg p a.1)]
  exact (mul_le_of_le_one_right p a.2).trans (b.2 (by linarith))

variable {B : ℕ} (seq : ∀ j t, |t| ≤ 1 → |approx (B+j) t - H t| ≤ err j)
include seq in
theorem piece_error {t : ℝ} (ht : |t| ≤ 1) (k j : ℕ) :
    |piece B k j t - splice k t| ≤ 4*u k*err (j+2) := by
  let g := gate (k+8*j+40) ((t-1/8)/2)
  let v := (1+approx (B+(j+2)) (arg t))/2
  have ht' := abs_le.mp ht
  obtain ⟨gp,gu,gh,gl⟩ := gate_bound (t:=(t-1/8)/2)
    (by rw [abs_le]; constructor <;> linarith) (k+8*j+40)
  have scale_eq : u (k+8*j+40) = u k*err (j+2) := by
    unfold err u; rw [← pow_add]; congr 1
  have eq : |v - cutoff t| ≤ err (j+2) := by
    have a := abs_le.mp (seq (j+2) (arg t)
      (preserves (by rw [abs_le]; constructor <;> linarith) 12))
    unfold v cutoff; rw [abs_le]; constructor <;> linarith [err_pos (j+2)]
  have a := base_bound ht k
  have b := abs_le.mp a.1
  have small₁ : |(1-base k t)*g| ≤ 2*u k := by
    rw [abs_of_nonneg (mul_nonneg (by linarith : 0 ≤ 1-base k t) gp)]
    by_cases h : 1/32 ≤ t
    · exact (mul_le_of_le_one_right (by linarith) gu).trans (a.2 h)
    have l : g ≤ u k := (gl (by linarith)).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
    exact mul_le_mul (by linarith) l gp (by norm_num)
  have small₂ : |(1-base k t)*((g-1)*cutoff t)| ≤ 2*(u k*err (j+2)) := by
    by_cases h : t ≤ 3/16
    · rw [cutoff_zero ht h,mul_zero,mul_zero,abs_zero,← scale_eq]
      exact mul_nonneg (by norm_num) (up _).le
    have l : |g-1| ≤ u k*err (j+2) := by
      rw [abs_of_nonpos (sub_nonpos.mpr gu),neg_sub,← scale_eq]
      exact gh (by linarith)
    rw [abs_mul,abs_mul,abs_of_nonneg (cutoff_bound t).1]
    exact mul_le_mul (by rw [abs_le]; constructor <;> linarith)
      ((mul_le_of_le_one_right (abs_nonneg _) (cutoff_bound t).2).trans l)
      (mul_nonneg (abs_nonneg _) (cutoff_bound t).1) (by norm_num)
  have split : piece B k j t - splice k t =
      (1-base k t)*g*(v-cutoff t) + (1-base k t)*((g-1)*cutoff t) := by
    unfold piece splice g v; ring
  rw [split]; apply (abs_add_le ..).trans
  rw [abs_mul ((1-base k t)*g)]
  have e := mul_le_mul small₁ eq (abs_nonneg _) (by linarith [up k])
  linarith

/-- At precision `h` the initial degree is linear in `h`, while the
entire error envelope is shifted by `h` scales. -/
def bits (h : ℕ) := 8*h+28

include seq in
theorem poly_error {t : ℝ} (ht : |t| ≤ 1) (h j : ℕ) :
    |poly B (bits h) j t - plateau (bits h) t| ≤ err (h+j) := by
  have hn : |-t| ≤ 1 := by simpa using ht
  cases j with
  | zero =>
    have a := abs_le.mp (splice_small ht (bits h))
    have b := abs_le.mp (splice_small hn (bits h))
    have e : u (bits h) = err (h+0)*(1/4)^4 := by
      unfold bits u err; rw [← pow_add]; congr 1
    rw [poly,plateau,abs_le]; constructor <;> linarith [err_pos (h+0)]
  | succ j =>
    have a := abs_le.mp (piece_error seq ht (bits h) j)
    have b := abs_le.mp (piece_error seq hn (bits h) j)
    have e : u (bits h)*err (j+2) = err (h+(j+1))*(1/4)^36 := by
      unfold bits u err; rw [← pow_add,← pow_add]; congr 1; omega
    rw [poly,plateau,abs_le]; constructor <;> linarith [err_pos (h+(j+1))]

/-! Truncation inside a class.  A shift by `h` in the analytic radii
divides the Taylor degree charge by `16^h`.  An extra reserve `16^a`
makes the error summable in the class index.  The cutoffs depend on
the envelope, not on the input polynomial or its individual summands. -/

open Disk Form
variable {F : Field Ω I} {c m : ℕ}

def cap (d h a : ℕ) := d/16^h + 16^a
def decay (j : ℕ) : ℝ := (1/2)^j

theorem decay_pos (j : ℕ) : 0 < decay j := by unfold decay; positivity

theorem decay_le (j : ℕ) : decay j ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem reserve (d h a j : ℕ) : a ≤ j + k (cap d h a) j := by
  by_cases e : a ≤ j
  · omega
  have g : 16^(a-j) ≤ k (cap d h a) j := by
    rw [k,Nat.le_div_iff_mul_le (by positivity),← pow_add,Nat.sub_add_cancel (by omega)]
    exact Nat.le_add_left ..
  have t : a-j < 16^(a-j) := Nat.lt_pow_self (by decide)
  omega

theorem growth (d h a j : ℕ) :
    radius (h+j)^d ≤ 2^(k (cap d h a) j + 1) := by
  apply (radius_power _ _).trans
  apply pow_le_pow_right₀ (by norm_num)
  unfold k cap; rw [pow_add,← Nat.div_div_eq_div_mul]
  exact Nat.succ_le_succ (Nat.div_le_div_right (Nat.le_add_right ..))

theorem inverse_radius (h j : ℕ) : 4/R (h+j) ≤ decay j/256 := by
  rw [R,div_div_eq_mul_div]
  have t : u (h+j) ≤ decay j := by
    apply le_trans (b:=u j)
    · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    · exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  linarith

theorem discard (d h a j : ℕ) (b : ℝ) (hb : 0 ≤ b) :
    b*2^(k (cap d h a) j+1)*(2/R (h+j))^(k (cap d h a) j+1)
      ≤ b*decay a*decay j/256 := by
  let N := k (cap d h a) j
  have t : 2*(2/R (h+j)) = u (h+j)/256 := by
    rw [R,div_div_eq_mul_div]; ring
  rw [mul_assoc,← mul_pow,t,mul_div_assoc, mul_assoc b]
  apply mul_le_mul_of_nonneg_left _ hb
  rw [pow_succ]
  have q : u (h+j) ≤ decay j * decay j := by
    rw [← sq,decay,← pow_mul,mul_comm j,pow_mul]
    norm_num
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have e : (u (h+j)/256)^N ≤ decay N :=
    pow_le_pow_left₀ (by linarith [up (h+j)]) (by linarith [small (h+j)]) _
  have l : decay N * decay j ≤ decay a := by
    unfold decay; rw [← pow_add,add_comm]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (reserve d h a j)
  calc
    _ ≤ decay N * ((decay j * decay j)/256) := mul_le_mul e
      (div_le_div_of_nonneg_right q (by norm_num)) (by linarith [up (h+j)]) (decay_pos N).le
    _ = (decay N * decay j) * (decay j/256) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right l (by linarith [decay_pos j])

def allowance (a j : ℕ) := decay a*((1-decay j)/64)

theorem error_step (h a j : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    b*decay a*decay j/256 + b*(1+4/R (h+j))*allowance a j ≤ b*allowance a (j+1) := by
  have t : 0 ≤ allowance a j := mul_nonneg (decay_pos _).le
    (div_nonneg (sub_nonneg.mpr (decay_le _)) (by norm_num))
  apply le_trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add_right (inverse_radius h j) 1) hb) t))
  have e : decay (j+1) = decay j/2 := by rw [decay,pow_succ,decay]; ring
  unfold allowance; rw [e]
  linarith [mul_nonneg (mul_nonneg hb (decay_pos a).le) (sq_nonneg (decay j)),
    mul_nonneg (mul_nonneg hb (decay_pos a).le) (decay_pos j).le]

def diff (A : ℕ → I → Ω → ℝ) (j : ℕ) (i : I) (z : Ω) := A (j+1) i z - A j i z

def cascade (A : ℕ → I → Ω → ℝ) (D : ℕ) : ℕ → Field Ω I → Field Ω I
  | 0, F => F
  | j+1, F => cascade A D j (cut F (diff A j) (k D j))

def evaluate (A : ℕ → I → Ω → ℝ) (D j : ℕ) (F : Field Ω I) (z : Ω) : ℂ :=
  cascade A D j F z (fun i => A 0 i z)

variable {A : ℕ → I → Ω → ℝ}

theorem diff_degree (D : ∀ j i, Deg x (m*4^j) (A j i)) (j : ℕ) (i : I) :
    Deg x (m*4^(j+1)) (diff A j i) :=
  (D _ _).sub ((D _ _).mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))))

/-- The base is charged to the *actual* degree `d`, not the shared cap
`D`. In particular the same operator can be budgeted monomial by monomial. -/
theorem evaluate_degree (D : ∀ j i, Deg x (m*4^j) (A j i)) (f : Form x d c F)
    (M j : ℕ) : ∃ P, Deg x (c+d*m+8*m*M) P ∧
      ∀ z, evaluate A M j F z = (P z:ℂ) := by
  suffices g : ∃ l, ∃ P, Deg x l P ∧ l+8*m*(M/4^j) ≤ c+d*m+8*m*M ∧
      ∀ z, evaluate A M j F z = (P z:ℂ) by
    obtain ⟨l,P,h,b,e⟩ := g
    exact ⟨P,h.mono ((Nat.le_add_right ..).trans b),e⟩
  induction j generalizing F c with
  | zero =>
    obtain ⟨P,e,g⟩ := f.apply_real (m:=m) (A 0) (fun i => by simpa using D 0 i)
    exact ⟨_,P,e,by simp,g⟩
  | succ j ih =>
    obtain ⟨l,P,e,b,q⟩ := ih (f.truncate _ (diff_degree D j) (k M j))
    exact ⟨l,P,e,by have := charge M j m; omega,q⟩

def Nearby (F : Field Ω I) (A : ℕ → I → Ω → ℝ) (M h j : ℕ) (b : ℝ) :=
  ∀ i < j, ∀ z w, (∀ t, ‖w t-(A i t z:ℂ)‖ ≤ δ (h+i)-δ (h+j)) →
    ‖F z w‖ ≤ b*2^(k M i+1)

theorem move {h j : ℕ} (e : ∀ i t z, |diff A i t z| ≤ 2*err (h+i))
    (t : I) (z : Ω) (s : ℂ) (r : ‖s‖ ≤ R (h+j)) :
    ‖(diff A j t z:ℂ)*s‖ ≤ δ (h+j)-δ (h+(j+1)) := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_comm,← Nat.add_assoc]
  exact (mul_le_mul r (e ..) (abs_nonneg _) ((norm_nonneg _).trans r)).trans (Smooth.space _)

set_option maxHeartbeats 600000 in
theorem cascade_error (h a j : ℕ) (D : ∀ j i, Deg x (m*4^j) (A j i))
    (e : ∀ i t z, |diff A i t z| ≤ 2*err (h+i))
    (f : Form x d c F) (b : ℝ) (hb : 0 ≤ b) (q : Nearby F A (cap d h a) h j b) :
    ∀ z, ‖F z (fun i => A j i z) - evaluate A (cap d h a) j F z‖ ≤ b*allowance a j := by
  induction j generalizing F c b with
  | zero => intro z; simp [evaluate,cascade,allowance,decay]
  | succ j ih =>
    let M := cap d h a
    have t := f.truncate _ (diff_degree D j) (k M j)
    have rp : 0 < R (h+j) := by linarith [large (h+j)]
    have pq : Nearby (cut F (diff A j) (k M j)) A M h j (b*(1+4/R (h+j))) := by
      intro i hi z w g; rw [cut,mul_right_comm b]
      apply Disk.sum_bound _ (large _) (by positivity); intro s r
      rw [(f.line_poly ..).eval]; apply q i (by omega); intro u
      rw [add_sub_right_comm]; apply (norm_add_le ..).trans
      linarith [g u,move e u z s r]
    intro z
    have v := ih t _ (by positivity) pq z
    let w := fun i => (A j i z:ℂ)
    have l := f.line_poly (diff A j) z w
    have g : ∀ s : ℂ, ‖s‖ ≤ R (h+j) →
        ‖(series (line F (diff A j) z w)).eval s‖ ≤ b*2^(k M j+1) := by
      intro s r; rw [l.eval]; apply q j (by omega); intro i
      rw [add_sub_cancel_left]; exact move e i z s r
    have y : (series (line F (diff A j) z w)).eval 1 = F z (fun i => A (j+1) i z) := by
      rw [l.eval,line]; congr 1; funext i; simp [w,diff]
    have r := (Disk.tail (k M j+1) (by linarith [large (h+j)] : 1 ≤ R (h+j)) g).trans
      (discard d h a j b hb)
    rw [y] at r
    exact (norm_sub_le_norm_sub_add_norm_sub _ (cut F (diff A j) (k M j) z w) _).trans
      ((add_le_add r v).trans (error_step h a j hb))

/-- A relative, rather than unit, norm bound permits successive substitutions. -/
theorem tube_relative (f : Form x d c F) (z : Ω) (b : ℝ) (hb : 0 < b)
    (unit : ∀ y : I → ℝ, (∀ i, |y i| ≤ 1) → ‖F z (fun i => y i)‖ ≤ b)
    (r : ℝ) (hr : 1 < r) (w : I → ℂ) (t : I → ℝ) (l : ∀ i, |t i| ≤ 1)
    (q : ∀ i, ‖w i-t i‖ ≤ (r-1)^2/(2*r)) : ‖F z w‖ ≤ b*r^d := by
  have g := f.mul (Form.scalar (Deg.const (x:=x) b⁻¹))
  have nn (v : ℂ) : ‖v*(b:ℂ)⁻¹‖ = ‖v‖/b := by
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb,div_eq_mul_inv]
  have h := Ellipse.growth g z (by
    intro y hy
    rw [Complex.ofReal_inv,nn,div_le_one hb]
    exact unit y hy) r hr w t l q
  rw [Complex.ofReal_inv,nn,div_le_iff₀ hb,Nat.add_zero,mul_comm] at h
  exact h

set_option maxHeartbeats 600000 in
theorem evaluate_error (h a : ℕ) (D : ∀ j i, Deg x (m*4^j) (A j i))
    (f : Form x d c F) (b : ℝ) (hb : 0 < b)
    (unit : ∀ z, ∀ y : I → ℝ, (∀ i, |y i| ≤ 1) → ‖F z (fun i => y i)‖ ≤ b)
    (Y : I → Ω → ℝ) (bound : ∀ i z, |Y i z| ≤ 1)
    (e : ∀ j i z, |A j i z - Y i z| ≤ err (h+j)) :
    ∀ z, ‖F z (fun i => Y i z) - evaluate A (cap d h a) (cap d h a) F z‖
      ≤ b*decay a/64 := by
  let M := cap d h a
  have Δ (j : ℕ) (i : I) (z : Ω) : |diff A j i z| ≤ 2*err (h+j) := by
    have l := abs_le.mp (e (j+1) i z)
    have u := abs_le.mp (e j i z)
    rw [← Nat.add_assoc] at l
    rw [diff,abs_le]; constructor <;> linarith [err_step (h+j)]
  have g (j : ℕ) (z : Ω) (w : I → ℂ) (q : ∀ i, ‖w i-(A j i z:ℂ)‖ ≤ δ (h+j)) :
      ‖F z w‖ ≤ b*2^(k M j+1) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (growth d h a j) hb.le)
    apply tube_relative f z b hb (unit z) _ (radius_gt _) w (fun i => Y i z) (fun i => bound i z)
    intro i
    apply le_trans _ (tube _)
    apply (norm_sub_le_norm_sub_add_norm_sub _ (A j i z:ℂ) _).trans
    exact add_le_add (q i) (by rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]; exact e ..)
  have l : Nearby F A M h M b := by
    intro j _ z w q; apply g j z w
    exact fun i => (q i).trans (sub_le_self _ (by unfold δ; positivity))
  intro z
  have q := cascade_error h a M D Δ f b hb.le l z
  let w := fun i => (A M i z:ℂ)
  let y := fun i z => Y i z - A M i z
  have p := f.line_poly y z w
  have t : ∀ s : ℂ, ‖s‖ ≤ R (h+M) →
      ‖(series (line F y z w)).eval s‖ ≤ b*2^(k M M+1) := by
    intro s hs; rw [p.eval]; apply g M z
    intro i; dsimp only [w,y]
    rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm,mul_comm]
    apply le_trans _ ((Smooth.space _).trans (sub_le_self _ (by unfold δ; positivity)))
    exact mul_le_mul hs (by linarith [e M i z,err_pos (h+M)]) (abs_nonneg _) ((norm_nonneg _).trans hs)
  have v := (Disk.tail (k M M+1) (by linarith [large (h+M)] : 1 ≤ R (h+M)) t).trans
    (discard d h a M b hb.le)
  have j0 : k M M = 0 := Nat.div_eq_of_lt (Nat.lt_pow_self (by decide : 1 < 16))
  rw [j0,partial_succ,p.eval,p.eval] at v
  have e₁ : line F y z w 1 = F z (fun i => Y i z) := by
    rw [line]; congr 1; funext i; simp [w,y]
  have e₀ : line F y z w 0 = F z w := by simp [line]
  simp only [e₁,e₀,partialSum,range_zero,sum_empty,add_zero] at v
  apply (norm_sub_le_norm_sub_add_norm_sub _ (F z w) _).trans
  apply (add_le_add v q).trans
  unfold allowance
  linarith [mul_nonneg (mul_nonneg hb.le (decay_pos a).le) (decay_pos M).le]

def cost (B h : ℕ) := scale B*(bits h+1)

theorem cost_linear (B h : ℕ) : cost B h ≤ 29*scale B*(h+1) := by
  unfold cost bits
  rw [mul_comm 29,mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

/-- The one-class operator for a fixed envelope `d`. All forms of
smaller slot degree `e` pay the base cost on `e` only. -/
def operator (B h a d : ℕ) (T : I → Ω → ℝ) (F : Field Ω I) (z : Ω) : ℝ :=
  (evaluate (fun j i u => poly B (bits h) j (T i u)) (cap d h a) (cap d h a) F z).re

theorem operator_degree {e : ℕ} (B h a d : ℕ) (T : I → Ω → ℝ)
    (D : ∀ i, Deg x m (T i)) (f : Form x e c F) :
    Deg x (c+e*(cost B h*m)+8*(cost B h*m)*cap d h a) (operator B h a d T F) := by
  obtain ⟨P,hp,q⟩ := evaluate_degree (m:=cost B h*m)
    (A:=fun j i u => poly B (bits h) j (T i u))
    (fun j i => poly_degree (D i) B _ _) f (cap d h a) (cap d h a)
  have e : operator B h a d T F = P := funext fun z => by rw [operator,q,Complex.ofReal_re]
  rwa [e]

/-- One choice of the spline offset works simultaneously for every
precision, envelope, class, and polynomial. -/
theorem class_round :
    ∃ B : ℕ, ∀ (Ω I J : Type) (x : J → Ω → ℝ) (T : I → Ω → ℝ)
      (F : Field Ω I) (d c m h a : ℕ) (b : ℝ), 0 < b →
      (∀ i, Deg x m (T i)) → (∀ i z, |T i z| ≤ 1) → Form x d c F →
      (∀ z, ∀ y : I → ℝ, (∀ i, |y i| ≤ 1) → ‖F z (fun i => y i)‖ ≤ b) →
      Deg x (c+d*(cost B h*m)+8*(cost B h*m)*cap d h a) (operator B h a d T F) ∧
      ∀ z, ‖F z (fun i => plateau (bits h) (T i z)) - (operator B h a d T F z:ℂ)‖
        ≤ b*decay a/64 := by
  obtain ⟨B,q⟩ := Round.sequence
  refine ⟨B,fun Ω I J x T F d c m h a b hb D t f unit =>
    ⟨operator_degree B h a d T D f,?_⟩⟩
  let A := fun j i z => poly B (bits h) j (T i z)
  have ad : ∀ j i, Deg x (cost B h*m*4^j) (A j i) := fun j i => poly_degree (D i) B _ _
  have err := evaluate_error h a ad f b hb unit (fun i z => plateau (bits h) (T i z))
    (fun i z => plateau_bound (t i z) _) (fun j i z => poly_error q (t i z) h j)
  obtain ⟨P,_,e⟩ := evaluate_degree ad f (cap d h a) (cap d h a)
  intro z
  have l := err z
  rw [e] at l
  change ‖_ - ((evaluate A _ _ F z).re:ℂ)‖ ≤ _
  rw [e,Complex.ofReal_re]; exact l

/-! Linearity and weighted accounting. -/

variable {G : Field Ω I}

theorem cut_add (f : Form x d c F) (g : Form x d c G) (y : I → Ω → ℝ) (k : ℕ) :
    cut (fun z w => F z w + G z w) y k =
      fun z w => cut F y k z w + cut G y k z w := by
  funext z w
  change partialSum _ (series (fun s => line F y z w s + line G y z w s)) = _
  rw [series_add (f.line_poly ..) (g.line_poly ..)]
  simp only [cut,partialSum,Polynomial.coeff_add,sum_add_distrib]

theorem cut_scale (f : Form x d c F) (q : Ω → ℝ) (y : I → Ω → ℝ) (k : ℕ) :
    cut (fun z w => F z w * (q z:ℂ)) y k =
      fun z w => cut F y k z w * (q z:ℂ) := by
  funext z w
  have l : series (line (fun z w => F z w * (q z:ℂ)) y z w) =
      series (line F y z w) * Polynomial.C (q z:ℂ) := by
    apply series_of; intro s
    rw [Polynomial.eval_mul,Polynomial.eval_C,(f.line_poly ..).eval]; rfl
  simp only [cut,l,partialSum,Polynomial.coeff_mul_C,sum_mul]

theorem evaluate_add (D : ∀ j i, Deg x (m*4^j) (A j i))
    (f : Form x d c F) (g : Form x d c G) (M j : ℕ) (z : Ω) :
    evaluate A M j (fun z w => F z w + G z w) z =
      evaluate A M j F z + evaluate A M j G z := by
  induction j generalizing c F G with
  | zero => rfl
  | succ j ih =>
    simp only [evaluate,cascade,cut_add f g]
    exact ih (f.truncate _ (diff_degree D j) _) (g.truncate _ (diff_degree D j) _)

theorem evaluate_scale (D : ∀ j i, Deg x (m*4^j) (A j i))
    (f : Form x d c F) (q : Ω → ℝ) (M j : ℕ) (z : Ω) :
    evaluate A M j (fun z w => F z w * (q z:ℂ)) z =
      evaluate A M j F z * (q z:ℂ) := by
  induction j generalizing c F with
  | zero => rfl
  | succ j ih =>
    simp only [evaluate,cascade,cut_scale f]
    exact ih (f.truncate _ (diff_degree D j) _)

theorem operator_sum {K : Type} (S : Finset K) (B h a d : ℕ) (T : I → Ω → ℝ)
    (D : ∀ i, Deg x m (T i)) (P : K → Field Ω I)
    (f : ∀ i ∈ S, Form x d c (P i)) (z : Ω) :
    operator B h a d T (fun z w => ∑ i ∈ S, P i z w) z =
      ∑ i ∈ S, operator B h a d T (P i) z := by
  classical
  let A := fun j i z => poly B (bits h) j (T i z)
  have ad : ∀ j i, Deg x (cost B h*m*4^j) (A j i) := fun j i => poly_degree (D i) B _ _
  induction S using Finset.induction_on with
  | empty =>
    have q := evaluate_scale ad (Form.zero (I:=I) (x:=x) (d:=d) (c:=c)) (fun _ => 0)
      (cap d h a) (cap d h a) z
    simp only [Complex.ofReal_zero,mul_zero] at q
    simp only [sum_empty,operator]
    exact congrArg Complex.re q
  | insert i S hi ih =>
    have p : ∀ j ∈ S, Form x d c (P j) := fun j hj => f _ (mem_insert_of_mem hj)
    simp only [sum_insert hi,← ih p]
    unfold operator
    rw [evaluate_add ad (f i (mem_insert_self ..)) (Form.sum S P p),Complex.add_re]

theorem operator_scale (B h a d : ℕ) (T : I → Ω → ℝ)
    (D : ∀ i, Deg x m (T i)) (f : Form x d c F) (q : Ω → ℝ) (z : Ω) :
    operator B h a d T (fun z w => F z w * (q z:ℂ)) z =
      operator B h a d T F z * q z := by
  let A := fun j i z => poly B (bits h) j (T i z)
  have ad : ∀ j i, Deg x (cost B h*m*4^j) (A j i) := fun j i => poly_degree (D i) B _ _
  unfold operator
  rw [evaluate_scale ad f,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

open Weighted

/-- Transfer a total-degree construction on one class to the original
weighted generators, without charging inactive coordinates. -/
theorem reprice {w : J → ℕ} {T : I → Ω → ℝ} (D : ∀ i, Budget w x m (T i))
    (hp : Deg T d p) : Budget w x (d*m) p := by
  induction hp with
  | const => exact Budget.constant _
  | var i => simpa using D i
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => rw [Nat.add_mul]; exact ih.mul jh
  | mono _ h ih => exact ih.mono (Nat.mul_le_mul_right _ h)

theorem operator_budget {w : J → ℕ} {e : ℕ} (B h a d : ℕ) (T : I → Ω → ℝ)
    (D : ∀ i, Budget w x m (T i)) (f : Form T e 0 F) :
    Budget w x (cost B h * (e*m + 8*m*cap d h a)) (operator B h a d T F) := by
  apply (reprice D (operator_degree B h a d T (fun i => Deg.var i) f)).mono
  exact le_of_eq (by ring)

/-! Tensor the class operators.  The input polynomial is presented as
a finite sum of products; repeated occurrences of a variable share a
single slot via `σ`. No independence or multilinearity is required. -/

variable {K Γ V : Type}

def monomial (σ : V → I) (S : Finset V) : Field Ω I :=
  fun _ w => ∏ i ∈ S, w (σ i)

theorem monomial_form (x : J → Ω → ℝ) (σ : V → I) (S : Finset V) :
    Form x S.card 0 (monomial σ S) := by
  induction S using Finset.induction_on with
  | empty =>
    unfold monomial
    simpa only [prod_empty,card_empty,Complex.ofReal_one] using
      (Form.scalar (I:=I) (Deg.const (x:=x) 1))
  | insert i S hi ih =>
    rw [card_insert_of_notMem hi]
    convert ih.slot (σ i) using 1
    funext z w; rw [monomial,monomial,prod_insert hi,mul_comm]

def tensor (s : Finset Γ) (S : Finset K) (α : K → ℝ) (f : K → Γ → ℝ) : ℝ :=
  ∑ k ∈ S, (∏ g ∈ s, f k g)*α k

def term (U : K → Γ → Finset V) (σ : Γ → V → I) (y : Γ → I → ℝ) (k : K) (g : Γ) :=
  ∏ i ∈ U k g, y g (σ g i)

def rounded (U : K → Γ → Finset V) (σ : Γ → V → I) (T : Γ → I → Ω → ℝ)
    (B h : ℕ) (a D : Γ → ℕ) (z : Ω) (k : K) (g : Γ) :=
  operator B h (a g) (D g) (T g) (monomial (σ g) (U k g)) z

def inflation (a : Γ → ℕ) (s : Finset Γ) :=
  ∏ g ∈ s, (1+decay (a g)/64)

theorem inflation_pos (a : Γ → ℕ) (s : Finset Γ) : 0 < inflation a s := by
  apply prod_pos; intro g _; have := decay_pos (a g); positivity

private theorem class_estimate (s : Finset K) (U : K → Finset V) (σ : V → I)
    (T : I → Ω → ℝ) (t : ∀ i z, |T i z| ≤ 1)
    (q : K → Ω → ℝ) (d h a : ℕ) (D : ∀ k ∈ s, (U k).card ≤ d)
    (b : ℝ) (hb : 0 < b)
    (unit : ∀ z, ∀ y : I → ℝ, (∀ i, |y i| ≤ 1) →
      |∑ k ∈ s, (∏ i ∈ U k, y (σ i))*q k z| ≤ b)
    (offset : ∀ j t, |t| ≤ 1 → |approx (B+j) t - H t| ≤ err j) (z : Ω) :
    |(∑ k ∈ s, (∏ i ∈ U k, plateau (bits h) (T (σ i) z))*q k z) -
      ∑ k ∈ s, operator B h a d T (monomial σ (U k)) z * q k z| ≤ b*decay a/64 := by
  let X := fun p : Ω → ℝ => p
  let P : K → Field Ω I := fun k z w => monomial σ (U k) z w * (q k z:ℂ)
  let L : Field Ω I := fun z w => ∑ k ∈ s, P k z w
  have tm (k : K) (hk : k ∈ s) : Form X d 0 (monomial σ (U k)) :=
    (monomial_form X _ _).mono (D k hk) le_rfl
  have pm (k : K) (hk : k ∈ s) : Form X d 1 (P k) := by
    simpa only [Nat.add_zero,Nat.zero_add] using
      (tm k hk).mul (Form.scalar (Deg.var (x:=X) (q k)))
  have f : Form X d 1 L := Form.sum s P pm
  have real (z : Ω) (y : I → ℝ) :
      L z (fun i => y i) = ((∑ k ∈ s, (∏ i ∈ U k, y (σ i))*q k z : ℝ):ℂ) := by
    simp only [L,P,monomial,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_prod]
  have norm : ∀ z, ∀ y : I → ℝ, (∀ i, |y i| ≤ 1) → ‖L z (fun i => y i)‖ ≤ b := by
    intro z y hy; rw [real,Complex.norm_real,Real.norm_eq_abs]; exact unit z y hy
  have degree (i : I) : Deg X 1 (T i) := Deg.var _
  let A := fun j i z => poly B (bits h) j (T i z)
  have ad : ∀ j i, Deg X (cost B h*1*4^j) (A j i) := fun j i => poly_degree (degree i) B _ _
  have e := evaluate_error h a ad f b hb norm (fun i z => plateau (bits h) (T i z))
    (fun i z => plateau_bound (t i z) _) (fun j i z => poly_error offset (t i z) h j) z
  have r := (Complex.abs_re_le_norm _).trans e
  rw [Complex.sub_re,real,Complex.ofReal_re] at r
  have eq : operator B h a d T L z =
      ∑ k ∈ s, operator B h a d T (monomial σ (U k)) z * q k z := by
    rw [show L = _ from (rfl : L = fun z w => ∑ k ∈ s, P k z w),operator_sum s B h a d T degree P pm]
    exact sum_congr rfl fun k hk => operator_scale B h a d T degree (tm k hk) (q k) z
  rw [← eq]; exact r

set_option maxHeartbeats 700000 in
private theorem tensor_error (s : Finset Γ) (S : Finset K) (α : K → ℝ)
    (U : K → Γ → Finset V) (σ : Γ → V → I) (T : Γ → I → Ω → ℝ)
    (h : ℕ) (a D : Γ → ℕ) (t : ∀ g i z, |T g i z| ≤ 1)
    (bound : ∀ k ∈ S, ∀ g ∈ s, (U k g).card ≤ D g)
    (unit : ∀ y : Γ → I → ℝ, (∀ g i, |y g i| ≤ 1) → |tensor s S α (term U σ y)| ≤ 1)
    (offset : ∀ j t, |t| ≤ 1 → |approx (B+j) t - H t| ≤ err j) (z : Ω) :
    |tensor s S α (term U σ (fun g i => plateau (bits h) (T g i z))) -
      tensor s S α (rounded U σ T B h a D z)| ≤ inflation a s - 1 := by
  classical
  induction s using Finset.induction_on generalizing α z with
  | empty => simp [tensor,inflation]
  | insert g s hg ih =>
    let β (y : I → ℝ) (k : K) := (∏ i ∈ U k g, y (σ g i))*α k
    let q (k : K) (z : Ω) := (∏ j ∈ s, rounded U σ T B h a D z k j)*α k
    have rest (k : K) (hk : k ∈ S) (j : Γ) (hj : j ∈ s) : (U k j).card ≤ D j :=
      bound k hk j (mem_insert_of_mem hj)
    have restricted (y : I → ℝ) (hy : ∀ i, |y i| ≤ 1) (v : Γ → I → ℝ) (hv : ∀ j i, |v j i| ≤ 1) :
        |tensor s S (β y) (term U σ v)| ≤ 1 := by
      let u := Function.update v g y
      have hu (j : Γ) (i : I) : |u j i| ≤ 1 := by
        by_cases e : j = g
        · subst j; simpa [u] using hy i
        · simpa [u,e] using hv j i
      apply le_trans _ (unit u hu)
      apply le_of_eq; congr 1; unfold tensor; apply sum_congr rfl; intro k _
      have r : (∏ j ∈ s, term U σ u k j) = ∏ j ∈ s, term U σ v k j := by
        apply prod_congr rfl; intro j hj
        have ne : j ≠ g := by rintro rfl; contradiction
        simp [term,u,ne]
      rw [prod_insert hg,r]
      simp only [β,term,u,Function.update_self]; ring
    have idR (y : I → ℝ) (z : Ω) :
        tensor s S (β y) (rounded U σ T B h a D z) =
        ∑ k ∈ S, (∏ i ∈ U k g, y (σ g i))*q k z := by
      unfold tensor β q; apply sum_congr rfl; intro k _; ring
    let Y := fun z g i => plateau (bits h) (T g i z)
    have valid (z : Ω) (g : Γ) (i : I) : |Y z g i| ≤ 1 := plateau_bound (t _ _ _) _
    have norm (z : Ω) (y : I → ℝ) (hy : ∀ i, |y i| ≤ 1) :
        |∑ k ∈ S, (∏ i ∈ U k g, y (σ g i))*q k z| ≤ inflation a s := by
      rw [← idR]
      have e := abs_le.mp (ih (β y) rest (restricted y hy) z)
      have l := abs_le.mp (restricted y hy (Y z) (valid z))
      change -1 ≤ tensor s S (β y) (term U σ (fun j i => plateau (bits h) (T j i z))) ∧
        tensor s S (β y) (term U σ (fun j i => plateau (bits h) (T j i z))) ≤ 1 at l
      rw [abs_le]; constructor <;> linarith
    have step := class_estimate S (fun k => U k g) (σ g) (T g) (t g) q (D g) h (a g)
      (fun k hk => bound k hk g (mem_insert_self ..)) _ (inflation_pos a s) norm offset z
    have prev := ih (β (Y z g)) rest (restricted _ (valid z g)) z
    have e₁ : tensor (insert g s) S α (term U σ (Y z)) =
        tensor s S (β (Y z g)) (term U σ (Y z)) := by
      unfold tensor β; apply sum_congr rfl; intro k _; rw [prod_insert hg,term]; ring
    have e₂ : tensor (insert g s) S α (rounded U σ T B h a D z) =
        ∑ k ∈ S, operator B h (a g) (D g) (T g) (monomial (σ g) (U k g)) z * q k z := by
      unfold tensor q; apply sum_congr rfl; intro k _; rw [prod_insert hg,mul_assoc]; rfl
    change |tensor (insert g s) S α (term U σ (Y z)) - _| ≤ _
    rw [e₁,e₂]
    refine (abs_sub_le _ (tensor s S (β (Y z g)) (rounded U σ T B h a D z)) _).trans ?_
    apply (add_le_add prev (by rw [idR]; exact step : |tensor s S (β (Y z g))
      (rounded U σ T B h a D z) - _| ≤ inflation a s*decay (a g)/64)).trans
    rw [inflation, inflation,prod_insert hg]; exact le_of_eq (by ring)

theorem budget_product {w : J → ℕ} (s : Finset Γ) (m : Γ → ℕ) (P : Γ → Ω → ℝ)
    (h : ∀ g ∈ s, Budget w x (m g) (P g)) :
    Budget w x (∑ g ∈ s, m g) (fun z => ∏ g ∈ s, P g z) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact Budget.constant _
  | insert g s hg ih =>
    simp only [sum_insert hg,prod_insert hg]
    exact (h _ (mem_insert_self ..)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

/-- Classwise weighted rounding with explicit, freely chosen precision
and reserve schedule. Each original monomial pays its own base cost. -/
theorem tensor_round {w : J → ℕ} (s : Finset Γ) (S : Finset K) (α : K → ℝ)
    (U : K → Γ → Finset V) (σ : Γ → V → I) (T : Γ → I → Ω → ℝ)
    (h : ℕ) (a D m : Γ → ℕ) (t : ∀ g i z, |T g i z| ≤ 1)
    (price : ∀ g ∈ s, ∀ i, Budget w x (m g) (T g i))
    (bound : ∀ k ∈ S, ∀ g ∈ s, (U k g).card ≤ D g)
    (joint : ∀ k ∈ S, (∑ g ∈ s, (U k g).card*m g) ≤ d)
    (unit : ∀ y : Γ → I → ℝ, (∀ g i, |y g i| ≤ 1) → |tensor s S α (term U σ y)| ≤ 1) :
    ∃ P, Budget w x (29*scale (Classical.choose Round.sequence)*(h+1)*
        (d + ∑ g ∈ s, 8*m g*cap (D g) h (a g))) P ∧
      ∀ z, |tensor s S α (term U σ (fun g i => plateau (bits h) (T g i z))) - P z| ≤
        inflation a s - 1 := by
  let B := Classical.choose Round.sequence
  refine ⟨fun z => tensor s S α (rounded U σ T B h a D z),?_,
    tensor_error s S α U σ T h a D t bound unit (Classical.choose_spec Round.sequence)⟩
  apply Budget.sum; intro k hk
  have p := budget_product (w:=w) (x:=x) s
    (fun g => cost B h*((U k g).card*m g + 8*m g*cap (D g) h (a g)))
    (fun g z => rounded U σ T B h a D z k g)
    (fun g hg => operator_budget B h (a g) (D g) (T g) (price g hg)
      (monomial_form (T g) (σ g) (U k g)))
  apply (p.mul (Budget.const (α k))).mono
  rw [Nat.add_zero,← Finset.mul_sum,sum_add_distrib]
  exact Nat.mul_le_mul (cost_linear B h) (Nat.add_le_add_right (joint k hk) _)

/-! Dyadic cost classes: the reserve increases by a factor 16 every
eight classes, so its cost and the error are both summable. -/

def schedule (g : ℕ) := g/8+4

private def potential (g : ℕ) : ℝ := (16-↑(g%8))*decay (g/8)

private theorem potential_step (g : ℕ) :
    potential (g+1)+decay (g/8) = potential g := by
  unfold potential
  by_cases h : g%8 = 7
  · rw [show (g+1)%8 = 0 by omega,show (g+1)/8 = g/8+1 by omega,h,decay,decay,pow_succ]
    norm_num; ring
  · rw [show (g+1)%8 = g%8+1 by omega,show (g+1)/8 = g/8 by omega]
    push_cast; ring

theorem decay_sum (n : ℕ) : (∑ g ∈ range n, decay (g/8)) ≤ 16 := by
  have h : (∑ g ∈ range n, decay (g/8)) + potential n = 16 := by
    induction n with
    | zero => norm_num [potential,decay]
    | succ n ih => rw [sum_range_succ,add_assoc,add_comm (decay _),potential_step,ih]
  have p : 0 ≤ potential n := by
    apply mul_nonneg _ (decay_pos _).le
    exact sub_nonneg.mpr (by exact_mod_cast (show n%8 ≤ 16 by omega))
  linarith

theorem schedule_error (n : ℕ) : inflation schedule (range n) - 1 ≤ 1/32 := by
  have h : inflation schedule (range n) - 1 ≤ (∑ g ∈ range n, decay (g/8))/512 := by
    induction n with
    | zero => simp [inflation]
    | succ n ih =>
      have m : inflation schedule (range n) ≤ 2 := by linarith [decay_sum n]
      have t : decay (schedule n) = decay (n/8)/16 := by
        rw [schedule,decay,pow_add,decay]; ring
      rw [sum_range_succ,inflation,prod_range_succ,t]
      unfold inflation at ih m
      linarith [mul_le_mul_of_nonneg_right m (decay_pos (n/8)).le]
  linarith [decay_sum n]

variable {n : ℕ} {m D : ℕ → ℕ}

private theorem reserve_cost (price : ∀ g ∈ range n, m g * 2^g ≤ d) :
    (∑ g ∈ range n, m g * 16^(schedule g)) ≤ 1048576*d := by
  have single (g : ℕ) (hg : g ∈ range n) :
      (m g:ℝ) * 16^(schedule g) ≤ (16^4*d:ℝ)*decay (g/8) := by
    have p : m g * (16^(g/8)*2^(g/8)) ≤ d := by
      rw [← mul_pow,show (16:ℕ)*2 = 2^5 by norm_num,← pow_mul]
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))).trans (price g hg)
    have q : (m g:ℝ) * (16^(g/8)*2^(g/8)) ≤ d := by exact_mod_cast p
    rw [schedule,pow_add,decay,div_pow,one_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith
  have h := sum_le_sum single
  rw [← Finset.mul_sum] at h
  have t := h.trans (mul_le_mul_of_nonneg_left (decay_sum n)
    (by positivity : (0:ℝ) ≤ 16^4*d))
  have l : (∑ g ∈ range n, (m g:ℝ) * 16^(schedule g)) ≤ 1048576*(d:ℝ) := by linarith
  exact_mod_cast l

/-- Logarithmic precision in the ratio of the sum of the classwise
maxima to the joint cost, with integer division before the logarithm. -/
def precision (n d : ℕ) (m D : ℕ → ℕ) :=
  Nat.log 16 ((∑ g ∈ range n, m g*D g)/d)+1

theorem profile_cost (hd : 0 < d) (price : ∀ g ∈ range n, m g * 2^g ≤ d)
    (D : ℕ → ℕ) :
    d + (∑ g ∈ range n, 8*m g*cap (D g) (precision n d m D) (schedule g)) ≤ 8388617*d := by
  let h := precision n d m D
  have bound : (∑ g ∈ range n, m g*D g) < 16^h*d :=
    (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_pow_succ_log_self (by decide : 1 < 16) _)
  have hit : (∑ g ∈ range n, m g*(D g/16^h)) ≤ d := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 16^h)
    rw [sum_mul,mul_comm d]
    refine le_trans (sum_le_sum ?_) bound.le
    intro g _; rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)
  have r := reserve_cost price
  have split (g : ℕ) : 8*m g*cap (D g) h (schedule g) =
      8*(m g*(D g/16^h)) + 8*(m g*16^(schedule g)) := by unfold cap; ring
  change d + (∑ g ∈ range n, 8*m g*cap (D g) h (schedule g)) ≤ _
  simp_rw [split]
  rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]; omega

def multiplier := 29*scale (Classical.choose Round.sequence)*8388617

/-- Weighted rounding for an explicit polynomial presented by cost class.
The exponent counts within a class may come from different monomials;
the hypothesis `joint` charges only the variables in a single monomial. -/
theorem dyadic_round {w : J → ℕ} (S : Finset K) (α : K → ℝ)
    (U : K → ℕ → Finset V) (σ : ℕ → V → I) (T : ℕ → I → Ω → ℝ)
    (hd : 0 < d) (price : ∀ g ∈ range n, m g * 2^g ≤ d)
    (t : ∀ g i z, |T g i z| ≤ 1) (inputs : ∀ g ∈ range n, ∀ i, Budget w x (m g) (T g i))
    (bound : ∀ k ∈ S, ∀ g ∈ range n, (U k g).card ≤ D g)
    (joint : ∀ k ∈ S, (∑ g ∈ range n, (U k g).card*m g) ≤ d)
    (unit : ∀ y : ℕ → I → ℝ, (∀ g i, |y g i| ≤ 1) →
      |tensor (range n) S α (term U σ y)| ≤ 1) :
    let h := precision n d m D
    ∃ P, Budget w x (multiplier*(h+1)*d) P ∧
      ∀ z, |tensor (range n) S α (term U σ (fun g i => plateau (bits h) (T g i z))) - P z|
        ≤ 1/32 := by
  intro h
  obtain ⟨P,b,e⟩ := tensor_round (range n) S α U σ T h schedule D m t inputs bound joint unit
  refine ⟨P,b.mono ?_,fun z => (e z).trans (schedule_error n)⟩
  exact (Nat.mul_le_mul_left _ (profile_cost hd price D)).trans_eq (by unfold multiplier h; ring)

#check dyadic_round
#print axioms dyadic_round
#check tensor_round
#print axioms tensor_round
#check operator_budget
#print axioms operator_budget
#print axioms operator_scale
#print axioms operator_sum
#check class_round
#print axioms class_round
#print axioms operator_degree
#print axioms plateau_bound
#print axioms plateau_one
#print axioms plateau_odd
end PartialComposition.WeightedRounding
