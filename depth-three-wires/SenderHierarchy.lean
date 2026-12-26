import SenderBudgets

/-! Integer hierarchy for the sender bounds. Both hierarchy indices are
zero-based: `fast i = F_{i+1}` and `inv i = λ_{i+1}`. Thus `inv 0` is
ceiling binary log (zero at 1), not the number of iterations of that log. -/
namespace DepthThree.Sender.Hierarchy
open Function
noncomputable section
variable {i j n x y z b C h p : ℕ}

def fast : ℕ → ℕ → ℕ
  | 0, x => 2 ^ x
  | i+1, x => (fast i)^[x] 1

theorem step (i x : ℕ) : fast (i+1) (x+1) = fast i (fast (i+1) x) := by
  simp only [fast, iterate_succ_apply']

theorem exp_le (i x : ℕ) : 2 ^ x ≤ fast i x := by
  induction i generalizing x with
  | zero => exact le_rfl
  | succ i ih =>
    induction x with
    | zero => exact le_rfl
    | succ x hx =>
      rw [step]
      exact (Nat.pow_le_pow_right (by decide) (Nat.lt_two_pow_self.trans_le hx)).trans (ih _)

theorem grows (i x : ℕ) : x < fast i x := Nat.lt_two_pow_self.trans_le (exp_le i x)

theorem increasing (i : ℕ) : StrictMono (fast i) := by
  apply strictMono_nat_of_lt_succ
  intro x
  cases i with
  | zero => simp [fast, Nat.pow_lt_pow_iff_right]
  | succ i => rw [step]; exact grows _ _

theorem climb (i x : ℕ) : 2 ^ fast (i+1) x ≤ fast (i+1) (x+1) := by
  rw [step]; exact exp_le _ _

private theorem reaches (i n : ℕ) : ∃ x, n ≤ fast i x := ⟨n,(grows i n).le⟩
def inv (i n : ℕ) := Nat.find (reaches i n)

theorem inverse_iff : inv i n ≤ x ↔ n ≤ fast i x := by
  constructor
  · intro h
    exact (Nat.find_spec (reaches i n)).trans ((increasing i).monotone h)
  · exact Nat.find_min' (reaches i n)

theorem inverse_iterates (i n t : ℕ) : inv (i+1) n ≤ t ↔ (inv i)^[t] n ≤ 1 := by
  rw [inverse_iff, fast]
  induction t generalizing n with
  | zero => rfl
  | succ t ih =>
    rw [iterate_succ_apply', iterate_succ_apply, ← inverse_iff, ih]

/-- At height `2*i+4` use one inverse, and at `2*i+5` two compositions of
that same inverse. The strict inequality in `rate_gt` handles the rounding. -/
def rate (h n : ℕ) :=
  let i := (h-4)/2 + 1
  if h % 2 = 0 then inv i n else inv i (inv i n)

def ceilingAt (h x : ℕ) :=
  let i := (h-4)/2 + 1
  if h % 2 = 0 then fast i x else fast i (fast i x)

theorem rate_gt : x < rate h n ↔ ceilingAt h x < n := by
  unfold rate ceilingAt
  dsimp only
  split <;> simp only [← not_le, inverse_iff]

theorem ceiling_mono (h : ℕ) : StrictMono (ceilingAt h) := by
  unfold ceilingAt
  dsimp only
  split
  · exact increasing _
  · exact (increasing _).comp (increasing _)

theorem ceiling_climb (h x : ℕ) : 2 ^ ceilingAt h x ≤ ceilingAt h (x+1) := by
  unfold ceilingAt
  dsimp only
  split
  · exact climb _ _
  · exact (climb _ _).trans ((increasing _).monotone ((increasing _) (Nat.lt_succ_self x)))

private lemma square (x : ℕ) (hx : 4 ≤ x) : x^2 ≤ 2^x := by
  induction x, hx using Nat.le_induction with
  | base => decide
  | succ x hx ih => rw [pow_succ 2]; nlinarith

/-- An elementary, deliberately coarse uniform polynomial absorption bound. -/
theorem absorb {D : ℕ} (size : (D+1)*(D+5) ≤ x) : x ^ D ≤ 2^x := by
  let m := x/(D+1)
  have h : D+5 ≤ m := (Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [mul_comm])
  have small : x ≤ m^2 := by
    have r : x < (D+1)*(m+1) := Nat.lt_mul_div_succ x (by omega)
    nlinarith
  calc
    _ ≤ (2^m)^D := Nat.pow_le_pow_left (small.trans (square m (by omega))) D
    _ = 2^(m*D) := (pow_mul ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left m (Nat.le_succ D)).trans
      (Nat.div_mul_le_self ..))

def degree (C : ℕ) := C*C+C+100
def cutoff (C : ℕ) := (degree C + 1)*(degree C + 5)

lemma cut_large (hx : cutoff C ≤ x) : C*C + C + 100 ≤ x := by
  have h := (Nat.le_mul_of_pos_right (degree C + 1) (Nat.succ_pos (degree C + 4))).trans hx
  unfold degree at h; omega

lemma crush (hx : cutoff C ≤ x) (hy : y ≤ degree C) : x^y ≤ 2^x :=
  (Nat.pow_le_pow_right (by have := cut_large hx; omega) hy).trans (absorb hx)

private lemma iterate_bound {f : ℕ → ℕ} (grow : ∀ t, t ≤ f t)
    (estimate : ∀ t, x ≤ t → f t ≤ (fast i)^[4] t) (xy : x ≤ y) (m : ℕ) :
    f^[m] x ≤ (fast i)^[4*m] y := by
  have lo (a : ℕ) : x ≤ f^[a] x := by
    induction a with
    | zero => exact le_rfl
    | succ a ih => rw [iterate_succ_apply']; exact ih.trans (grow _)
  induction m with
  | zero => simpa using xy
  | succ m ih =>
    rw [iterate_succ_apply', Nat.mul_succ, add_comm (4*m), iterate_add_apply]
    exact (estimate _ (lo _)).trans (((increasing i).monotone.iterate 4) ih)

/-- The sharply bounded base needed at the first even step. -/
lemma base_repeats {m : ℕ} (hxy : x ≤ 2^y) :
    (fun u : ℕ => (u^C)^C)^[m] x ≤ 2 ^ (2 ^ (y + C*C*m)) := by
  have calcPow : (fun u : ℕ => (u^C)^C)^[m] x = x^((C*C)^m) := by
    induction m with
    | zero => simp
    | succ m ih => rw [iterate_succ_apply', ih, ← pow_mul, ← pow_mul, pow_succ]
  rw [calcPow,pow_add]
  calc
    _ ≤ (2^y)^((2^(C*C))^m) := (Nat.pow_le_pow_left hxy _).trans
      (Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))
    _ = 2^(y * 2^(C*C*m)) := by rw [pow_mul 2 (C*C), pow_mul 2 y]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)

lemma first_pair (cp : 0 < C) (hx : cutoff C ≤ x) :
    envelope C 1 x ≤ 2^(2^(2^x)) := by
  have size := cut_large hx
  have sum : x + C*C*x^C ≤ x^(C+2) := by
    calc
      _ ≤ (1+C*C)*x^C := by
        rw [add_mul,one_mul]; exact Nat.add_le_add_right (Nat.le_self_pow cp.ne' x) _
      _ ≤ x^2*x^C := Nat.mul_le_mul_right _ ((by omega : 1+C*C ≤ x).trans
        (Nat.le_self_pow (by decide) _))
      _ = _ := by rw [← pow_add,add_comm]
  refine (base_repeats (m := x^C) (C := C) (x := x) (y := x) Nat.lt_two_pow_self.le).trans ?_
  exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide)
    (sum.trans (crush hx (by unfold degree; omega))))

private lemma repeated (cp : 0 < C)
    (prior : ∀ u, x ≤ u → (envelope C (i+1) u)^C ≤ (fast i)^[4] u)
    (xy : x ≤ fast (i+1) y) (m : ℕ) :
    (fun u => (envelope C (i+1) u)^C)^[m] x ≤ fast (i+1) (y + 4*m) := by
  rw [add_comm y,fast,iterate_add_apply]
  exact iterate_bound (fun t => (envelope_ge cp _ t).trans (Nat.le_self_pow cp.ne' _)) prior xy m

private lemma next_pair (cp : 0 < C) (hx : cutoff C ≤ x)
    (prior : ∀ u, x ≤ u → (envelope C (i+1) u)^C ≤ (fast i)^[4] u) :
    envelope C (i+2) x ≤ fast (i+1) (x^(C+2)) := by
  refine (repeated cp prior (grows (i+1) x).le (x^C)).trans ((increasing _).monotone ?_)
  have := cut_large hx
  calc
    _ ≤ (1+4)*x^C := by rw [add_mul,one_mul]; exact Nat.add_le_add_right (Nat.le_self_pow cp.ne' x) _
    _ ≤ x^2*x^C := Nat.mul_le_mul_right _ ((by omega : 1+4 ≤ x).trans
      (Nat.le_self_pow (by decide) _))
    _ = _ := by rw [← pow_add,add_comm]

theorem update_bound (cp : 0 < C) (i : ℕ) (hx : cutoff C ≤ x) :
    (envelope C (i+1) x)^C ≤ (fast i)^[4] x := by
  induction i generalizing x with
  | zero =>
    have size := hx.trans (envelope_ge cp 1 x)
    exact (crush size (by unfold degree; omega : C ≤ degree C)).trans
      (Nat.pow_le_pow_right (by decide) (first_pair cp hx))
  | succ i ih =>
    have bound := next_pair (i := i) cp hx (fun u hu => ih (hx.trans hu))
    have size := hx.trans (envelope_ge cp (i+2) x)
    have small := (crush hx (by unfold degree; omega : C+2 ≤ degree C)).trans (exp_le (i+1) _)
    have cap := bound.trans ((increasing _).monotone small)
    have raise := (crush size (by unfold degree; omega : C ≤ degree C)).trans (exp_le (i+1) _)
    exact raise.trans ((increasing _).monotone (cap.trans (grows (i+1) _).le))

theorem higher_pairs (cp : 0 < C) (i : ℕ) (hx : cutoff C ≤ x) :
    envelope C (i+2) x ≤ fast (i+1) (x^(C+2)) :=
  next_pair cp hx (fun _ hu => update_bound cp i (hx.trans hu))

/-- The coefficient for `r_(2i+4)`. One further even step starts two
iterates above the previous linear argument, after the odd absorption. -/
def slope (C h i : ℕ) := 6 + C*C*(1000*h) + 4*(1000*h) + i*(4*(1000*h)+3)
def divisor (C h : ℕ) := slope C h ((h-4)/2) + 4

structure Widths (C h z : ℕ) (r : ℕ → ℕ) : Prop where
  init : r 1 = z^2
  bounds : ∀ t, 2 ≤ t → t ≤ h → r (t-1)^C ≤ r t ∧
    r t ≤ ceilingWidth C (1000*h*z) ((t-1)%2) ((t-1)/2) (r (t-1))

namespace Widths
variable {r : ℕ → ℕ} (w : Widths C h z r) (cp : 0 < C) (big : cutoff C ≤ z)
include w cp big

omit big in
lemma lower (t : ℕ) (ht : 1 ≤ t) (th : t ≤ h) : z^2 ≤ r t := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases t0 : t = 0
    · subst t; exact w.init.ge
    have le := (w.bounds _ (by omega) th).1
    rw [Nat.add_sub_cancel] at le
    exact (ih (by omega) (by omega)).trans ((Nat.le_self_pow cp.ne' _).trans le)

lemma large (t : ℕ) (ht : 1 ≤ t) (th : t ≤ h) : cutoff C ≤ r t :=
  big.trans ((Nat.le_self_pow (by decide : 2 ≠ 0) z).trans (w.lower cp t ht th))

omit cp big in
lemma odd (i : ℕ) (hi : 2*i+3 ≤ h) :
    r (2*i+3) ≤ envelope C (i+1) (r (2*i+2)) := by
  have le := (w.bounds _ (by omega) hi).2
  rw [show 2*i+3-1 = 2*i+2 by omega,show (2*i+2)%2 = 0 by omega,
    show (2*i+2)/2 = i+1 by omega,ceilingWidth,ite_eq_left rfl] at le
  exact le

omit cp big in
lemma even (i : ℕ) (hi : 2*i+4 ≤ h) :
    r (2*i+4) ≤ (fun u => (envelope C (i+1) u)^C)^[1000*h*z] (r (2*i+3)) := by
  have le := (w.bounds _ (by omega) hi).2
  rw [show 2*i+4-1 = 2*i+3 by omega,show (2*i+3)%2 = 1 by omega,
    show (2*i+3)/2 = i+1 by omega,ceilingWidth,ite_eq_right (by decide)] at le
  exact le

lemma first_even (hh : 4 ≤ h) : r 4 ≤ fast 1 (slope C h 0 * z) := by
  have size := cut_large big
  let m := 1000*h*z
  let y := z + C*C*m
  have r2 : r 2 ≤ 2^(2^y) := by
    have le := (w.bounds 2 (by decide) (by omega)).2
    rw [show 2-1 = 1 by decide,w.init] at le
    exact le.trans (base_repeats (m := m) (C := C) (square z (by omega)))
  have r3 := (w.odd 0 (by omega)).trans (first_pair cp (w.large cp big 2 (by decide) (by omega)))
  have one : r 2 ≤ fast 1 (y+2) := by
    refine r2.trans ?_
    exact (Nat.pow_le_pow_right (by decide) ((exp_le 1 y).trans
      ((increasing _).monotone (Nat.le_succ _)))).trans (climb 0 (y+1))
  have two : r 3 ≤ fast 1 (y+5) := by
    have a := (Nat.pow_le_pow_right (by decide : 0 < 2) one).trans (climb 0 (y+2))
    have b := (Nat.pow_le_pow_right (by decide : 0 < 2) a).trans (climb 0 (y+3))
    exact r3.trans ((Nat.pow_le_pow_right (by decide) b).trans (climb 0 (y+4)))
  refine (w.even 0 hh).trans ((repeated cp (fun x hx => update_bound cp 0
    ((w.large cp big 3 (by decide) (by omega)).trans hx)) two m).trans ?_)
  apply (increasing _).monotone
  unfold y m slope
  ring_nf
  omega

lemma odd_from_even (i : ℕ) (hi : 2*i+5 ≤ h) (e : r (2*i+4) ≤ fast (i+1) x) :
    r (2*i+5) ≤ fast (i+1) (fast (i+1) (x+1)) := by
  have o := w.odd (i+1) (by omega)
  rw [show 2*(i+1)+3 = 2*i+5 by omega, show 2*(i+1)+2 = 2*i+4 by omega] at o
  have sz := w.large cp big (2*i+4) (by omega) (by omega)
  refine (o.trans (higher_pairs cp i sz)).trans ((increasing _).monotone ?_)
  exact (crush sz (by unfold degree; omega)).trans
    ((Nat.pow_le_pow_right (by decide) e).trans (climb i x))

theorem even_bound (i : ℕ) (hi : 2*i+4 ≤ h) :
    r (2*i+4) ≤ fast (i+1) (slope C h i * z) := by
  induction i with
  | zero => exact w.first_even cp big hi
  | succ i ih =>
    let y := slope C h i * z
    have o := w.odd_from_even cp big i (by omega) (ih (by omega))
    have init : r (2*(i+1)+3) ≤ fast (i+2) (y+3) := by
      rw [show 2*(i+1)+3 = 2*i+5 by omega,step,step i.succ (y+1)]
      exact o.trans ((increasing _).monotone ((increasing _).monotone (grows _ _).le))
    have sz := w.large cp big (2*(i+1)+3) (by omega) (by omega)
    refine (w.even (i+1) hi).trans ((repeated cp
      (fun u hu => update_bound cp (i+1) (sz.trans hu)) init (1000*h*z)).trans ?_)
    apply (increasing _).monotone
    have size := cut_large big
    unfold y slope
    ring_nf
    omega

theorem final_bound (hh : 4 ≤ h) :
    r h ≤ ceilingAt h (slope C h ((h-4)/2) * z + 1) := by
  let a := (h-4)/2
  have e := w.even_bound cp big a (by unfold a; omega)
  unfold ceilingAt
  dsimp only
  split
  · rename_i he
    rw [show 2*a+4 = h by unfold a; omega] at e
    exact e.trans ((increasing _).monotone (Nat.le_succ _))
  · rename_i ho
    have odd := w.odd_from_even cp big a (by unfold a; omega) e
    rw [show 2*a+5 = h by unfold a; omega] at odd
    exact odd

/-- Two spare integer steps suffice, also for the odd composite inverse. -/
theorem inverse_width (hh : 4 ≤ h) (small : divisor C h * z ≤ rate h n) : r h ^ 100 < n := by
  have bound := w.final_bound cp big hh
  have cut := w.large cp big h (by omega) le_rfl
  refine lt_of_le_of_lt ((crush cut (by unfold degree; omega : 100 ≤ degree C)).trans
    ((Nat.pow_le_pow_right (by decide) bound).trans (ceiling_climb _ _))) (rate_gt.mp ?_)
  have size := cut_large big
  unfold divisor at small
  rw [add_mul] at small
  omega
end Widths

/-- The integer choice `z = floor(R_h(n)/divisor)` exceeds any prescribed
threshold once `n` passes the displayed constant, independent of the wiring. -/
theorem eventual_scale (C h Z n : ℕ) (large : ceilingAt h (divisor C h * Z) < n) :
    Z ≤ rate h n / divisor C h := by
  have hp : 0 < divisor C h := by unfold divisor; omega
  exact (Nat.le_div_iff_mul_le hp).mpr (by rw [mul_comm]; exact (rate_gt.mpr large).le)

/-- Widths are chosen after the wiring. The coefficient and the lower
threshold on input length are fixed before it. -/
theorem inverse_width {V : Type*} [Fintype V] [DecidableEq V] {W : ℕ}
    (hh : 4 ≤ h) (cp : h+2 ≤ C) (Z : ℕ)
    (G : Wiring V W) (raw : Finset V)
    (size : ceilingAt h (divisor C h * (Z + cutoff C + 1000*h*h + allowance h)) < raw.card)
    (wire : W ≤ rate h raw.card / divisor C h * raw.card) :
    let z := rate h raw.card / divisor C h
    Z ≤ z ∧ ∃ (r : ℕ → ℕ) (D : Finset V), Widths C h z r ∧ r h ^ 100 < raw.card ∧
      249*raw.card ≤ 250*(raw \ D).card ∧ Fits (allowance h) h (fun i => r (h-i)) ∧
      ∀ t, 2 ≤ t → t ≤ h → G.Spec C (1000*h*z) 2 t (r (t-1)) (r t) D := by
  let z := rate h raw.card / divisor C h
  have large : Z + cutoff C + 1000*h*h + allowance h ≤ z := eventual_scale _ _ _ _ size
  obtain ⟨r,D,init,_,keep,all⟩ := G.retained_sites raw (by omega : 0 < h)
    (by omega : 1000*h*h ≤ z) wire cp (by decide)
  have w : Widths C h z r :=
    ⟨init,fun t lo hi => ⟨(all t lo hi).1,(all t lo hi).2.1⟩⟩
  have room := w.inverse_width (by omega) (by omega) hh (Nat.mul_div_le ..)
  have fit := fit_widths (by omega : 2 ≤ h) (by omega : 2 ≤ C)
    (show allowance h ≤ r 1 by
      rw [init]
      exact (by omega : allowance h ≤ z).trans (Nat.le_self_pow (by decide) z)) all
  exact ⟨by omega,r,D,w,room,keep,fit,all⟩

section Labels
open Nested
variable {k q B U V ℓ l m : ℕ}

/-- Integer Bernoulli bound. No entropy approximation or reweighting of
the attained labels is needed. -/
private lemma one_block (hx : 2*k ≤ x) : (x+1)^k ≤ 2*x^k := by
  have aux : (x+1)^k * (x+1-k) ≤ x^k * (x+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,pow_succ x, mul_assoc, mul_assoc]
      calc
        _ ≤ (x+1)^k * ((x+1-k)*x) := by
          apply Nat.mul_le_mul_left
          have a : x+1-(k+1) + (k+1) = x+1 := by omega
          have b : x+1-k + k = x+1 := by omega
          nlinarith
        _ ≤ _ := by
          rw [← mul_assoc, mul_comm x (x+1), ← mul_assoc]
          exact Nat.mul_le_mul_right _ (ih (by omega))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < x+1 by omega)
  calc
    _ ≤ (x+1)^k * (2*(x+1-k)) := Nat.mul_le_mul_left _ (by omega)
    _ = 2*((x+1)^k * (x+1-k)) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ aux).trans_eq (by ring)

private lemma many_blocks (bp : 0 < B) (hx : 2*B ≤ x) (k : ℕ) :
    (x+1)^k ≤ 2^(k/B+1)*x^k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k < B
    · rw [Nat.div_eq_of_lt hk,pow_one]
      exact one_block (by omega)
    have eq : k/B = (k-B)/B + 1 := by
      calc
        _ = (k-B+B)/B := by rw [Nat.sub_add_cancel (by omega)]
        _ = _ := Nat.add_div_right _ bp
    rw [eq,pow_succ _ (_ + 1)]
    calc
      _ = (x+1)^(k-B) * (x+1)^B := by rw [← pow_add,Nat.sub_add_cancel (by omega)]
      _ ≤ (2^((k-B)/B+1)*x^(k-B)) * (2*x^B) :=
        Nat.mul_le_mul (ih _ (by omega)) (one_block hx)
      _ = _ := by rw [mul_mul_mul_comm, ← pow_add, Nat.sub_add_cancel (by omega)]

/-- A reciprocal-square cutoff loses at most three bits per `B` labels. -/
theorem label_tail (bp : 4 ≤ B) (size : 2*B ≤ k) :
    smallSets k (k/(B*B)) + 1 ≤ 2 ^ (3*(k/B)) := by
  have bpos : 0 < B := by omega
  have big : 2*B ≤ 2^B := (show 2*B ≤ B^2 by nlinarith).trans (square B bp)
  let x := 2^B
  have xp : 0 < x := by unfold x; positivity
  have low := smallSets_tail k (k/(B*B)) x xp
  have weight : x^(k/(B*B)) ≤ 2^(k/B) := by
    unfold x
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    rw [← Nat.div_div_eq_div_mul]
    exact Nat.mul_div_le ..
  have bound : smallSets k (k/(B*B)) ≤ 2^(k/B)*2^(k/B+1) := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < x^k)
    rw [mul_comm _ (x^k),mul_assoc (2^(k/B))]
    exact low.trans (Nat.mul_le_mul weight (many_blocks bpos big k))
  have two : 2 ≤ k/B := (Nat.le_div_iff_mul_le bpos).mpr size
  have pos := smallSets_pos k (k/(B*B))
  refine le_trans (by omega : smallSets k (k/(B*B)) + 1 ≤ 2 * (2^(k/B)*2^(k/B+1))) ?_
  rw [← pow_add,← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by omega)

def slack (B : ℕ) := 16*B*B

/-- If each child has paid at most four bits per `slack B` inputs,
the full weighted Walsh inequality holds with the parent's cutoff. -/
theorem label_room (bp : 4 ≤ B) (wide : 4*B*B ≤ q)
    (hu : U ≤ 2^(4*(k*q/slack B))) (hv : V ≤ 2^(4*(k*q/slack B))) :
    2^(2*k) * U * V ≤ 2^((k/(B*B)+1)*q) := by
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left _ hu) hv).trans ?_
  rw [← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have bpos : 0 < B*B := by positivity
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (by decide : 0 < 2) bpos)
  have main := Nat.mul_le_mul_left k wide
  have tiny := Nat.div_mul_le_self (k*q) (slack B)
  have cutoff := Nat.mul_le_mul_right q (Nat.lt_mul_div_succ k bpos).le
  unfold slack at *
  ring_nf at main tiny cutoff ⊢
  omega

/-- One joint message restriction (or the initial base-label restriction)
costs at most one extra bit per `B` labels, on top of the tail bound. -/
theorem label_cost {N : ℕ} (R : Finset (Fin N)) (bp : 4 ≤ B) (size : 2*B ≤ k)
    (bill : R.card + l ≤ k/B) :
    (smallSets k (k/(B*B)) + 1) * Bank.cost R l ≤ 2 ^ (4*(k/B)) := by
  have pay : Bank.cost R l ≤ 2^(k/B) := by
    unfold Bank.cost
    split
    · exact Nat.one_le_pow _ _ (by decide)
    · exact Nat.pow_le_pow_right (by decide) bill
  refine (Nat.mul_le_mul (label_tail bp size) pay).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Descend once per inner product. This sequence depends on height only,
never on the input length or the actual realized transcript. -/
def precision (i : ℕ) := slack^[i] 4096

theorem precision_step (i : ℕ) : precision (i+1) = slack (precision i) :=
  iterate_succ_apply' ..

theorem precision_mono : Monotone precision := by
  apply monotone_nat_of_le_succ
  intro j
  rw [precision_step, slack]
  by_cases h : precision j = 0
  · simp [h]
  exact Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 16))
    (Nat.le_mul_of_pos_right _ (by omega))

theorem precision_min (i : ℕ) : 4096 ≤ precision i :=
  precision_mono (Nat.zero_le i)

/-- One leaf or joint step, carrying the *actual* recursively computed
loss rather than replacing it by a new entropy hypothesis. -/
def Paid {T : Type} (A : Bank n k T) (l m B : ℕ) : Prop :=
  ∃ loss, Bank.Built n A l m loss ∧ 1 ≤ loss ∧ loss ≤ 2^(4*(k/B))

theorem paid_source (X : Finset (Bits k)) (R : Finset (Fin n)) (f : Bits k → Reply n)
    (bp : 4 ≤ B) (size : 2*B ≤ k) (bill : R.card + l ≤ k/B)
    (support : 2^k ≤ (smallSets k (k/(B*B)) + 1)*X.card) :
    Paid (Bank.source X R f) l 1 B := by
  refine ⟨_,Bank.Built.input X R f support,?_,label_cost R bp size bill⟩
  unfold Bank.cost
  split <;> exact Nat.mul_pos (by omega) (by positivity)

theorem paid_layer {T E : Type} {L : Bank n (k*q) T} {D : Bank n (k*q) E} {m₁ m₂ : ℕ}
    (R : Finset (Fin n)) (f : T × E → Reply n) (dis : Disjoint L.slots D.slots)
    (bp : 4 ≤ B) (size : 2*B ≤ k) (wide : 4*B*B ≤ q) (bill : R.card + l ≤ k/B)
    (left : Paid L (R.card+l) m₁ (slack B)) (right : Paid D (R.card+l) m₂ (slack B)) :
    Paid (Bank.join L D R f) l (m₁+m₂+1) B := by
  obtain ⟨u,hu,_,bu⟩ := left
  obtain ⟨v,hv,_,bv⟩ := right
  refine ⟨_,Bank.Built.layer R f dis hu hv (label_room bp wide bu bv),?_,label_cost R bp size bill⟩
  unfold Bank.cost
  split <;> exact Nat.mul_pos (by omega) (by positivity)

/-- At the final join the parent has no tests; the `2k` deletion slack is
charged to children only, not to the computed `k`-bit label. -/
theorem paid_root {T E : Type} {L : Bank n (k*q) T} {D : Bank n (k*q) E} {m₁ m₂ : ℕ}
    (f : T × E → Reply n) (dis : Disjoint L.slots D.slots)
    (size : 8192 ≤ k) (wide : 4*4096*4096 ≤ q)
    (left : Paid L (2*k) m₁ (slack 4096)) (right : Paid D (2*k) m₂ (slack 4096)) :
    Paid (Bank.join L D ∅ f) (2*k) (m₁+m₂+1) 4096 := by
  obtain ⟨u,hu,_,bu⟩ := left
  obtain ⟨v,hv,_,bv⟩ := right
  have root := Bank.Built.layer (l := 2*k) ∅ f dis (by simpa using hu : Bank.Built n L
    ((∅ : Finset (Fin n)).card + 2*k) m₁ u) (by simpa using hv : Bank.Built n D
    ((∅ : Finset (Fin n)).card + 2*k) m₂ v) (label_room (by decide) wide bu bv)
  refine ⟨_,root,by simp [Bank.cost],?_⟩
  rw [Bank.cost,ite_eq_left rfl,mul_one]
  exact (label_tail (by decide) size).trans (Nat.pow_le_pow_right (by decide) (by omega))

/-- Final numerical room including the outer slot list and all bad cuts. -/
theorem release_room {T : Type} (A : Bank n k T) (paid : Paid A (2*k) m 4096)
    (slots : A.slotsᶜ.card ≤ k/4096) (size : 8192 ≤ k) (nodes : 4*m ≤ k) :
    ∃ loss, Bank.Built n A (2*k) m loss ∧
      m*16^k + 2^A.slotsᶜ.card * Bank.price k ((k/32+1)/4) loss < 2^k*16^k := by
  obtain ⟨loss,build,hp,cap⟩ := paid
  refine ⟨loss,build,Bank.room_of_bits hp (nodes.trans Nat.lt_two_pow_self.le) ?_⟩
  refine (Nat.mul_le_mul_left _ cap).trans ?_
  rw [show (4 : ℕ) = 2^2 by decide,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- The input from a character expansion is just its absolute coefficient
mass and the number of frozen pretests. This pays the squared bias budget
for every set above the binary cutoff. -/
theorem base_room {M r J : ℕ} (bp : 4 ≤ B) (wide : 4*B*B ≤ r)
    (states : 2*m ≤ 2^ℓ) (bill : 4*(B*B)*ℓ*M ≤ k*r)
    (active : k/(B*B) < J) :
    (2*m)^(2*M) * 2^(2*k) ≤ 2^(r*J) := by
  refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left states _)).trans ?_
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have bpos : 0 < B*B := by positivity
  have strict : k < J*(B*B) := lt_of_not_ge fun h =>
    active.not_ge ((Nat.le_div_iff_mul_le bpos).mpr h)
  have t := Nat.mul_le_mul_right r strict.le
  have w := Nat.mul_le_mul_left k wide
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (by decide : 0 < 2) bpos)
  ring_nf at bill t w ⊢
  omega

/-- From the paid active-pair character estimate to the actual set of
distinct labels used at the base of the recursive experiment. -/
theorem paid_base {ι : Type*} [Fintype ι] {M r : ℕ}
    (Y : ι → Bits k) (weight : ι → ℕ) (nonzero : 0 < ∑ x, weight x)
    (R : Finset (Fin n)) (f : Bits k → Reply n) (bp : 4 ≤ B) (size : 2*B ≤ k)
    (slots : R.card + l ≤ k/B) (wide : 4*B*B ≤ r)
    (states : 2*m ≤ 2^ℓ) (bill : 4*(B*B)*ℓ*M ≤ k*r)
    (bias : ∀ S : Finset (Fin k),
      2^(r*S.card) * |∑ x, (weight x : ℤ) * chi S (Y x)|^2 ≤
        (2*m : ℕ)^(2*M) * (↑(∑ x, weight x) : ℤ)^2) :
    Paid (Bank.source ((Finset.univ.filter (fun x => 0 < weight x)).image Y) R f) l 1 B := by
  classical
  let X := (Finset.univ.filter (fun x => 0 < weight x)).image Y
  let total := ∑ x, weight x
  have high (S : Finset (Fin k)) (a : k/(B*B) < S.card) :
      |∑ x, (weight x : ℤ) * chi S (Y x)| * 2^k ≤ (total : ℤ) := by
    let v := |∑ x, (weight x : ℤ) * chi S (Y x)|
    have price : (↑((2*m : ℕ)^(2*M)) : ℤ) * 2^(2*k) ≤ 2^(r*S.card) := by
      exact_mod_cast base_room bp wide states bill a
    have h : (v * 2^k)^2 ≤ (total : ℤ)^2 := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < (2 : ℤ)^(r*S.card))
      calc
        _ = (2 : ℤ)^(r*S.card) * v^2 * 2^(2*k) := by
          rw [mul_pow, mul_comm 2 k, pow_mul (2 : ℤ) k 2, mul_assoc]
        _ ≤ (↑((2*m : ℕ)^(2*M)) : ℤ) * (total : ℤ)^2 * 2^(2*k) := by
          exact mul_le_mul_of_nonneg_right (by simpa only [Nat.cast_pow] using bias S) (by positivity)
        _ ≤ _ := by
          rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right price (sq_nonneg _)
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq h (by positivity))
  have sum : ∑ z ∈ X, ∑ x, (if Y x = z then weight x else 0) = total := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : 0 < weight x
    · have hx' : Y x ∈ X := Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,hx⟩,rfl⟩
      simp [hx']
    · simp [Nat.eq_zero_of_not_pos hx]
  apply paid_source _ _ _ bp size slots
  apply Nat.le_of_mul_le_mul_right _ nonzero
  have h := Finset.sum_le_sum (s := X) fun z _ => walsh_atom (a := k/(B*B)) Y weight high z
  rw [← Finset.mul_sum, sum, Finset.sum_const, smul_eq_mul] at h
  exact h.trans_eq (by unfold X; ring)

end Labels

section Charges
open Nested
variable {W s K N A B κ t ℓ : ℕ}

/-- Scale conversion for actual counts. `κ` is supplied by `node_count`;
one may use `2^(h+2) * allowance h` uniformly. -/
theorem convert_bill {P : ℕ} (zp : 0 < z) (base : z^2 ≤ s) (bp : 0 < B)
    (large : B*A*κ ≤ z) (nodes : n ≤ κ*N*s) (bill : P*s^2 ≤ A*z*n) :
    P ≤ N/B := by
  have sp : 0 < s := lt_of_lt_of_le (by positivity) base
  apply (Nat.le_div_iff_mul_le bp).mpr
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < s^2)
  calc
    _ = B*(P*s^2) := by ring
    _ ≤ B*(A*z*(κ*N*s)) := Nat.mul_le_mul_left _ (bill.trans (Nat.mul_le_mul_left _ nodes))
    _ = (B*A*κ*z)*(N*s) := by ring
    _ ≤ s*(N*s) := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right z large).trans
      (by rw [← sq]; exact base))
    _ = _ := by ring

/-- Any slot list priced by one parent's physical contacts plus its own
stops has the following scaled charge. Repeated replies consume distinct
bits of a paid state. -/
theorem local_slots {I : Type*} {L : ℕ} (contacts stops : Finset I)
    (slots : Finset (Fin L)) (pay : ↥slots ↪ (↥contacts ⊕ ↥stops) × Fin ℓ)
    (cp : 2 ≤ C) (sp : 0 < s) (th : t ≤ h)
    (hits : contacts.card*s^2 ≤ t*(40*W + (t-1)/2*(2*W)))
    (cut : stops.card*s^C ≤ 2*W) :
    slots.card * s^2 ≤ ((h*(40+2*h)+2)*ℓ)*W := by
  have sz : slots.card ≤ (contacts.card + stops.card)*ℓ := by
    simpa using Fintype.card_le_of_injective _ pay.injective
  have a := hits.trans (Nat.mul_le_mul th
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : (t-1)/2 ≤ h)) _))
  have b := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right sp cp)).trans cut
  refine (Nat.mul_le_mul_right _ sz).trans ?_
  rw [mul_right_comm,add_mul]
  exact (Nat.mul_le_mul_right _ (Nat.add_le_add a b)).trans_eq (by ring)

/-- An ancestor is priced at its own width, never at the smaller width
of an unrelated sender. The final `2K` slack is charged using `s² ≤ r_h`. -/
theorem column_bill {I : Type*} [Fintype I] (cost : I → ℕ) (width : I → ℕ)
    (zp : 0 < z) (base : z^2 ≤ s) (bp : 0 < B)
    (large : B*(h*A+2)*κ ≤ z) (nodes : n ≤ κ*N*s) (wire : W ≤ z*n)
    (few : Fintype.card I ≤ h) (inner : ∀ i, s ≤ width i)
    (bills : ∀ i, cost i * width i ^ 2 ≤ A*W) (root : K*s^2 ≤ n) :
    (∑ i, cost i) + 2*K ≤ N/B := by
  refine convert_bill zp base bp large nodes ?_
  have all : (∑ i, cost i)*s^2 ≤ h*(A*W) := by
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ _ : I, A*W := Finset.sum_le_sum fun i _ =>
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (inner i) 2)).trans (bills i)
      _ = Fintype.card I * (A*W) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ few
  rw [add_mul,mul_assoc 2]
  have main := all.trans (Nat.mul_le_mul_left h (Nat.mul_le_mul_left A wire))
  have extra := root.trans (Nat.le_mul_of_pos_left n zp)
  exact (Nat.add_le_add main (Nat.mul_le_mul_left 2 extra)).trans_eq (by ring)

/-- The outer sender pays only stops. Here the factor 2 accounts for
`K=floor(n/r)`; no inner contact charge enters the outer density. -/
theorem outer_slots {T I : Type*} {L r : ℕ} (bank : Bank L K T) (stops : Finset I)
    (pay : ↥(bank.slotsᶜ) ↪ ↥stops × Fin ℓ) (zp : 0 < z) (base : z^2 ≤ r)
    (cp : 2 ≤ C) (large : 4096*(2*ℓ)*2 ≤ z) (nodes : n ≤ 2*K*r) (wire : W ≤ z*n)
    (cut : stops.card*r^C ≤ 2*W) : bank.slotsᶜ.card ≤ K/4096 := by
  have sz : bank.slotsᶜ.card ≤ stops.card*ℓ := by
    simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin] using
      Fintype.card_le_of_injective _ pay.injective
  refine convert_bill zp base (by decide) large nodes ?_
  have rp : 0 < r := lt_of_lt_of_le (by positivity) base
  refine (Nat.mul_le_mul_right _ sz).trans ?_
  rw [mul_right_comm]
  exact (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right rp cp)).trans
    (cut.trans (Nat.mul_le_mul_left _ wire)))).trans_eq (by ring)

/-- The base freeze touches at most the sum of the first incidences. -/
theorem base_bill {M : ℕ} (zp : 0 < z) (base : z^2 ≤ s)
    (large : 4*(B*B)*ℓ*(40*h)*κ ≤ z) (nodes : n ≤ κ*N*s)
    (wire : W ≤ z*n) (hit : M*s ≤ 40*h*W) :
    4*(B*B)*ℓ*M ≤ N*s := by
  have sp : 0 < s := lt_of_lt_of_le (by positivity) base
  apply Nat.le_of_mul_le_mul_right _ sp
  calc
    _ = 4*(B*B)*ℓ*(M*s) := by ring
    _ ≤ 4*(B*B)*ℓ*(40*h*(z*(κ*N*s))) :=
      Nat.mul_le_mul_left _ (hit.trans (Nat.mul_le_mul_left _ (wire.trans (Nat.mul_le_mul_left _ nodes))))
    _ = (4*(B*B)*ℓ*(40*h)*κ*z)*(N*s) := by ring
    _ ≤ s*(N*s) := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right z large).trans
      (by rw [← sq]; exact base))
    _ = _ := mul_comm ..

def volume (h : ℕ) := 2^(h+2)*allowance h
def messageFactor (h ℓ : ℕ) := (h*(40+2*h)+2)*ℓ

/-- A single fixed threshold on `z` for every cut and every block.
`ℓ` may be any integer with `2*m ≤ 2^ℓ`. -/
def minimum (h ℓ : ℕ) :=
  let B := precision h
  8192 + 8*h + 2*B + 4*B*B*allowance h + 4096*(2*ℓ)*2 +
    B*(h*messageFactor h ℓ+2)*volume h + 4*(B*B)*ℓ*(40*h)*volume h

lemma root_size {r : ℕ} (rp : 0 < r) (room : r^100 < n) :
    r ≤ n/r ∧ n ≤ 2*(n/r)*r := by
  have big := (Nat.pow_le_pow_right rp (by decide : 2 ≤ 100)).trans room.le
  have le : r ≤ n/r := (Nat.le_div_iff_mul_le rp).mpr (by rwa [← sq])
  refine ⟨le,?_⟩
  have m := Nat.mod_lt n rp
  have e := Nat.mod_add_div n r
  have pos := Nat.mul_le_mul_left r (rp.trans_le le)
  rw [mul_comm r (n/r)] at e pos
  rw [mul_assoc]
  omega

lemma Widths.rise {r : ℕ → ℕ} (w : Widths C h z r) (zp : 0 < z) (cp : 2 ≤ C)
    (lo : 1 ≤ t) (hi : t < h) : r t ^ 2 ≤ r (t+1) := by
  have p := (Nat.pow_pos zp).trans_le (w.lower (by omega) t lo hi.le)
  have le := (w.bounds (t+1) (by omega) hi).1
  rw [Nat.add_sub_cancel] at le
  exact (Nat.pow_le_pow_right p cp).trans le

lemma Widths.later {r : ℕ → ℕ} (w : Widths C h z r) (zp : 0 < z) (cp : 2 ≤ C)
    (lo : 1 ≤ t) (hi : t < h) : r t ^ 2 ≤ r h := by
  suffices ∀ j, t < j → j ≤ h → r t ^ 2 ≤ r j from this h hi le_rfl
  intro j
  induction j with
  | zero => omega
  | succ j ih =>
    intro lt le
    by_cases eq : t = j
    · subst j; exact w.rise zp cp lo hi
    exact (ih (by omega) (by omega)).trans ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
      (w.rise zp cp (by omega) le))

/-- One non-root scale, indexed by its distance `i+1` from the root.
This converts the physical floors, with no smoothing of the block sizes. -/
theorem inner_numbers {r : ℕ → ℕ} (w : Widths C h z r) (hh : 4 ≤ h) (cp : 2 ≤ C)
    (fit : Fits (allowance h) h (fun i => r (h-i))) (room : r h ^ 100 < n)
    (large : minimum h ℓ ≤ z) (i : ℕ) (hi : i+1 < h) :
    let t := h-(i+1)
    let N := n/r h * desc (allowance h) (fun a => r (h-a)) i
    let B := precision (i+1)
    z^2 ≤ r t ∧ n ≤ volume h * N * r t ∧ n/r h * r t ^ 2 ≤ n ∧
      2*B ≤ N ∧ 4*B*B ≤ r t ∧
      4*B*B ≤ r (t+1)/(allowance h * r t) ∧
      B*(h*messageFactor h ℓ+2)*volume h ≤ z ∧
      4*(B*B)*ℓ*(40*h)*volume h ≤ z := by
  let t := h-(i+1)
  let N := n/r h * desc (allowance h) (fun a => r (h-a)) i
  let B := precision (i+1)
  have bp : B ≤ precision h := precision_mono hi.le
  have hp : 0 < allowance h := by unfold allowance; positivity
  unfold minimum at large
  dsimp only at large
  have zp : 0 < z := by omega
  have lo : 1 ≤ t := by unfold t; omega
  have th : t < h := by unfold t; omega
  have base := w.lower (by omega) t lo th.le
  have near := w.later zp cp lo th
  have step := w.rise zp cp lo th
  have rp := (Nat.pow_pos zp).trans_le base
  have top := (Nat.pow_pos zp).trans_le (w.lower (by omega) h (by omega) le_rfl)
  have size := (Nat.le_self_pow (by decide : 100 ≠ 0) (r h)).trans room.le
  have counts : n ≤ volume h * N * r t := by
    have cn := (node_count hp fit i hi n size).2
    exact cn.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (by omega : i+2 ≤ h+2)))))
  have wide : 4*B*B*allowance h ≤ z := (Nat.mul_le_mul_right _
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ bp) bp)).trans (by omega)
  have zt := (Nat.le_self_pow (by decide : 2 ≠ 0) z).trans base
  have kbig := (root_size top room).1
  have nz := (Nat.le_self_pow (by decide : 2 ≠ 0) z).trans
    ((w.lower (by omega) h (by omega) le_rfl).trans kbig)
  have dn : 0 < desc (allowance h) (fun a => r (h-a)) i := by
    by_contra! nonpos
    unfold N at counts
    rw [show desc (allowance h) (fun a => r (h-a)) i = 0 by omega] at counts
    simp at counts
    omega
  refine ⟨base,counts,(Nat.mul_le_mul_left _ near).trans (Nat.div_mul_le_self ..),
    (by omega : 2*B ≤ z).trans (nz.trans (Nat.le_mul_of_pos_right _ dn)),
    (Nat.le_mul_of_pos_right _ hp).trans (wide.trans zt),?_,?_,?_⟩
  · apply (Nat.le_div_iff_mul_le (Nat.mul_pos hp rp)).mpr
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ (wide.trans zt)).trans (by rw [← sq]; exact step)
  · exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ bp)).trans (by omega)
  · exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul bp bp))))).trans (by omega)

theorem outer_numbers {r : ℕ → ℕ} (w : Widths C h z r) (hh : 4 ≤ h) (cp : 2 ≤ C)
    (room : r h ^ 100 < n) (large : minimum h ℓ ≤ z) :
    let K := n/r h
    z^2 ≤ r h ∧ n ≤ 2*K*r h ∧ 8192 ≤ K ∧ 4*(2*h) ≤ K ∧ 4096*(2*ℓ)*2 ≤ z := by
  unfold minimum at large
  dsimp only at large
  have zp : 0 < z := by omega
  have base := w.lower (by omega) h (by omega) le_rfl
  have top := (Nat.pow_pos zp).trans_le base
  have a := root_size top room
  have big := ((Nat.le_self_pow (by decide : 2 ≠ 0) z).trans base).trans a.1
  exact ⟨base,a.2,by omega,by omega,by omega⟩

/-- Final release with the physical stop count, for a sender bank assembled
by the paid leaf and layer rules. There is no separate large-fiber premise. -/
theorem release {T : Type} {I : Type*} {r : ℕ → ℕ} {L m : ℕ}
    (w : Widths C h z r) (hh : 4 ≤ h) (cp : 2 ≤ C) (room : r h ^ 100 < n)
    (large : minimum h ℓ ≤ z) (wire : W ≤ z*n)
    (bank : Bank L (n/r h) T) (o : Bank.Outer L (n/r h)) (stops : Finset I)
    (pay : ↥(bank.slotsᶜ) ↪ ↥stops × Fin ℓ) (cut : stops.card * r h ^ C ≤ 2*W)
    (paid : Paid bank (2*(n/r h)) m 4096) (few : m ≤ 2*h) :
    ∃ (t : Bits L) (S : Finset (Fin (n/r h))), S.card = (n/r h)/32 + 1 ∧
      ∃ J ⊆ S, J.card = S.card/4 + 1 ∧ ∃ Γ : Finset (Bits (n/r h)), ShattersB Γ J ∧
        (∀ u ∈ Γ, ∃ c ∈ bank.live t ∅, bank.output c = u) ∧
        (∀ u ∈ Γ, ∀ pat : Bank.Program (n/r h), ∃ p, (∀ i ∈ S, p i = pat i) ∧
          ∀ c ∈ bank.live t ∅, ∀ i, t i = bank.protocol o c u p i (past t i)) ∧
        ∀ v ∈ Γ, ∀ u ∈ Γ, ∀ i ∉ S, v i = u i := by
  obtain ⟨base,nodes,size,small,outer⟩ := outer_numbers w hh cp room large
  have zp : 0 < z := by unfold minimum at large; dsimp only at large; omega
  have slot := outer_slots bank stops pay zp base cp outer nodes wire cut
  obtain ⟨loss,built,ok⟩ := release_room bank paid slot size ((Nat.mul_le_mul_left _ few).trans small)
  obtain ⟨t,S,len,J,sub,j,more⟩ := Bank.nested_release o bank built ok
  exact ⟨t,S,len,J,sub,by rw [len]; exact j,more⟩

end Charges
#check release
#print axioms release
#check paid_base
#print axioms paid_base
#check paid_source
#check inner_numbers
#check outer_numbers
#check base_bill
#print axioms inner_numbers
#print axioms outer_numbers
#print axioms base_bill
#check paid_layer
#check paid_root
#check base_room
#check release_room
#check local_slots
#check column_bill
#check outer_slots
#print axioms paid_source
#print axioms paid_layer
#print axioms paid_root
#print axioms base_room
#print axioms release_room
#print axioms local_slots
#print axioms column_bill
#print axioms outer_slots
#check inverse_width
#check label_tail
#check label_room
#check label_cost
#print axioms inverse_width
#print axioms label_tail
#print axioms label_room
#print axioms label_cost
#check Widths.inverse_width
#print axioms Widths.inverse_width
#check update_bound
#print axioms update_bound
#check inverse_iterates
#check rate_gt
#print axioms inverse_iterates
#print axioms rate_gt
end
end DepthThree.Sender.Hierarchy
