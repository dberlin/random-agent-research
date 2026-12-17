module
public import DenseLists
@[expose] public section
namespace Overlap.Lists
open Finset
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] {n k : ℕ} {p B T : ℝ}

structure Deck (n : ℕ) (I : Type) where
  left : I → Share n → Prop
  right : I → Share n → Prop
  label : I → Word n
  weight : I → ℝ
  pos : ∀ i,0≤weight i

namespace Deck
variable (D : Deck n I)

def l (i : I) (x : Share n) : ℝ := if D.left i x then 1 else 0
def r (i : I) (y : Share n) : ℝ := if D.right i y then 1 else 0

def atPair (x y : Share n) (i : I) := D.weight i * (D.l i x * D.r i y)
def total (x y : Share n) := ∑ i,D.atPair x y i
def score (x y : Share n) (z : Word n) := ∑ i, if D.label i = z then D.atPair x y i else 0

omit [Fintype I] in
theorem entry (x y : Share n) (i : I) : 0 ≤ D.atPair x y i ∧ D.atPair x y i ≤ D.weight i := by
  unfold atPair l r; split_ifs <;> simp [D.pos]

theorem between (x y : Share n) (z : Word n) : D.score x y z ≤ D.total x y ∧ D.total x y ≤ ∑ i,D.weight i := by
  constructor
  · apply sum_le_sum; intro i _; split; exact le_rfl; exact (D.entry ..).1
  · exact sum_le_sum fun i _ => (D.entry ..).2

abbrev Tuple (I : Type) (k : ℕ) := Fin (128*k^2) → I

def freq (f : Tuple I k) (z : Word n) := (univ.filter fun j => D.label (f j) = z).card

def targets (f : Tuple I k) := univ.filter fun z => 32*k ≤ D.freq f z

omit [Fintype I] in
theorem length (hk : 1≤k) (f : Tuple I k) : (D.targets f).card ≤ 4*k := by
  have a : ∑ z,D.freq f z = 128*k^2 := by
    unfold freq; rw [sum_card_fiberwise_eq_card_filter]; simp
  have h : (D.targets f).card*(32*k) ≤ 128*k^2 := by
    rw [← a,← Nat.nsmul_eq_mul,← sum_const]
    exact (sum_le_sum fun z hz => (mem_filter.mp hz).2).trans (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
  exact Nat.le_of_mul_le_mul_right (h.trans_eq (by ring)) (show 0<32*k by omega)

def weightTuples (k : ℕ) (w : I → ℝ) (f : Tuple I k) := ∏ j,w (f j)

theorem power (k : ℕ) (w : I → ℝ) : ∑ f, weightTuples k w f = (∑ i,w i)^(128*k^2) := by
  unfold weightTuples
  rw [← Fintype.prod_sum (κ := fun _ : Fin (128*k^2) => I) (fun _ i => w i)]
  simp

def bad (f : Tuple I k) (x y : Share n) :=
  if covers (D.targets f) x y then weightTuples k (D.atPair x y) f else (0:ℝ)

omit [Fintype I] in
theorem no_target {x y : Share n} {z : Word n} (h : z ∈ missing n x y)
    {f : Tuple I k} (q : covers (D.targets f) x y) : D.freq f z < 32*k := by
  by_contra! l
  obtain ⟨i,hi⟩ := q z (mem_filter.mpr ⟨mem_univ _,l⟩)
  exact (mem_filter.mp h).2 i hi.symm

theorem rare {x y : Share n} {z : Word n} (h : z ∈ missing n x y) (hp : 0<p)
    (a : p≤D.score x y z) (hk : 1 ≤ k) (bound : D.total x y ≤ k*p) :
    ∑ f : Tuple I k,D.bad f x y ≤ Real.exp (-32*k)*(D.total x y)^(128*k^2) := by
  let W := D.total x y
  have wp : 0<W := hp.trans_le (a.trans (D.between x y z).1)
  let v := fun i => D.atPair x y i*(if D.label i=z then (1/2:ℝ) else 1)
  have vn (i : I) : 0≤v i := mul_nonneg (D.entry ..).1 (by split <;> norm_num)
  have vs : ∑ i,v i = W-D.score x y z/2 := by
    unfold W total score; rw [div_eq_mul_inv,sum_mul,← sum_sub_distrib]
    apply sum_congr rfl; intro i _; unfold v; split <;> ring
  have bad_le (f : Tuple I k) : D.bad f x y ≤ 2^(32*k)*weightTuples k v f := by
    rw [bad]; split
    · next q =>
      have l := D.no_target h q
      have eq : weightTuples k v f = weightTuples k (D.atPair x y) f * (1/2:ℝ)^(D.freq f z) := by
        unfold weightTuples v freq; rw [prod_mul_distrib,← prod_filter,prod_const]
      rw [eq,mul_left_comm,div_pow,one_pow,← mul_div_assoc,mul_one]
      exact le_mul_of_one_le_right (prod_nonneg fun _ _ => (D.entry ..).1)
        ((one_le_div (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) l.le))
    · exact mul_nonneg (by positivity) (prod_nonneg fun _ _ => vn _)
  have u : (0:ℝ)<k := by exact_mod_cast hk
  have low : ∑ i,v i ≤ Real.exp (-1/(2*k))*W := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) wp.le)
    rw [vs]; have q : W/k ≤ D.score x y z := (div_le_iff₀ u).mpr (by unfold W; nlinarith)
    rw [add_mul,one_mul,show -1/(2*(k:ℝ))*W = -(W/k)/2 by field_simp]
    linarith
  apply (sum_le_sum (fun f _ => bad_le f)).trans
  rw [← mul_sum,power]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg (fun i _ => vn i)) low (128*k^2))
    (by positivity : (0:ℝ) ≤ 2^(32*k))).trans
  rw [mul_pow,← mul_assoc,← Real.exp_nat_mul]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg wp.le _)
  have t : (2:ℝ)^(32*k) ≤ Real.exp (32*k) := by
    have y := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) (show 2≤Real.exp 1 by linarith [Real.add_one_le_exp 1]) (32*k)
    rw [← Real.exp_nat_mul,mul_one,Nat.cast_mul,Nat.cast_ofNat] at y; exact y
  apply (mul_le_mul_of_nonneg_right t (Real.exp_pos _).le).trans
  rw [← Real.exp_add]; apply le_of_eq; congr 1; push_cast; field_simp; ring

theorem gain_lower (large : 16*k ≤ 2^n) (j : ℕ) (hj : j≤4*k) :
    Real.exp (-24*k) ≤ gain (Fintype.card (Word n)) (2^n/2) j := by
  have u : (0:ℝ) < 2^n := by positivity
  have q : (0:ℝ) < Fintype.card (Word n) := by positivity
  have v : 1/(64:ℝ) ≤ (((2^n/2+1-j:ℕ):ℝ))/(8*Fintype.card (Word n)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity),Proposals.card]
    exact_mod_cast (show 1*(8*(2*2^n)) ≤ (2^n/2+1-j)*64 by omega)
  have z : Real.exp (-6) ≤ 1/64 := by
    rw [Real.exp_neg,← one_div]; apply one_div_le_one_div_of_le (by norm_num)
    have l : (2:ℝ)^6 ≤ (Real.exp 1)^6 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) 6
    rw [← Real.exp_nat_mul] at l; norm_num at l; exact l
  have d : Real.exp (-24*k) ≤ Real.exp (-6)^j := by
    rw [← Real.exp_nat_mul,Real.exp_le_exp]; have : (j:ℝ) ≤ 4*k := by exact_mod_cast hj
    linarith
  apply d.trans ((pow_le_pow_left₀ (Real.exp_pos _).le (z.trans v) j).trans ?_)
  rw [div_pow,gain]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.pow_sub_le_descFactorial (2^n/2) j) (by positivity)

theorem shrink : penalty (2^n-2^n/2) ≤ Real.exp (-(2:ℝ)^n/8) := by
  have l : (3/4:ℝ) ≤ Real.exp (-1/4) := by linarith [Real.add_one_le_exp (-1/4)]
  apply (pow_le_pow_left₀ (by norm_num) l (2^n-2^n/2:ℕ)).trans
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  have : (2:ℝ)^n ≤ 2*((2^n-2^n/2:ℕ):ℝ) := by exact_mod_cast (show 2^n ≤ 2*(2^n-2^n/2) by omega)
  linarith

omit [Fintype I] in
theorem common (hk : 1≤k) (large : 16*k≤2^n) (f : Tuple I k) :
    Real.exp (-24*k)*(E fun x => E fun y => weightTuples k (D.atPair x y) f) -
      Real.exp (-(2:ℝ)^n/8)*weightTuples k D.weight f ≤ E fun x => E fun y => D.bad f x y := by
  let A := fun x => ∏ j,D.l (f j) x
  let B := fun y => ∏ j,D.r (f j) y
  have p (x) : 0≤A x ∧ A x≤1 := by
    unfold A l; rw [Fintype.prod_ite_zero]; simp only [prod_const_one]; split <;> norm_num
  have r (y) : 0≤B y ∧ B y≤1 := by
    unfold B Deck.r; rw [Fintype.prod_ite_zero]; simp only [prod_const_one]; split <;> norm_num
  have e (x y : Share n) : weightTuples k (D.atPair x y) f = weightTuples k D.weight f * (A x*B y) := by
    unfold weightTuples atPair A B; rw [prod_mul_distrib,prod_mul_distrib]
  have q := rectangle A B p r (D.targets f) (2^n/2) (by rw [Proposals.card]; omega)
  have ap := E.nonneg fun x => (p x).1
  have bp := E.nonneg fun y => (r y).1
  have den : E A*E B ≤ 1 := (mul_le_of_le_one_left bp ((E.mono fun x => (p x).2).trans_eq (E.const 1))).trans
    ((E.mono fun y => (r y).2).trans_eq (E.const 1))
  have t := (mul_le_of_le_one_right (show 0 ≤ penalty (2^n-2^n/2) by unfold penalty; positivity)
    (Real.sqrt_le_one.mpr den)).trans (shrink (n:=n))
  have g := mul_le_mul_of_nonneg_left (gain_lower large _ (D.length hk f)) (mul_nonneg ap bp)
  have l := mul_le_mul_of_nonneg_left ((sub_le_sub g t).trans q)
    (show 0 ≤ weightTuples k D.weight f from prod_nonneg fun _ _ => D.pos _)
  have v (x y : Share n) : D.bad f x y = weightTuples k D.weight f *
      (if covers (D.targets f) x y then A x*B y else 0) := by rw [bad,e,mul_ite,mul_zero]
  simp only [v,e,E.mul,E.times]; linarith

theorem average_bound (hk : 1≤k) (large : 16*k≤2^n) (hp : 0<p)
    (recurs : ∀ x y, ∃ z ∈ missing n x y,p ≤ D.score x y z)
    (upper : ∀ x y,D.total x y ≤ k*p) :
    (Real.exp (-24*k)-Real.exp (-32*k))*p^(128*k^2) ≤
      Real.exp (-(2:ℝ)^n/8)*(∑ i,D.weight i)^(128*k^2) := by
  let H := E fun x => E fun y => D.total x y ^ (128*k^2)
  have low : p^(128*k^2) ≤ H := by
    rw [← E.const (X:=Share n) (p^(128*k^2))]; apply E.mono; intro x
    rw [← E.const (X:=Share n) (p^(128*k^2))]; apply E.mono; intro y
    obtain ⟨z,_,a⟩ := recurs x y; exact pow_le_pow_left₀ hp.le (a.trans (D.between x y z).1) _
  have each (x y : Share n) : ∑ f : Tuple I k,D.bad f x y ≤ Real.exp (-32*k)*(D.total x y)^(128*k^2) := by
    obtain ⟨z,g,h⟩ := recurs x y
    exact D.rare g hp h hk (upper x y)
  have t := sum_le_sum (s:=univ) fun f _ => D.common hk large f
  simp only [sum_sub_distrib,← mul_sum,← E.sum,power] at t
  have b := E.mono fun x => E.mono fun y => each x y
  simp only [E.mul] at b
  apply (mul_le_mul_of_nonneg_left low (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])))).trans
  unfold H; unfold total at *; linarith

private theorem exp_gap (h : (1:ℝ) ≤ k) :
    Real.exp (-25*k) ≤ Real.exp (-24*k)-Real.exp (-32*k) := by
  have u : Real.exp (-32*k) ≤ Real.exp (-25*k) := Real.exp_le_exp.mpr (by linarith)
  have v : 2 ≤ Real.exp k := by linarith [Real.add_one_le_exp k]
  have a := mul_le_mul_of_nonneg_left v (Real.exp_pos (-25*k)).le
  rw [← Real.exp_add,show -25*(k:ℝ)+k=(-24:ℝ)*k by ring] at a
  linarith

private theorem numeric (hp : 0<p) (pt : p≤T) (hk : 1≤k)
    (h : 16*k ≤ 2^n → (Real.exp (-24*k)-Real.exp (-32*k))*p^(128*k^2) ≤
      Real.exp (-(2:ℝ)^n/8)*T^(128*k^2)) :
    (2:ℝ)^n ≤ 1024*(k:ℝ)^2*Real.log (2*T/p) := by
  have z : (1:ℝ)≤k := by exact_mod_cast hk
  have pos := hp.trans_le pt
  have l : (1:ℝ)/2 ≤ Real.log 2 := by
    have v := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [Real.log_inv] at v; linarith
  have lin : (k:ℝ) ≤ k^2 := by nlinarith
  have r : Real.log (2*T/p) = Real.log 2 + Real.log T - Real.log p := by
    rw [Real.log_div (by positivity) hp.ne',Real.log_mul (by norm_num) pos.ne']
  by_cases b : 16*k ≤ 2^n
  · have q := (mul_le_mul_of_nonneg_right (exp_gap z) (by positivity : 0≤p^(128*k^2))).trans (h b)
    have g := Real.log_le_log (by positivity) q
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_exp,Real.log_exp,Real.log_pow,Real.log_pow] at g
    push_cast at g
    rw [r]; linarith [mul_le_mul_of_nonneg_left l (sq_nonneg (k:ℝ))]
  · have a : (2:ℝ)^n < 16*k := by exact_mod_cast (lt_of_not_ge b)
    have e : (1:ℝ)/2 ≤ Real.log (2*T/p) := by linarith [Real.log_le_log hp pt]
    linarith [mul_le_mul_of_nonneg_left e (sq_nonneg (k:ℝ))]

/-- The positive rectangle sum bound has one log, not a squared log. -/
theorem weighted (hp : 0<p) (recurs : ∀ x y,∃ z ∈ missing n x y,p≤D.score x y z)
    (bound : ∀ x y,D.total x y ≤ B) (mass : ∑ i,D.weight i ≤ T) :
    (2:ℝ)^n ≤ 4096*(B/p)^2*Real.log (2*T/p) := by
  let x := fun (_ : Fin (2^n)) (_ : Fin (n+1)) => false
  obtain ⟨z,_,g⟩ := recurs x x
  have z₀ := g.trans (D.between x x z).1
  have pb := z₀.trans (bound x x)
  have pt := z₀.trans ((D.between x x z).2.trans mass)
  let k := ⌈B/p⌉₊
  have pos : 1≤B/p := (one_le_div hp).mpr pb
  have l : B/p≤k := Nat.le_ceil _
  have hk : 1≤k := by exact_mod_cast (pos.trans l)
  have upper : (k:ℝ)≤2*(B/p) := by
    have h : (k:ℝ)<B/p+1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have q : 0 ≤ Real.log (2*T/p) := Real.log_nonneg ((one_le_div hp).mpr (by linarith))
  apply (numeric hp pt hk _).trans
  · have u := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) upper 2) q
    linarith
  intro large
  apply (D.average_bound hk large hp recurs (fun x y => (bound x y).trans ((div_le_iff₀ hp).mp l))).trans
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun i _ => D.pos i) mass _) (Real.exp_pos _).le

#print axioms weighted
#print axioms rare
#print axioms common
#print axioms average_bound
end Deck

/-- A public seed selects an unordered family. No requirement of an
output rule or of coverage for seeds of probability zero. -/
structure Public (n T : ℕ) (S : Type) [Fintype S] where
  draw : S → ℝ
  pos : ∀ s,0≤draw s
  mass : ∑ s,draw s=1
  label : S → Fin T → Word n
  left : S → Fin T → Share n → Prop
  right : S → Fin T → Share n → Prop

namespace Public
variable {S : Type} [Fintype S] {T : ℕ} (D : Public n T S)

def active (x y : Share n) (s : S) := univ.filter fun i => D.left s i x ∧ D.right s i y

def chance (x y : Share n) (z : Word n) := ∑ s,D.draw s *
  (if ∃ i ∈ D.active x y s, D.label s i=z then (1:ℝ) else 0)

def overlap (x y : Share n) := ∑ s,D.draw s * ((D.active x y s).card:ℝ)

def collapse : Deck n (S × Fin T) where
  left i := D.left i.1 i.2
  right i := D.right i.1 i.2
  label i := D.label i.1 i.2
  weight i := D.draw i.1
  pos i := D.pos i.1

theorem total : ∑ i,D.collapse.weight i = (T:ℝ) := by
  rw [Fintype.sum_prod_type]; simp only [collapse,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,D.mass,mul_one]

theorem expected (x y : Share n) : D.collapse.total x y = D.overlap x y := by
  rw [Deck.total,Fintype.sum_prod_type,overlap]; apply sum_congr rfl; intro s _
  rw [active,card_filter,Nat.cast_sum,mul_sum]
  apply sum_congr rfl; intro i _
  simp only [collapse,Deck.atPair,Deck.l,Deck.r,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]
  by_cases h : D.left s i x <;> by_cases g : D.right s i y <;> simp [h,g]

theorem score (x y : Share n) (z : Word n) : D.chance x y z ≤ D.collapse.score x y z := by
  rw [chance,Deck.score,Fintype.sum_prod_type]; apply sum_le_sum; intro s _
  have pos (i : Fin T) : 0 ≤ if D.collapse.label (s,i)=z then D.collapse.atPair x y (s,i) else 0 := by
    split; exact (D.collapse.entry ..).1; exact le_rfl
  split
  · next a =>
    obtain ⟨i,h,q⟩ := a
    obtain ⟨l,r⟩ := (mem_filter.mp h).2
    apply le_trans _ (single_le_sum (fun j _ => pos j) (mem_univ i))
    simp [collapse,Deck.atPair,Deck.l,Deck.r,l,r,q]
  · rw [mul_zero]; exact sum_nonneg fun i _ => pos i

theorem recurring_label (hp : 0<p) (recurs : ∀ x y, ∃ z ∈ missing n x y, p ≤ D.chance x y z)
    (bound : ∀ x y,D.overlap x y ≤ B) :
    (2:ℝ)^n ≤ 4096*(B/p)^2*Real.log (2*T/p) ∧
    (p/64)*Real.sqrt ((2:ℝ)^n / Real.log (2*T/p)) ≤ B := by
  have recur (x y) : ∃ z ∈ missing n x y, p ≤ D.collapse.score x y z := by
    obtain ⟨z,g,h⟩ := recurs x y
    exact ⟨z,g,h.trans (D.score x y z)⟩
  have up (x y) := (D.expected x y).le.trans (bound x y)
  have q := D.collapse.weighted hp recur up D.total.le
  let x := fun (_ : Fin (2^n)) (_ : Fin (n+1)) => false
  obtain ⟨z,_,g⟩ := recur x x
  have z₀ := g.trans (D.collapse.between x x z).1
  have pb := z₀.trans (up x x)
  have pt := z₀.trans ((D.collapse.between x x z).2.trans D.total.le)
  have lp := Real.log_pos (show 1 < 2*(T:ℝ)/p from (lt_div_iff₀ hp).mpr (by linarith))
  refine ⟨q,?_⟩
  rw [mul_comm,← le_div_iff₀ (by positivity : (0:ℝ)<p/64),Real.sqrt_le_iff]
  constructor
  · have : 0<B := hp.trans_le pb; positivity
  · rw [div_le_iff₀ lp,show (B/(p/64))^2=4096*(B/p)^2 by field_simp; ring]; exact q

#print axioms recurring_label
end Public
end
end Overlap.Lists
