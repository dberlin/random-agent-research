module
public import MissingWord
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators

/-! Fill unassigned positions independently and uniformly. This costs no
success on the zero-count side: every valid answer has assigned count zero.
It kills Fourier terms on unassigned positions exactly. -/
@[expose] public section
namespace MissingWord.Filling
open Finset Polynomial
open scoped Classical
noncomputable section
variable {G : Type} [Fintype G] {n d : ℕ}

abbrev Table (G : Type) (n : ℕ) := Fin n → G

def dec (c : G → ℝ) (x y : G) := c y - if x=y then 1 else 0

theorem dec_sum (c : G → ℝ) (x : G) : ∑ y, dec c x y = (∑ y, c y) - 1 := by
  simp [dec,sum_sub_distrib]

omit [Fintype G] in
theorem dec_comm (c : G → ℝ) (x y : G) : dec (dec c x) y = dec (dec c y) x := by
  funext; unfold dec; ring

structure Good (c : G → ℝ) (n : ℕ) : Prop where
  integral : ∀ x, ∃ a : ℕ, c x = a
  room : ∑ x, c x ≤ n

namespace Good
variable {c : G → ℝ} (h : Good c n)
include h in
theorem pos (x : G) : 0 ≤ c x := by obtain ⟨i,e⟩ := h.integral x; rw [e]; positivity
include h in
theorem all : 0 ≤ ∑ x, c x := sum_nonneg fun x _ => h.pos x

theorem smaller (h : Good c (n+1)) {x : G} (hp : c x ≠ 0) : Good (dec c x) n := by
  constructor
  · intro y; obtain ⟨i,e⟩ := h.integral y
    unfold dec; split
    · next he => subst x; cases i with
      | zero => simp [e] at hp
      | succ i => exact ⟨i,by rw [e]; push_cast; ring⟩
    · exact ⟨i,by rw [e,sub_zero]⟩
  · rw [dec_sum]; have := h.room; push_cast at this; linarith

theorem empty (h : Good c 0) (x : G) : c x = 0 := by
  have q := h.room; rw [Nat.cast_zero] at q
  exact le_antisymm ((single_le_sum (f := c) (fun y _ => h.pos y) (mem_univ x)).trans q) (h.pos x)

theorem spare (h : Good c (n+1)) (hp : (∑ x, c x) ≠ n+1) : Good c n := by
  choose a ha using h.integral
  have l := h.room
  simp only [ha,← Nat.cast_sum,Nat.cast_le] at hp l
  have p : ∑ x,a x ≠ n+1 := fun e => hp (by exact_mod_cast e)
  exact ⟨h.integral,by rw [show (∑ x,c x) = ((∑ x,a x):ℝ) by simp [ha]]; exact_mod_cast (by omega : ∑ x, a x ≤ n)⟩
end Good

/-- Recursive expectation under a uniform placement of all assigned copies,
with independent uniform symbols in all remaining slots. -/
def draw : (n : ℕ) → (G → ℝ) → (Table G n → ℝ) → ℝ
  | 0, _, f => f Fin.elim0
  | n+1, c, f =>
    ((∑ x, c x * draw n (dec c x) (fun g => f (Fin.cons x g))) +
       ((n:ℝ)+1-∑ x,c x) * (∑ x, draw n c (fun g => f (Fin.cons x g))) / Fintype.card G) / (n+1)

theorem linear {I : Type} [Fintype I] (n : ℕ) (c : G → ℝ) (f : I → Table G n → ℝ) :
    draw n c (fun g => ∑ i, f i g) = ∑ i, draw n c (f i) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [draw, ih _ (fun i g => f i (Fin.cons _ g)),mul_sum,div_eq_mul_inv,← sum_mul,sum_add_distrib]
    congr 2
    · exact sum_comm
    · rw [sum_comm]

theorem scale (n : ℕ) (c : G → ℝ) (a : ℝ) (f : Table G n → ℝ) :
    draw n c (fun g => a*f g) = a*draw n c f := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [draw,ih]
    simp only [mul_left_comm _ a,← mul_sum]
    ring

def Covers (c : G → ℝ) (g : Table G n) : Prop := ∀ z, c z ≠ 0 → ∃ i, g i = z

theorem sandwich [Nonempty G] {c : G → ℝ} (h : Good c n) (f : Table G n → ℝ) {l u : ℝ}
    (ok : ∀ g, Covers c g → l ≤ f g ∧ f g ≤ u) : l ≤ draw n c f ∧ draw n c f ≤ u := by
  induction n generalizing c with
  | zero => exact ok _ (fun x p => (p (h.empty x)).elim)
  | succ n ih =>
    let a := (n:ℝ)+1-∑ x,c x
    have pa : 0 ≤ a := by unfold a; have := h.room; push_cast at this; linarith
    have p : (0:ℝ) < Fintype.card G := by positivity
    let r := fun x => draw n (dec c x) (fun g => f (Fin.cons x g))
    let s := fun x => draw n c (fun g => f (Fin.cons x g))
    have A (x : G) : c x*l ≤ c x*r x ∧ c x*r x ≤ c x*u := by
      by_cases e : c x = 0
      · simp [e]
      have b : l ≤ r x ∧ r x ≤ u := ih (h.smaller e) _ fun g hg => ok _ (by
        intro z hz; by_cases eq : x=z
        · exact ⟨0,by simp [eq]⟩
        obtain ⟨j,hj⟩ := hg z (by simpa [dec,eq] using hz)
        exact ⟨j.succ,by simpa using hj⟩)
      exact ⟨mul_le_mul_of_nonneg_left b.1 (h.pos _),mul_le_mul_of_nonneg_left b.2 (h.pos _)⟩
    have B : a*l ≤ a*(∑ x,s x)/Fintype.card G ∧ a*(∑ x,s x)/Fintype.card G ≤ a*u := by
      by_cases b : (∑ x,c x) = n+1
      · simp [a,b]
      have t (x : G) : l ≤ s x ∧ s x ≤ u := ih (h.spare b) _ fun g hg => ok _ (by
        intro z hz; obtain ⟨j,hj⟩ := hg z hz; exact ⟨j.succ,by simpa using hj⟩)
      have low := sum_le_sum (s := univ) fun x _ => (t x).1
      have up := sum_le_sum (s := univ) fun x _ => (t x).2
      simp only [sum_const,card_univ,nsmul_eq_mul] at low up
      rw [le_div_iff₀ p,div_le_iff₀ p]; constructor <;>
        linarith [mul_le_mul_of_nonneg_left low pa,mul_le_mul_of_nonneg_left up pa]
    have low := sum_le_sum (s := univ) fun x _ => (A x).1
    have up := sum_le_sum (s := univ) fun x _ => (A x).2
    rw [← sum_mul] at low up
    let v := (∑ x,c x*r x) + a*(∑ x,s x)/Fintype.card G
    change l ≤ v/(n+1) ∧ v/(n+1) ≤ u
    rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
    unfold v; unfold a at *; constructor <;> linarith

/-- A row test is identically one, or is centered and bounded by one. -/
structure Test (G : Type) [Fintype G] where
  val : G → ℝ
  onRow : Bool
  off : onRow = false → ∀ x, val x = 1
  mean : onRow = true → ∑ x,val x = 0
  size : ∀ x, |val x| ≤ 1

abbrev Tests (G : Type) [Fintype G] (n : ℕ) := Fin n → Test G

def degree : (n : ℕ) → Tests G n → ℕ
  | 0, _ => 0
  | n+1, t => if (t 0).onRow then degree n (Fin.tail t)+1 else degree n (Fin.tail t)

theorem fits (t : Tests G n) : degree n t ≤ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [degree]; split <;> have := ih (Fin.tail t) <;> omega

def raw : (n : ℕ) → Tests G n → (G → ℝ) → ℝ
  | 0, _, _ => 1
  | n+1,t,c => if (t 0).onRow then ∑ x,c x * (t 0).val x * raw n (Fin.tail t) (dec c x)
      else raw n (Fin.tail t) c

theorem euler (t : Tests G n) (c : G → ℝ) :
    ∑ x,c x*raw n t (dec c x) = ((∑ x,c x)-degree n t)*raw n t c := by
  induction n generalizing c with
  | zero => simp [raw,degree]
  | succ n ih =>
    cases b : (t 0).onRow with
    | false => simpa only [raw,b,Bool.false_eq_true,ite_false,degree] using ih (Fin.tail t) c
    | true =>
      simp only [raw,b,ite_true,degree,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl; intro y _
      have h := ih (Fin.tail t) (dec c y)
      rw [dec_sum] at h
      calc
        _ = (c y*(t 0).val y) * ∑ x,dec c y x * raw n (Fin.tail t) (dec (dec c y) x) := by
          rw [mul_sum]; refine sum_congr rfl fun x _ => ?_
          rw [dec_comm c x y]
          by_cases e : x=y
          · subst x; ring
          · rw [show dec c x y = c y by simp [dec,e],show dec c y x = c x by simp [dec,Ne.symm e]]; ring
        _ = _ := by rw [h]; push_cast; ring

/-- The distribution polynomial is evaluated on arbitrary affine lines
in count space, with the inactive rows omitted. -/
theorem polynomial (t : Tests G n) (c : G → ℝ[X]) (deg : ∀ x, (c x).natDegree ≤ 1) :
    ∃ p : ℝ[X], p.natDegree ≤ degree n t ∧ ∀ w, p.eval w = raw n t (fun y => (c y).eval w) := by
  induction n generalizing c with
  | zero => exact ⟨1,by simp [degree],by simp [raw]⟩
  | succ n ih =>
    cases b : (t 0).onRow with
    | false => simpa only [raw,b,Bool.false_eq_true,ite_false,degree] using ih (Fin.tail t) c deg
    | true =>
      let l := fun x y => c y - C (if x=y then (1:ℝ) else 0)
      have dl (x y : G) : (l x y).natDegree ≤ 1 :=
        natDegree_sub_le .. |>.trans (max_le (deg y) (by rw [natDegree_C]; decide))
      choose p low eval using fun x => ih (Fin.tail t) (l x) (dl x)
      refine ⟨∑ x, (t 0).val x • (c x * p x),?_,?_⟩
      · rw [degree,ite_eq_left b]
        apply natDegree_sum_le_of_forall_le; intro x _
        exact (natDegree_smul_le ..).trans ((natDegree_mul_le ..).trans (by have := low x; have := deg x; omega))
      · intro w
        simp only [raw,b,ite_true,eval_finsetSum,eval_smul,eval_mul,eval,l,eval_sub,eval_C,smul_eq_mul]
        exact sum_congr rfl fun _ _ => by unfold dec; ring

theorem decay (t : Tests G n) {N : ℕ} {c : G → ℝ} (ok : Good c N)
    {r : ℝ} (hr : 0≤r) (hr' : r≤1) (l : ∑ x,c x ≤ N*r) (sz : degree n t ≤ N) :
    |raw n t c| ≤ (N.descFactorial (degree n t):ℝ)*r^(degree n t) := by
  induction n generalizing c N with
  | zero => simp [raw,degree]
  | succ n ih =>
    cases b : (t 0).onRow with
    | false =>
      simp only [degree,b,Bool.false_eq_true,ite_false] at sz
      simpa only [raw,b,Bool.false_eq_true,ite_false,degree] using ih (Fin.tail t) ok l sz
    | true =>
      simp only [degree,b,ite_true] at sz
      cases N with
      | zero => omega
      | succ N =>
        let U := (N.descFactorial (degree n (Fin.tail t)):ℝ)*r^(degree n (Fin.tail t))
        have pu : 0 ≤ U := by unfold U; positivity
        have per (x : G) : |c x*(t 0).val x*raw n (Fin.tail t) (dec c x)| ≤ c x*U := by
          by_cases e : c x = 0
          · simp [e]
          have g := ih (Fin.tail t) (ok.smaller e) (by rw [dec_sum]; push_cast at l; linarith) (by omega)
          rw [abs_mul,abs_mul,abs_of_nonneg (ok.pos x)]
          exact mul_le_mul (mul_le_of_le_one_right (ok.pos x) ((t 0).size x)) g (abs_nonneg _) (ok.pos x)
        rw [degree,ite_eq_left b,raw,ite_eq_left b,Nat.succ_descFactorial_succ]
        apply (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun x _ => per x)).trans ?_)
        rw [← sum_mul]; apply (mul_le_mul_of_nonneg_right l pu).trans
        unfold U; push_cast; rw [pow_succ]; exact le_of_eq (by ring)

def moment (t : Tests G n) (c : G → ℝ) := raw n t c / (n.descFactorial (degree n t):ℝ)

theorem moment_bound (t : Tests G n) {c : G → ℝ} (ok : Good c n) {r : ℝ}
    (hr : 0≤r) (hr' : r≤1) (l : ∑ x,c x ≤ n*r) : |moment t c| ≤ r^(degree n t) := by
  have p : (0:ℝ) < n.descFactorial (degree n t) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (fits t)
  rw [moment,abs_div,abs_of_pos p,div_le_iff₀ p,mul_comm]; exact decay t ok hr hr' l (fits t)

theorem moment_draw [Nonempty G] (t : Tests G n) (c : G → ℝ) :
    draw n c (fun g => ∏ i, (t i).val (g i)) = moment t c := by
  induction n generalizing c with
  | zero => simp [draw,moment,raw,degree]
  | succ n ih =>
    let v := Fin.tail t
    let d := degree n v
    let D := (n.descFactorial d:ℝ)
    have step (x : G) (b : G → ℝ) :
        draw n b (fun g => ∏ i, (t i).val ((Fin.cons x g : Table G (n+1)) i)) = (t 0).val x * (raw n v b / D) := by
      simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
      rw [scale]
      exact congrArg ((t 0).val x * ·) (ih v b)
    rw [draw]; simp only [step]
    rw [← sum_mul]
    cases z : (t 0).onRow with
    | true =>
      rw [(t 0).mean z,zero_mul,mul_zero,zero_div,add_zero,moment,raw,degree,ite_eq_left z,ite_eq_left z,
        Nat.succ_descFactorial_succ]
      simp only [Nat.cast_mul,Nat.cast_succ]
      change (∑ x,c x*((t 0).val x*(raw n v (dec c x)/D)))/(n+1) =
        (∑ x,c x*(t 0).val x*raw n v (dec c x))/(((n:ℝ)+1)*D)
      simp only [div_eq_mul_inv,← mul_assoc,← sum_mul,mul_inv_rev]
    | false =>
      have e : (∑ x, c x * (raw n v (dec c x)/D)) =
          ((∑ x,c x)-d)*(raw n v c/D) := by
        simp only [div_eq_mul_inv,← mul_assoc,← sum_mul,euler,d]
      have u := fits v
      have p : (0:ℝ) < Fintype.card G := by positivity
      have p' : (0:ℝ) < D := by unfold D d; exact_mod_cast Nat.descFactorial_pos.mpr u
      have a : (0:ℝ) < (n+1:ℕ).descFactorial d := by
        exact_mod_cast Nat.descFactorial_pos.mpr (show d≤n+1 by unfold d; omega)
      have rel : ((n+1:ℕ).descFactorial d:ℝ)*((n:ℝ)+1-d) = ((n:ℝ)+1)*D := by
        have r := (Nat.descFactorial_succ (n+1) d).symm.trans (Nat.succ_descFactorial_succ n d)
        have h := congrArg (Nat.cast (R := ℝ)) r
        rw [Nat.cast_mul,Nat.cast_sub (show d ≤ n+1 by unfold d; omega),Nat.cast_mul,Nat.cast_succ,mul_comm] at h
        exact h
      simp only [(t 0).off z,one_mul,mul_one,e,sum_const,card_univ,nsmul_eq_mul,moment,raw,degree,z,
        Bool.false_eq_true,ite_false]
      change (((∑ x,c x)-d)*(raw n v c/D) + (n+1-∑ x,c x)*(Fintype.card G*(raw n v c/D))/Fintype.card G) /
        (n+1) = raw n v c/((n+1:ℕ).descFactorial d:ℝ)
      field_simp
      linarith [congrArg (fun l => l*raw n v c) rel]

#print axioms moment_draw
#print axioms moment_bound
#print axioms sandwich
#print axioms euler
#print axioms polynomial
#print axioms decay
end
end MissingWord.Filling
