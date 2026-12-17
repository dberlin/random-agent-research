module
public import Proposals
@[expose] public section
namespace Overlap.Lists
open Finset
open scoped Classical
noncomputable section
variable {X Y I : Type} [Fintype X] [Fintype Y] {n u k q : ℕ}

def E (f : X → ℝ) := (Fintype.card X : ℝ)⁻¹*∑ x,f x

namespace E

theorem mono {f g : X → ℝ} (h : ∀ x,f x≤g x) : E f ≤ E g := by
  unfold E; exact mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => h x) (by positivity)

theorem nonneg {f : X → ℝ} (h : ∀ x,0≤f x) : 0≤E f :=
  mul_nonneg (by positivity) (sum_nonneg fun x _ => h x)

theorem const [Nonempty X] (r : ℝ) : E (fun _ : X => r) = r := by
  rw [E,sum_const,card_univ,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]

theorem sum (s : Finset I) (f : I → X → ℝ) : E (fun x => ∑ i ∈ s,f i x) = ∑ i ∈ s,E (f i) := by
  unfold E; rw [sum_comm,mul_sum]

theorem add (f g : X → ℝ) : E (fun x => f x+g x) = E f + E g := by simp [E,sum_add_distrib,mul_add]
theorem sub (f g : X → ℝ) : E (fun x => f x-g x) = E f - E g := by simp [E,sum_sub_distrib,mul_sub]
theorem mul (a : ℝ) (f : X → ℝ) : E (fun x => a*f x) = a*E f := by rw [E,← mul_sum,E,mul_left_comm]
theorem times (f : X → ℝ) (a : ℝ) : E (fun x => f x*a) = E f*a := by rw [E,← sum_mul,E,mul_assoc]
theorem exchange (f : X → Y → ℝ) : E (fun x => E (f x)) = E (fun y => E fun x => f x y) := by
  unfold E; rw [← mul_sum,sum_comm,← mul_sum,mul_left_comm]

theorem prod (f : X → Y → ℝ) : E (fun x => E (f x)) = E (fun z : X×Y => f z.1 z.2) := by
  unfold E; rw [← mul_sum,Fintype.card_prod,Fintype.sum_prod_type,Nat.cast_mul,mul_inv,← mul_assoc]

theorem jensen (f : X → ℝ) : E f ^ 2 ≤ E fun x => (f x)^2 := by
  have q := sum_mul_sq_le_sq_mul_sq univ (fun _ : X => (1:ℝ)) f
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at q
  by_cases p : Fintype.card X = 0
  · simp [E,p]
  have h : (0:ℝ)<Fintype.card X := by exact_mod_cast Nat.pos_of_ne_zero p
  unfold E; field_simp; linarith

theorem sqrt {f : X → ℝ} (p : ∀ x,0 ≤ f x) : E (fun x => Real.sqrt (f x)) ≤ Real.sqrt (E f) := by
  rw [Real.le_sqrt (nonneg fun _ => Real.sqrt_nonneg _) (nonneg p)]
  apply (jensen _).trans; exact mono fun x => (Real.sq_sqrt (p x)).le
end E

def xor (a b : Word n) : Word n := fun i => Bool.xor (a i) (b i)

theorem invol (z : Word n) : Function.Involutive (fun a => xor a z) := by
  intro a; funext i; simp [xor]

theorem affinity {A B : Word n → ℝ} (pa : ∀ x,0≤A x) (pb : ∀ x,0≤B x)
    (g : (3/4:ℝ)*Real.sqrt (E A*E B) < E (fun x => E fun y => Real.sqrt (A x*B y))) (z : Word n) :
    E A*E B/4 ≤ E fun x => A x*B (xor x z) := by
  let X := fun x => Real.sqrt (A x*E B)
  let Y := fun x => Real.sqrt (B (xor x z)*E A)
  let V := fun x => Real.sqrt (A x*B (xor x z))
  let D := Real.sqrt (E A*E B)
  have p := E.nonneg pa; have r := E.nonneg pb
  have q : 0 ≤ D := Real.sqrt_nonneg _
  have q₂ : D^2 = E A*E B := Real.sq_sqrt (mul_nonneg p r)
  have swap (f : Word n → ℝ) : E (fun x => f (xor x z)) = E f := by
    let e : Word n ≃ Word n := ⟨fun a => xor a z,fun a => xor a z,invol z,invol z⟩
    exact congrArg ((Fintype.card (Word n):ℝ)⁻¹ * ·) (e.sum_comp f)
  have l : 3/4*D*D ≤ E X*E Y := by
    have w := mul_le_mul_of_nonneg_right g.le q
    simp only [Real.sqrt_mul (pa _),E.mul,E.times] at w
    unfold X Y; simp only [Real.sqrt_mul (pa _),Real.sqrt_mul (pb _),E.times,swap (fun x => Real.sqrt (B x))]
    unfold D at *; rw [Real.sqrt_mul p] at w; rw [Real.sqrt_mul p]; linarith
  have x : E (fun x => X x ^ 2) = E A*E B := by
    unfold X; simp only [Real.sq_sqrt (mul_nonneg (pa _) r),E.times]
  have y : E (fun x => Y x ^ 2) = E A*E B := by
    unfold Y; simp only [Real.sq_sqrt (mul_nonneg (pb _) p),E.times,swap]; ring
  have h (i) : (X i+Y i)^2 = (X i)^2+(Y i)^2+2*D*V i := by
    have eq : X i*Y i = D*V i := by
      unfold X Y D V
      rw [← Real.sqrt_mul (mul_nonneg (pa _) r),← Real.sqrt_mul (mul_nonneg p r)]; congr 1; ring
    nlinarith
  have e := E.jensen (fun i => X i + Y i)
  simp only [h,E.add,E.mul,x,y] at e
  have u : D*D ≤ 2*D*E V := by nlinarith [sq_nonneg (E X-E Y)]
  by_cases a : 0<D
  · have v : D≤2*E V := le_of_mul_le_mul_left (by linarith) a
    have b : E V ^ 2 ≤ E fun i => A i*B (xor i z) :=
      (E.jensen V).trans (E.mono fun i => (Real.sq_sqrt (mul_nonneg (pa _) (pb _))).le)
    nlinarith [pow_le_pow_left₀ q v 2]
  · have z₀ : D=0 := by linarith
    rw [← q₂,z₀]; norm_num; exact E.nonneg fun _ => mul_nonneg (pa _) (pb _)

/-- At each good row some target is seen with conditional probability at
least k/(4q). Affinity accounts for every bad row, even adaptively. -/
theorem hit_bound {A B : Word n → ℝ} (pa : ∀ x,0≤A x) (pb : ∀ x,0≤B x)
    (g : (3/4:ℝ)*Real.sqrt (E A*E B) < E (fun x => E fun y => Real.sqrt (A x*B y)))
    (L : Finset (Word n)) :
    L.card * (E A*E B/4)/(Fintype.card (Word n):ℝ) ≤
      E fun x => E fun y => if xor x y ∈ L then A x*B y else 0 := by
  have h (x y : Word n) : (if xor x y ∈ L then A x*B y else 0) =
      ∑ z ∈ L,if xor x z = y then A x*B (xor x z) else 0 := by
    have j (z : Word n) : xor x z = y ↔ z=xor x y := by
      constructor
      · rintro rfl; funext i; simp [xor]
      · rintro rfl; funext i; simp [xor]
    simp only [j,sum_ite_eq',show xor x (xor x y) = y by funext i; simp [xor]]
  simp only [h,E.sum]
  have q (z : Word n) : E (fun x => E fun y => if xor x z=y then A x*B (xor x z) else 0) =
      (Fintype.card (Word n):ℝ)⁻¹ * E (fun x => A x*B (xor x z)) := by
    rw [← E.mul]; congr 1; funext x; simp only [E,sum_ite_eq,mem_univ,ite_true]
  simp only [q,← mul_sum]
  have e := sum_le_sum (s := L) (fun z _ => affinity pa pb g z)
  rw [sum_const,nsmul_eq_mul] at e
  rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left e (by positivity)

def gain (q u k : ℕ) := (u.descFactorial k:ℝ) / (8*q)^k

theorem gain_nonneg (q u k : ℕ) : 0 ≤ gain q u k := by unfold gain; positivity

theorem gain_le (hq : 0<q) (hu : u≤q) (k : ℕ) : gain q u k ≤ 1 := by
  rw [gain,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast (Nat.descFactorial_le_pow u k).trans (Nat.pow_le_pow_left (by omega : u≤8*q) k)

theorem gain_half (hq : 0<q) (hu : u≤q) (k : ℕ) : 2*gain q u (k+1) ≤ gain q u k := by
  have r : ((u-k:ℕ):ℝ) ≤ q := by exact_mod_cast (show u-k≤q by omega)
  rw [gain,gain,Nat.descFactorial_succ,Nat.cast_mul,pow_succ]
  field_simp; nlinarith [mul_le_mul_of_nonneg_right r (Nat.cast_nonneg (α := ℝ) (u.descFactorial k))]

theorem gain_step (hq : 0<q) (u k : ℕ) : gain q (u+1) (k+1) =
    gain q u (k+1) + (k+1:ℝ)/(8*q)*gain q u k := by
  by_cases h : k≤u
  · rw [gain,gain,gain,Nat.succ_descFactorial_succ,Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_mul,
      Nat.cast_sub h,Nat.cast_succ,pow_succ]; field_simp; ring
  · unfold gain
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr (show u+1<k+1 by omega),
      Nat.descFactorial_eq_zero_iff_lt.mpr (show u<k+1 by omega),Nat.descFactorial_eq_zero_iff_lt.mpr (show u<k by omega)]
    simp

theorem gain_mono (hq : 0<q) (hu : u≤q) (L : Finset (Word n)) (z : Word n) :
    gain q u L.card ≤ gain q u (L.erase z).card := by
  by_cases h : z ∈ L
  · rw [card_erase_of_mem h]
    have a := card_pos.mpr ⟨z,h⟩
    have b := gain_half hq hu (L.card-1)
    rw [Nat.sub_add_cancel a] at b
    linarith [gain_nonneg q u L.card]
  · simp [h]

abbrev Strings (n m : ℕ) := Fin m → Word n

theorem split_mean {m : ℕ} (f : Strings n (m+1) → ℝ) :
    E f = E (fun a => E fun x : Strings n m => f (Fin.cons a x)) := by
  let e := Fin.consEquiv (n:=m) (fun _ => Word n)
  rw [E.prod]
  unfold E
  rw [← Fintype.card_congr e,← e.sum_comp f]
  rfl

theorem split_two {m : ℕ} (f : Strings n (m+1) → Strings n (m+1) → ℝ) :
    E (fun x => E (f x)) = E (fun a => E fun b =>
      E fun x : Strings n m => E fun y : Strings n m => f (Fin.cons a x) (Fin.cons b y)) := by
  rw [split_mean]
  congr 1; funext a
  rw [E.exchange (fun b x => E fun y : Strings n m => f (Fin.cons a x) (Fin.cons b y))]
  congr 1; funext x; exact split_mean _

def covers {m : ℕ} (L : Finset (Word n)) (x y : Strings n m) : Prop :=
  ∀ z ∈ L,∃ i,xor (x i) (y i) = z

theorem progress {A B : Word n → ℝ} (pa : ∀ x,0≤A x) (pb : ∀ x,0≤B x)
    (g : (3/4:ℝ)*Real.sqrt (E A*E B) < E (fun x => E fun y => Real.sqrt (A x*B y)))
    (L : Finset (Word n)) (hu : u≤Fintype.card (Word n)) :
    E A*E B*gain (Fintype.card (Word n)) (u+1) L.card ≤
      E fun a => E fun b => A a*B b*gain (Fintype.card (Word n)) u (L.erase (xor a b)).card := by
  let q := Fintype.card (Word n)
  have p : 0<q := Fintype.card_pos
  cases h : L.card with
  | zero =>
    have l := card_eq_zero.mp h
    simp only [l,erase_empty,card_empty,gain,pow_zero,Nat.descFactorial_zero,Nat.cast_one,div_one,mul_one,E.mul,E.times,le_refl]
  | succ k =>
    let D := gain q u (k+1)
    let G := gain q u k
    have a : 2*D ≤ G := gain_half p hu k
    have ge : 0 ≤ G := gain_nonneg ..
    have e (x y : Word n) : A x*B y*D+
        (if xor x y ∈ L then A x*B y else 0)*(G/2) ≤ A x*B y*gain q u (L.erase (xor x y)).card := by
      split
      · next s =>
        rw [card_erase_of_mem s,h,Nat.add_sub_cancel]
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by change D + G/2 ≤ G; linarith) (mul_nonneg (pa _) (pb _))
      · next s => rw [erase_eq_of_notMem s,h,zero_mul,add_zero]
    have t := hit_bound pa pb g L
    rw [h,Nat.cast_succ] at t
    have z := mul_le_mul_of_nonneg_right t (show 0≤G/2 by positivity)
    have r' : ((k:ℝ)+1)*(E A*E B/4)/q*(G/2) = E A*E B*((k+1:ℝ)/(8*q)*G) := by ring
    rw [r'] at z
    apply le_trans _ (E.mono fun x => E.mono fun y => e x y)
    rw [gain_step p]
    simp only [E.add,E.times,E.mul (A _)]
    unfold D G at *
    unfold q at *
    linarith

def penalty (j : ℕ) := (3/4:ℝ)^j

/-- Unconditional version of the density lemma. The additive error is
multiplied by the square root of density, rather than its inverse. -/
theorem rectangle {m : ℕ} (A B : Strings n m → ℝ)
    (a : ∀ x,0≤A x ∧ A x≤1) (b : ∀ y,0≤B y ∧ B y≤1)
    (L : Finset (Word n)) (u : ℕ) (hu : u ≤ Fintype.card (Word n)) :
    E A*E B*gain (Fintype.card (Word n)) u L.card - penalty (m-u)*Real.sqrt (E A*E B) ≤
    E fun x => E fun y => if covers L x y then A x*B y else 0 := by
  induction m generalizing u L with
  | zero =>
    apply le_trans _ (E.nonneg fun x => E.nonneg fun y => show 0 ≤ (if covers L x y then A x*B y else 0) by
      split; exact mul_nonneg (a x).1 (b y).1; exact le_rfl)
    have p := mul_nonneg (E.nonneg (fun x => (a x).1)) (E.nonneg (fun y => (b y).1))
    have q := (mul_le_of_le_one_left (E.nonneg fun y => (b y).1)
      ((E.mono fun x => (a x).2).trans_eq (E.const 1))).trans ((E.mono fun y => (b y).2).trans_eq (E.const 1))
    rw [Nat.zero_sub,penalty,pow_zero,one_mul,sub_nonpos]
    exact (mul_le_of_le_one_right p (gain_le Fintype.card_pos hu _)).trans (Real.le_sqrt_of_sq_le (by nlinarith))
  | succ m ih =>
    let X := fun x => E (fun t : Strings n m => A (Fin.cons x t))
    let Y := fun y => E (fun t : Strings n m => B (Fin.cons y t))
    have p (x) : 0 ≤ X x := E.nonneg fun _ => (a _).1
    have r (y) : 0 ≤ Y y := E.nonneg fun _ => (b _).1
    have q (x) : X x ≤ 1 := (E.mono fun _ => (a _).2).trans_eq (E.const 1)
    have s (y) : Y y ≤ 1 := (E.mono fun _ => (b _).2).trans_eq (E.const 1)
    have pp := mul_nonneg (E.nonneg p) (E.nonneg r)
    have qq := (mul_le_of_le_one_left (E.nonneg r) ((E.mono q).trans_eq (E.const 1))).trans
      ((E.mono s).trans_eq (E.const 1))
    let D := E X*E Y
    let R := E fun x => E fun y => Real.sqrt (X x*Y y)
    let Q := Fintype.card (Word n)
    let F := fun x y : Strings n (m+1) => if covers L x y then A x*B y else (0:ℝ)
    rw [show E A=E X from split_mean A,show E B=E Y from split_mean B]
    change D*gain Q u L.card-penalty (m+1-u)*Real.sqrt D ≤ E fun x => E (F x)
    have nn : 0 ≤ E fun x => E (F x) := E.nonneg fun x => E.nonneg fun y => by
      unfold F; split; exact mul_nonneg (a _).1 (b _).1; exact le_rfl
    by_cases l : m+1 ≤ u
    · rw [Nat.sub_eq_zero_of_le l,penalty,pow_zero,one_mul]
      apply le_trans _ nn; rw [sub_nonpos]
      exact (mul_le_of_le_one_right pp (gain_le Fintype.card_pos hu _)).trans
        (Real.le_sqrt_of_sq_le (by unfold D; nlinarith))
    have sub (v : ℕ) (hv : v≤Q) :
        (E fun x => E fun y => X x*Y y*gain Q v (L.erase (xor x y)).card) - penalty (m-v)*R ≤
        E fun x => E (F x) := by
      rw [split_two F]
      unfold R
      simp only [← E.mul,← E.sub]
      apply E.mono; intro x; apply E.mono; intro y
      apply (ih (fun t => A (Fin.cons x t)) (fun t => B (Fin.cons y t)) (fun _ => a _) (fun _ => b _)
        (L.erase (xor x y)) v hv).trans
      apply E.mono; intro t; apply E.mono; intro w
      unfold F; split
      · next h =>
        rw [ite_eq_left (show covers L (Fin.cons x t : Strings n (m+1)) (Fin.cons y w) from by
          intro z hz
          by_cases e : z=xor x y
          · exact ⟨0,by simp [e]⟩
          obtain ⟨i,hz⟩ := h z (mem_erase.mpr ⟨e,hz⟩)
          exact ⟨i.succ,by simpa using hz⟩)]
      · split; exact mul_nonneg (a _).1 (b _).1; exact le_rfl
    by_cases h : R ≤ 3/4*Real.sqrt D
    · apply le_trans _ (sub u hu)
      apply sub_le_sub
      · have j := E.mono (fun x => E.mono (fun y => mul_le_mul_of_nonneg_left
          (gain_mono Fintype.card_pos hu L (xor x y)) (mul_nonneg (p x) (r y))))
        simp only [E.times,E.mul (X _)] at j
        exact j
      · rw [show m+1-u=m-u+1 by omega,penalty,penalty,pow_succ,mul_assoc]
        exact mul_le_mul_of_nonneg_left h (by positivity)
    have avg : R ≤ Real.sqrt D := by
      apply (E.mono (fun x => E.sqrt (fun y => mul_nonneg (p x) (r y)))).trans
      simp only [E.mul]; apply (E.sqrt (fun x => mul_nonneg (p x) (E.nonneg r))).trans
      rw [E.times]
    cases u with
    | zero =>
      by_cases k : L.card=0
      · rw [card_eq_zero.mp k]
        have eq : E (fun x => E (F x)) = D := by
          unfold F; simp only [card_eq_zero.mp k,covers,notMem_empty,IsEmpty.forall_iff,implies_true,
            ite_true,E.mul,E.times]
          exact congrArg₂ (· * ·) (split_mean A) (split_mean B)
        rw [eq]; exact (sub_le_self _ (by unfold penalty; positivity)).trans
          (mul_le_of_le_one_right pp (gain_le Fintype.card_pos hu _))
      · apply le_trans _ nn
        rw [gain,Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.pos_of_ne_zero k),Nat.cast_zero,zero_div,mul_zero]
        exact sub_nonpos.mpr (by unfold penalty; positivity)
    | succ v =>
      apply le_trans _ (sub v (by unfold Q; omega))
      rw [Nat.succ_sub_succ_eq_sub]
      exact sub_le_sub (progress p r (lt_of_not_ge h) L (by omega)) (mul_le_mul_of_nonneg_left avg (by unfold penalty; positivity))

#print axioms progress
#print axioms rectangle
#print axioms affinity
#print axioms hit_bound
#print axioms gain_step
end
end Overlap.Lists
