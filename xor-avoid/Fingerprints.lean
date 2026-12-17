module
public import BlockSearch
@[expose] public section
namespace MissingWord.Quantum.Block
open Finset Function
open scoped Classical
noncomputable section
variable {X Y I : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

def avg (f : X → ℝ) := (Fintype.card X:ℝ)⁻¹ * ∑ x, f x

namespace avg
omit [Nonempty X] in
theorem mono {f g : X → ℝ} (h : ∀ x,f x ≤ g x) : avg f ≤ avg g :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => h _) (by positivity)

theorem const (r : ℝ) : avg (fun _ : X => r) = r := by
  rw [avg,sum_const,card_univ,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]

omit [Nonempty X] in
theorem sum (S : Finset I) (f : I → X → ℝ) : avg (fun x => ∑ i ∈ S,f i x) = ∑ i ∈ S,avg (f i) := by
  unfold avg; rw [sum_comm,mul_sum]

omit [Nonempty X] in
theorem add (f g : X → ℝ) : avg (fun x => f x + g x) = avg f + avg g := by simp [avg,mul_add,sum_add_distrib]
omit [Nonempty X] in
theorem sub (f g : X → ℝ) : avg (fun x => f x - g x) = avg f - avg g := by simp [avg,mul_sub,sum_sub_distrib]
omit [Nonempty X] in
theorem mul (a : ℝ) (f : X → ℝ) : avg (fun x => a*f x) = a*avg f := by rw [avg,← mul_sum,avg,mul_left_comm]
omit [Nonempty X] in
theorem times (f : X → ℝ) (a : ℝ) : avg (fun x => f x*a) = avg f*a := by rw [avg,← sum_mul,avg,mul_assoc]
omit [Nonempty X] [Nonempty Y] in
theorem pair (f : X × Y → ℝ) : avg f = avg fun x => avg fun y => f (x,y) := by
  unfold avg; rw [← mul_sum,Fintype.card_prod,Fintype.sum_prod_type,Nat.cast_mul,mul_inv,← mul_assoc]

omit [Nonempty X] [Nonempty Y] in
theorem perm (e : X ≃ Y) (f : Y → ℝ) : avg (fun x => f (e x)) = avg f := by
  unfold avg; rw [Fintype.card_congr e,e.sum_comp f]

omit [Nonempty X] in
theorem prod [DecidableEq X] {Y : X → Type} [∀ x, Fintype (Y x)] (f : (x : X) → Y x → ℝ) :
    avg (fun t : ∀ x,Y x => ∏ x,f x (t x)) = ∏ x,avg (f x) := by
  unfold avg; rw [← Fintype.prod_sum,Fintype.card_pi,Nat.cast_prod,prod_mul_distrib,prod_inv_distrib]

omit [Nonempty X] in
theorem refresh [DecidableEq X] {Y : X → Type} [∀ x,Fintype (Y x)] [∀ x,Nonempty (Y x)]
    (x : X) (f : (∀ i,Y i) → ℝ) : avg f = avg fun t => avg fun j => f (update t x j) := by
  let T := ((i : X) → Y i) × Y x
  let g := fun p : T => (update p.1 x p.2,p.1 x)
  have h : Function.Involutive g := fun ⟨t,j⟩ => by simp [g]
  let e : T ≃ T := ⟨g,g,h,h⟩
  have q := perm e (fun p => f p.1)
  rw [pair,pair (X := ∀ i,Y i) (Y := Y x) (fun p => f p.1)] at q
  simp only [const] at q; exact q.symm
end avg

variable {n j J h a : ℕ}

abbrev Label (n : ℕ) := Wire (n+1)
abbrev Hash (n h : ℕ) := Fin h → Label n
abbrev Seed (n J : ℕ) := (j : Fin J) → Hash n (j.val+10)
abbrev Input (n : ℕ) := Wire n → Label n

def sign (x : Bool) : ℝ := if x then -1 else 1

def inner (s x : Label n) : ℝ := ∏ i, sign (s i && x i)

def hash (s : Hash n h) (x : Label n) : Wire h := fun i => decide (inner (s i) x=1)

theorem parity (s x : Label n) : inner s x=1 ∨ inner s x = -1 := by
  have p : |inner s x| = 1 := by
    rw [inner,Finset.abs_prod]; have g (b) : |sign b|=1 := by unfold sign; split <;> norm_num
    simp [g]
  exact (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp p

theorem agreement {x y : Label n} (h : x≠y) :
    avg (fun s : Label n => if decide (inner s x=1)=decide (inner s y=1) then (1:ℝ) else 0) = 1/2 := by
  have e (s : Label n) : (if decide (inner s x=1)=decide (inner s y=1) then (1:ℝ) else 0) =
      (1+inner s x*inner s y)*(1/2) := by
    rcases parity s x with p|p <;> rcases parity s y with q|q <;> norm_num [p,q]
  have z : avg (fun s => inner s x*inner s y) = 0 := by
    simp only [inner,← prod_mul_distrib]
    rw [avg.prod (Y := fun _ => Bool) (fun i b => sign (b && x i) * sign (b && y i))]
    obtain ⟨i,p⟩ := Function.ne_iff.mp h
    apply prod_eq_zero (mem_univ i)
    cases a : x i <;> cases b : y i <;> simp [a,b] at p <;> norm_num [avg,Fintype.sum_bool,sign]
  simp only [e,avg.times,avg.add,avg.const,z]; ring

theorem collision {x y : Label n} (p : x≠y) (h : ℕ) :
    avg (fun s : Hash n h => if hash s x=hash s y then (1:ℝ) else 0) = (1/2:ℝ)^h := by
  have q := avg.prod (X := Fin h) (Y := fun _ => Label n) (fun _ s =>
    if decide (inner s x=1)=decide (inner s y=1) then (1:ℝ) else 0)
  simpa only [agreement p,Fintype.prod_ite_zero,prod_const_one,prod_const,card_univ,Fintype.card_fin,
    hash,funext_iff] using q

def marks (x y : Input n) (s : Seed n J) : Marks n := fun j i =>
  if h : j<J then hash (s ⟨j,h⟩) (x i) = hash (s ⟨j,h⟩) (y i) else False

theorem earlier (f g : Marks n) (q : ∀ l<j, f l=g l) : circuit a f j=circuit a g j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [circuit,circuit,q _ (by omega),ih (fun l h => q l (by omega))]

theorem fresh (x y : Input n) (j : Fin J) (s : Seed n J) (b : Hash n (j.val+10)) :
    state a (marks x y (update s j b)) j.val = state a (marks x y s) j.val := by
  unfold state; congr 1
  apply earlier; intro l h; funext i
  have e : (⟨l,by omega⟩ : Fin J) ≠ j := fun q => by have := congrArg Fin.val q; simp only at this; omega
  simp [marks,show l<J by omega,update_of_ne e]

def flagMass (a : ℕ) (x y : Input n) (j : ℕ) (i : Wire n) (s : Seed n J) :=
  if marks x y s j i then (state a (marks x y s) j i)^2 else 0

theorem false_mass (a : ℕ) (x y : Input n) (j : Fin J) (i : Wire n) (d : x i ≠ y i) :
    avg (flagMass (J:=J) a x y j.val i) = (1/2:ℝ)^(j.val+10)*
      avg (fun s : Seed n J => (state a (marks x y s) j.val i)^2) := by
  rw [avg.refresh j,← avg.mul]
  congr 1; funext s
  have e (b : Hash n (j.val+10)) : flagMass a x y j.val i (update s j b) =
      (if hash b (x i) = hash b (y i) then (1:ℝ) else 0)*(state a (marks x y s) j.val i)^2 := by
    rw [flagMass,fresh,ite_mul,one_mul,zero_mul]; simp [marks]
  simp only [e,avg.times,collision d]

def hits (x y : Input n) := univ.filter fun i => x i=y i

theorem prob_mean (a : ℕ) (x y : Input n) (j : Fin J) (i : Wire n) :
    avg (fun s : Seed n J => prob a (marks x y s) j.val i) ≤
    (hits x y).card * (9:ℝ)^j.val / 2^width n a j.val + (1/2:ℝ)^(j.val+10) := by
  let S := cell (width n a j.val) i
  let t := (1/2:ℝ)^(j.val+10)
  let v := fun (u : Wire n) (s : Seed n J) => (state a (marks x y s) j.val u)^2
  let b := fun u : Wire n => if x u=y u then (9:ℝ)^j.val else 0
  have per (u : Wire n) : avg (flagMass (J:=J) a x y j.val u) ≤ b u+t*avg (v u) := by
    by_cases d : x u=y u
    · have h : avg (flagMass (J:=J) a x y j.val u) ≤ (9:ℝ)^j.val := by
        apply (avg.mono (fun s => show flagMass (J:=J) a x y j.val u s ≤ (9:ℝ)^j.val by
          rw [flagMass]; split; exact peak ..; positivity)).trans_eq (avg.const _)
      have p : 0≤avg (v u) := by unfold avg v; positivity
      simp only [b,ite_eq_left d]; exact h.trans (le_add_of_nonneg_right (mul_nonneg (by unfold t; positivity) p))
    · rw [false_mass _ _ _ _ _ d]; simp [b,d,t,v]
  have q : ∑ u ∈ S,avg (v u) = (S.card:ℝ) := by
    rw [← avg.sum]
    have eq (s : Seed n J) : ∑ u ∈ S,v u s = (S.card:ℝ) := Program.unit _ (radius ..) i
    simp only [eq,avg.const]
  have y' : ∑ u ∈ S,b u ≤ (hits x y).card*(9:ℝ)^j.val := by
    unfold b; rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card (filter_subset_filter _ (subset_univ S))) (by positivity)
  have l := sum_le_sum (s:=S) (fun u _ => per u)
  rw [sum_add_distrib,← mul_sum,q,← avg.sum] at l
  have sz : (S.card:ℝ) = 2^width n a j.val := by exact_mod_cast cell_size (min_le_left n (a*(j.val+1))) i
  change avg (fun s : Seed n J => (∑ u ∈ S,flagMass a x y j.val u s)/(S.card:ℝ)) ≤ _
  rw [sz]; simp only [div_eq_mul_inv,avg.times]
  rw [sz] at l
  have z := mul_le_mul_of_nonneg_right (l.trans (add_le_add y' le_rfl))
    (by positivity : 0 ≤ ((2:ℝ)^width n a j.val)⁻¹)
  rw [add_mul,mul_assoc t,mul_inv_cancel₀ (by positivity),mul_one] at z
  exact z

#print axioms collision
#print axioms fresh
#print axioms prob_mean
end
end MissingWord.Quantum.Block
