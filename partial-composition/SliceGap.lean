module
public import UnboundedComposition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
@[expose] public section
namespace PartialComposition.Unbounded
open Finset Polynomial
open scoped Classical
noncomputable section

/-! Proposition 15 of the paper, values and upper bound: `SLICE_{2m-1} ∘ PromiseGapOR_k`. -/

/-- Number of coordinates equal to `-1` (encoded by `false`). -/
def zeros {I : Type} [Fintype I] (x : Cube I) : ℕ := ∑ i,if x i then 0 else 1

theorem zeros_le {I : Type} [Fintype I] (x : Cube I) : zeros x≤Fintype.card I := by
  unfold zeros; rw [← card_univ,card_eq_sum_ones]; exact sum_le_sum fun i _ => by split <;> omega

theorem zeros_deg {I : Type} [Fintype I] : Deg (ordinary I).coord 1 (fun x => (zeros x:ℝ)) := by
  have e : (fun x : Cube I => (zeros x:ℝ))=fun x => ∑ i,(1-(ordinary I).coord i x)/2 := by
    funext x; simp only [zeros,Nat.cast_sum]; apply sum_congr rfl; intro i _
    simp only [Bits.coord,ordinary,bit,id_eq,sgn]; by_cases h : x i=true <;> simp [h]
  rw [e]; exact Deg.sum _ _ fun i _ => ((Deg.constant 1).sub (Deg.var i)).div 2

theorem _root_.PartialComposition.Deg.eval_poly {I Ω : Type} {x : I → Ω → ℝ} {y : Ω → ℝ}
    (P : ℝ[X]) (h : Deg x 1 y) : Deg x P.natDegree (fun z => P.eval (y z)) := by
  simp only [eval_eq_sum_range]
  exact Deg.sum _ _ fun i hi => ((h.pow i).smul _).mono (by simp at hi; omega)

/-- `SLICE_n(z) = ∑ z_i` on the promise `∑ z_i = ±1`. -/
def slice (n : ℕ) : Promise (Cube (Fin n)) := fun z =>
  if ∑ i,sgn (z i)=1 then some true else if ∑ i,sgn (z i)=-1 then some false else none

/-- `PromiseGapOR_k`: `-1` at the all-ones input, `1` with at least `⌈3k/4⌉` coordinates `-1`. -/
def gapOr (k : ℕ) : Promise (Cube (Fin k)) := fun x =>
  if zeros x=0 then some false else if (3*k+3)/4≤zeros x then some true else none

theorem slice_sum {n : ℕ} {z : Cube (Fin n)} {w : Bool} (h : slice n z=some w) : ∑ i,sgn (z i)=sgn w := by
  unfold slice at h; split at h
  · rename_i e; cases h; rw [e]; rfl
  · split at h
    · rename_i e; cases h; rw [e]; rfl
    · simp at h

theorem bdeg_pos {I : Type} [Fintype I] {f : Promise (Cube I)} (n : Nonconstant f) : 0<bdeg f := by
  by_contra! h
  obtain ⟨p,t,_,u⟩ := optimal (ordinary I) f
  have z : degree (ordinary I) f=0 := Nat.le_zero.mp h
  rw [z] at t
  obtain ⟨c,k⟩ := Deg.zero_const t
  obtain ⟨a,ha⟩ := n true; obtain ⟨b,hb⟩ := n false
  have r := u a true ha; have s := u b false hb
  simp only [k,sgn,ite_true,Bool.false_eq_true,ite_false] at r s; linarith

theorem sum_first (n m : ℕ) (h : m≤n) : ∑ i : Fin n,sgn (decide (i.val<m))=(m:ℝ)-(n-m) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => sgn (decide (i<m))),range_eq_Ico,
    ← sum_Ico_consecutive _ (Nat.zero_le m) h]
  have e1 : ∑ i ∈ Ico 0 m,sgn (decide (i<m))=∑ i ∈ Ico 0 m,(1:ℝ) :=
    sum_congr rfl fun i hi => by rw [mem_Ico] at hi; simp [sgn,hi.2]
  have e2 : ∑ i ∈ Ico m n,sgn (decide (i<m))=∑ i ∈ Ico m n,(-1:ℝ) :=
    sum_congr rfl fun i hi => by rw [mem_Ico] at hi; simp [sgn,not_lt.mpr hi.1]
  rw [e1,e2]; simp only [sum_const,Nat.card_Ico,nsmul_eq_mul,mul_one,mul_neg,Nat.sub_zero]
  push_cast [Nat.cast_sub h]; ring

theorem slice_nonconstant {m : ℕ} (hm : 1≤m) : Nonconstant (slice (2*m-1)) := by
  intro b; cases b
  · refine ⟨fun i => decide (i.val<m-1),?_⟩
    have e := sum_first (2*m-1) (m-1) (by omega)
    unfold slice; rw [e]; push_cast [Nat.cast_sub hm,Nat.cast_sub (show 1≤2*m by omega)]
    rw [ite_eq_right (by intro k; linarith),ite_eq_left (by ring)]
  · refine ⟨fun i => decide (i.val<m),?_⟩
    have e := sum_first (2*m-1) m (by omega)
    unfold slice; rw [e]; push_cast [Nat.cast_sub (show 1≤2*m by omega)]
    rw [ite_eq_left (by ring)]

theorem gapOr_nonconstant {k : ℕ} (hk : 1≤k) : Nonconstant (gapOr k) := by
  intro b; cases b
  · exact ⟨fun _ => true,by simp [gapOr,zeros]⟩
  · refine ⟨fun _ => false,?_⟩
    have z : zeros (fun _ : Fin k => false)=k := by simp [zeros]
    simp only [gapOr,z]; rw [ite_eq_right (by omega),ite_eq_left (by omega)]

/-- Proposition 15, first three values. -/
theorem slice_udeg {m : ℕ} (hm : 1≤m) : udeg (ordinary (Fin (2*m-1))) (slice (2*m-1)) (1/3)=1 := by
  apply le_antisymm _ (udeg_pos (slice_nonconstant hm) (by norm_num) (by norm_num))
  apply udeg_le (p:=fun z => ∑ i,(ordinary _).coord i z)
  refine ⟨Deg.sum _ _ fun i _ => Deg.var i,fun z w h => ?_⟩
  have e := slice_sum h; simp only [Bits.coord,ordinary,bit,id_eq] at e ⊢; rw [e]; norm_num

theorem gapOr_udeg {k : ℕ} (hk : 1≤k) : udeg (ordinary (Fin k)) (gapOr k) (1/3)=1 := by
  apply le_antisymm _ (udeg_pos (gapOr_nonconstant hk) (by norm_num) (by norm_num))
  apply udeg_le (p:=fun x => -1+20/(9*k)*(zeros x:ℝ))
  refine ⟨(Deg.constant (-1)).add (zeros_deg.smul _),fun x w h => ?_⟩
  dsimp only
  have kp : (0:ℝ)<k := by exact_mod_cast hk
  have zl : (zeros x:ℝ)≤k := by exact_mod_cast (zeros_le x).trans (by simp)
  unfold gapOr at h; split at h
  · rename_i e; cases h; simp [e,sgn]
  · split at h
    · rename_i _ e; cases h
      have l : (3*k:ℝ)≤4*zeros x := by exact_mod_cast (show 3*k≤4*zeros x by omega)
      have u : 20/(9*k)*(zeros x:ℝ)=20*zeros x/(9*k) := by ring
      rw [u,show sgn true=1 from rfl,abs_le]; constructor
      · rw [le_sub_iff_add_le,le_neg_add_iff_add_le,le_div_iff₀ (by positivity)]; nlinarith
      · rw [sub_le_iff_le_add,neg_add_le_iff_le_add,div_le_iff₀ (by positivity)]; nlinarith
    · simp at h

theorem gapOr_bdeg {k : ℕ} (hk : 1≤k) : bdeg (gapOr k)=1 := by
  let _inst : DecidableEq (Fin k) := Classical.decEq _
  apply le_antisymm _ (bdeg_pos (gapOr_nonconstant hk))
  have kp : (0:ℝ)<k := by exact_mod_cast hk
  apply minimum (p:=fun x => -1+2/k*(zeros x:ℝ))
  refine ⟨(Deg.constant (-1)).add (zeros_deg.smul _),fun x => ?_,fun x w h => ?_⟩ <;> dsimp only
  · have zl : (zeros x:ℝ)≤k := by exact_mod_cast (zeros_le x).trans (by simp)
    have z0 : (0:ℝ)≤zeros x := Nat.cast_nonneg _
    have u : 2/k*(zeros x:ℝ)=2*zeros x/k := by ring
    rw [u,abs_le]; constructor
    · have : 0≤2*(zeros x:ℝ)/k := by positivity
      linarith
    · rw [neg_add_le_iff_le_add,div_le_iff₀ kp]; linarith
  · unfold gapOr at h; split at h
    · rename_i e; cases h; norm_num [e,sgn]
    · split at h
      · rename_i _ e; cases h
        have l : (3*k:ℝ)≤4*zeros x := by exact_mod_cast (show 3*k≤4*zeros x by omega)
        have u : 2/k*(zeros x:ℝ)=2*zeros x/k := by ring
        rw [u,show sgn true=1 from rfl,one_mul,le_neg_add_iff_add_le,le_div_iff₀ kp]; linarith
      · simp at h

section Composition
variable (m k : ℕ)

abbrev SliceGap := composition (slice (2*m-1)) fun _ : Fin (2*m-1) => gapOr k

/-- Summing block approximants of error `η` approximates the composition. -/
theorem sum_blocks {D : ℕ} {η : ℝ} (q : Cube (Fin k) → ℝ) (hq : Deg (ordinary (Fin k)).coord D q)
    (e : ∀ x w,gapOr k x=some w → |q x-sgn w|≤η) (b : ((2*m-1:ℕ):ℝ)*η≤1/3) :
    udeg (blocks fun _ : Fin (2*m-1) => Fin k) (SliceGap m k) (1/3)≤D := by
  apply udeg_le (p:=fun x => ∑ i,q (x i))
  refine ⟨Deg.sum _ _ fun i _ => ?_,fun x w h => ?_⟩
  · have a := hq.subst (y:=(blocks fun _ : Fin (2*m-1) => Fin k).coord) (fun x => x i) (a:=1)
      (fun j => Deg.var (x:=(blocks fun _ : Fin (2*m-1) => Fin k).coord) (Sigma.mk i j))
    rwa [mul_one] at a
  unfold SliceGap composition at h; split at h
  · rename_i c
    have s := slice_sum h; rw [← s,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ _i : Fin (2*m-1),η := sum_le_sum fun i _ => e _ _ (c.choose_spec i)
      _ ≤ _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; exact b
  · simp at h

theorem slice_gap_upper_k : udeg (blocks fun _ : Fin (2*m-1) => Fin k) (SliceGap m k) (1/3)≤k := by
  have t := exactDegree (ordinary (Fin k)) (label (gapOr k)); rw [Fintype.card_fin] at t
  exact sum_blocks m k (η:=0) _ t (fun x w h => by simp [label,h]) (by simp)

theorem cheb_growth (n : ℕ) {y : ℝ} (hy : 7≤y) : (13:ℝ)^n/2≤(Chebyshev.T ℝ n).eval y := by
  have step : ∀ n : ℕ,1≤n → 13*(Chebyshev.T ℝ n).eval y≤(Chebyshev.T ℝ (n+1)).eval y ∧
      0≤(Chebyshev.T ℝ n).eval y := by
    intro n hn; induction n with
    | zero => omega
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with h|h
      · subst h; simp only [zero_add,Nat.cast_one,Chebyshev.T_one,eval_X]
        rw [show (1:ℤ)+1=2 by norm_num,Chebyshev.T_two]; simp; constructor <;> nlinarith
      · obtain ⟨a,b⟩ := ih h
        have r := Chebyshev.T_add_two ℝ (n:ℤ)
        push_cast at r ⊢
        rw [show (n:ℤ)+1+1=n+2 by ring,r]; simp only [eval_sub,eval_mul,eval_X,eval_ofNat]
        constructor <;> nlinarith
  induction n with
  | zero => norm_num [Chebyshev.T_zero]
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with h|h
    · subst h; simp; linarith
    · have a := (step n h).1; push_cast at a ⊢; rw [pow_succ]; nlinarith

/-- Proposition 15, upper bound through Chebyshev polynomials: degree `d` suffices when `24m ≤ 13^d`. -/
theorem slice_gap_upper_log (hk : 16≤k) (d : ℕ) (hd : 24*m≤13^d) :
    udeg (blocks fun _ : Fin (2*m-1) => Fin k) (SliceGap m k) (1/3)≤d := by
  rcases Nat.eq_zero_or_pos m with h0|hm
  · subst h0
    apply udeg_le (p:=fun _ => 0); refine ⟨Deg.constant 0,fun x w h => ?_⟩
    unfold SliceGap composition at h; split at h
    · have s := slice_sum h; simp at s; cases w <;> norm_num [sgn] at s
    · simp at h
  set a := (3*k+3)/4
  have ak : a<k := by omega
  have a3 : 3*(k-a)≤a := by omega
  have a3' : (3:ℝ)*((k:ℝ)-a)≤a := by
    have h := (Nat.cast_le (α:=ℝ)).mpr a3; push_cast [Nat.cast_sub ak.le] at h; linarith
  let A : ℝ := (k:ℝ)-a
  have Ap : 0<A := by
    have : (a:ℝ)<k := by exact_mod_cast ak
    unfold A; linarith
  let l := fun t : ℝ => (a+k-2*t)/A
  have l0 : 7≤l 0 := by
    simp only [l]; rw [le_div_iff₀ Ap]; unfold A; linarith
  have Tl0 := cheb_growth d l0
  have Tp : 0<(Chebyshev.T ℝ d).eval (l 0) := lt_of_lt_of_le (by positivity) Tl0
  let Q := fun x : Cube (Fin k) => 1-2/(Chebyshev.T ℝ d).eval (l 0)*(Chebyshev.T ℝ d).eval (l (zeros x))
  have dl : Deg (ordinary (Fin k)).coord 1 (fun x => l (zeros x)) :=
    (((Deg.constant ((a:ℝ)+k)).sub (zeros_deg.smul 2)).div A)
  have dq : Deg (ordinary (Fin k)).coord d Q := by
    have e := Deg.eval_poly (Chebyshev.T ℝ d) dl
    rw [Chebyshev.natDegree_T] at e; simp only [Int.natAbs_natCast] at e
    exact (Deg.constant 1).sub (e.smul _)
  have mp : (0:ℝ)<m := by exact_mod_cast hm
  have md : (24*m:ℝ)≤13^d := by exact_mod_cast hd
  apply sum_blocks m k Q dq (η:=1/(6*m)) _ (by
    rw [mul_one_div,div_le_iff₀ (by positivity)]
    have : ((2*m-1:ℕ):ℝ)=2*m-1 := by push_cast [Nat.cast_sub (show 1≤2*m by omega)]; ring
    rw [this]; linarith)
  intro x w h
  unfold gapOr at h; split at h
  · rename_i e; cases h; simp only [Q,e,Nat.cast_zero]
    rw [div_mul_cancel₀ _ Tp.ne',sgn]; norm_num
  · split at h
    · rename_i _ e; cases h
      have zl : (zeros x:ℝ)≤k := by exact_mod_cast (zeros_le x).trans (by simp)
      have za : (a:ℝ)≤zeros x := by exact_mod_cast e
      have lt : |l (zeros x)|≤1 := by
        simp only [l]; rw [abs_div,abs_of_pos Ap,div_le_one Ap,abs_le]; unfold A; constructor <;> linarith
      have b := Chebyshev.abs_eval_T_real_le_one (d:ℤ) lt
      simp only [Q,sgn,ite_true,sub_sub_cancel_left,abs_neg,abs_mul,abs_div,abs_of_pos Tp]
      calc
        _ ≤ 2/(Chebyshev.T ℝ d).eval (l 0)*1 := by
          rw [abs_two]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast b) (by positivity)
        _ ≤ 2/((13:ℝ)^d/2) := by rw [mul_one]; exact div_le_div_of_nonneg_left (by norm_num) (by positivity) Tl0
        _ ≤ _ := by
          rw [div_div_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    · simp at h

theorem slice_gap_upper (hk : 16≤k) :
    udeg (blocks fun _ : Fin (2*m-1) => Fin k) (SliceGap m k) (1/3)≤min k (Nat.clog 13 (24*m)) :=
  le_min (slice_gap_upper_k m k) (slice_gap_upper_log m k hk _ (Nat.le_pow_clog (by norm_num) _))

#print axioms slice_udeg
#print axioms gapOr_udeg
#print axioms gapOr_bdeg
#print axioms slice_gap_upper
end Composition

end
end PartialComposition.Unbounded
