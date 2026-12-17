module
public import XorMoments
@[expose] public section
namespace MissingWord.Xor
open Finset Function
open scoped Classical
noncomputable section
variable {G : Type} [Fintype G] {m n a M r : ℕ} {η b : ℝ}

abbrev Slot (m : ℕ) := Fin (m+1)
abbrev Profile (G : Type) (m : ℕ) := G → Slot m

structure Counts (m : ℕ) where
  p : Slot m → ℝ
  nonneg : ∀ j, 0 ≤ p j
  sum : ∑ j,p j = 1

namespace Counts
variable (C : Counts m)

def wt (c : Profile G m) := ∏ x,C.p (c x)

theorem pos (c : Profile G m) : 0 ≤ C.wt c := prod_nonneg fun _ _ => C.nonneg _

variable [DecidableEq G]

theorem mass : ∑ c : Profile G m,C.wt c = 1 := by
  unfold wt; rw [← Fintype.prod_sum (κ := fun _ : G => Slot m) (fun _ i => C.p i)]; simp [C.sum]

theorem replace (z : G) (j : Slot m) (f : Profile G m → ℝ) :
    C.p j * ∑ c,C.wt c * f (update c z j) = ∑ c,C.wt c * if c z = j then f c else 0 := by
  let T := Profile G m × Slot m
  let swap : T → T := fun t => (update t.1 z t.2,t.1 z)
  have invol : Function.Involutive swap := fun ⟨c,i⟩ => by simp [swap]
  let e : T ≃ T := ⟨swap,swap,invol,invol⟩
  let F (t : T) := C.wt t.1*C.p t.2*(if t.1 z=j then f t.1 else 0)
  have eq : ∑ t : T,F (e t) = ∑ t : T,F t := e.sum_comp F
  have keep (c : Profile G m) (i : Slot m) : C.wt (update c z i)*C.p (c z) = C.wt c * C.p i := by
    unfold wt
    rw [← mul_prod_erase _ (fun x => C.p (update c z i x)) (mem_univ z),
      ← mul_prod_erase _ (fun x => C.p (c x)) (mem_univ z),update_self]
    rw [prod_congr (s₂ := univ.erase z) rfl (g := fun x => C.p (c x))
      (fun x hx => congrArg C.p (update_of_ne (mem_erase.mp hx).1 i c))]; ring
  change ∑ t : T,F (swap t) = ∑ t : T,F t at eq
  simp only [T,Fintype.sum_prod_type,F,swap,keep,update_self] at eq
  rw [← show ∑ c,C.wt c * (if c z=j then f c else 0) =
        ∑ c,∑ i,C.wt c*C.p i*(if c z=j then f c else 0) by
        simp only [← sum_mul,← mul_sum,C.sum,mul_one]] at eq
  rw [← eq,mul_sum]; apply sum_congr rfl; intro c _
  simp only [mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]; ring

theorem refresh (z : G) (f : Profile G m → ℝ) :
    ∑ c,C.wt c * f c = ∑ c,C.wt c * ∑ j,C.p j * f (update c z j) := by
  simp only [mul_sum]
  rw [sum_comm (s := univ) (t := (univ : Finset (Slot m)))]
  have q (j : Slot m) : ∑ c,C.wt c * (C.p j * f (update c z j)) =
      ∑ c,C.wt c * if c z=j then f c else 0 := by
    rw [← C.replace z j f,mul_sum]; exact sum_congr rfl fun _ _ => by ring
  simp only [q]
  rw [sum_comm]; simp

def mean := ∑ j,C.p j*(j.val:ℝ)

def second := ∑ j,C.p j*(j.val:ℝ)^2

def total (c : Profile G m) := ∑ x,((c x).val:ℝ)

theorem variance :
    ∑ c : Profile G m,C.wt c*(total c-(Fintype.card G:ℝ)*C.mean)^2 ≤ Fintype.card G*C.second := by
  let v (j : Slot m) := (j.val:ℝ)-C.mean
  have mean0 : ∑ j,C.p j*v j = 0 := by simp only [v,mul_sub,sum_sub_distrib,← sum_mul,C.sum,one_mul,mean,sub_self]
  have diag : ∑ j,C.p j*(v j*v j) ≤ C.second := by
    simp only [v,show ∀ x : ℝ, (x-C.mean)*(x-C.mean)=x^2-x*(2*C.mean)+C.mean^2 from fun _ => by ring,
      mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,← mul_assoc,← sum_mul,C.sum]
    change C.second-C.mean*2*C.mean+1*C.mean^2 ≤ _
    nlinarith
  have cov (x y : G) : ∑ c : Profile G m,C.wt c * (v (c x)*v (c y)) ≤ if x=y then C.second else 0 := by
    rw [C.refresh x (fun c => v (c x)*v (c y))]
    by_cases a : x=y
    · subst y; simp only [update_self,← sum_mul,mass,one_mul,ite_true]; exact diag
    · simp only [update_self,update_of_ne (Ne.symm a),← mul_assoc,← sum_mul,mean0,zero_mul,mul_zero,sum_const_zero,ite_eq_right a,le_refl]
  have e (c : Profile G m) : total c-(Fintype.card G:ℝ)*C.mean = ∑ x,v (c x) := by
    simp [total,v,sum_sub_distrib]
  simp only [e,sq,sum_mul,mul_sum]
  rw [sum_comm]
  have h (x : G) : ∑ c : Profile G m, ∑ y,C.wt c * (v (c y)*v (c x)) ≤ C.second := by
    rw [sum_comm]; apply (sum_le_sum (fun y _ => cov y x)).trans; simp
  apply (sum_le_sum (s := univ) fun x _ => h x).trans; simp

/-- Enough mass survives the cutoff with slack for every forced count. -/
theorem retain (e : 0<η) (hc : Fintype.card G = 2*n) (hn : 4 ≤ η^3*n)
    (u : C.mean ≤ 1/2-2*η) (s : C.second ≤ 1+η^3*n) :
    1-η ≤ ∑ c : Profile G m, C.wt c * if total c ≤ (1-2*η)*n then 1 else 0 := by
  have v := C.variance (G := G)
  rw [hc] at v; push_cast at v
  let b (c : Profile G m) := if total c ≤ (1-2*η)*n then (1:ℝ) else 0
  have l (c : Profile G m) : (2*η*n)^2*(C.wt c-C.wt c*b c) ≤ C.wt c*(total c-2*n*C.mean)^2 := by
    unfold b; split
    · simp; exact mul_nonneg (C.pos _) (sq_nonneg _)
    · next a =>
      rw [mul_zero,sub_zero,mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (by linarith [mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α := ℝ) n)]) 2) (C.pos _)
  have h := (sum_le_sum fun c _ => l c).trans v
  rw [← mul_sum,sum_sub_distrib,C.mass] at h
  have np : (0:ℝ)<n := by
    by_contra! q
    have : (n:ℝ)=0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [this,mul_zero] at hn; norm_num at hn
  apply le_of_mul_le_mul_left _ (show 0<(2*η*n)^2 by positivity)
  change _ ≤ _ * ∑ c : Profile G m,C.wt c*b c
  linarith [mul_le_mul_of_nonneg_left s np.le,mul_le_mul_of_nonneg_left hn np.le]
end Counts

/-- Tail probabilities telescope after multiplying by multiplicity. -/
def heavy (b : ℝ) (M r j : ℕ) := (if 2≤j then b/((j:ℝ)^2*(j-1)) else 0) +
  (if j=M then b/M else 0) + (if j=r then b/M else 0)

theorem heavy_pos (p : 0<b) (M r j : ℕ) : 0 ≤ heavy b M r j := by
  have h : 0 ≤ (if 2≤j then b/((j:ℝ)^2*(j-1)) else 0) := by
    split
    · next a => have t : (2:ℝ) ≤ j := by exact_mod_cast a
                have l : 0 < (j:ℝ)-1 := by linarith
                positivity
    · exact le_rfl
  unfold heavy; split_ifs <;> first | positivity | (simp_all only [ite_true]; positivity)

theorem heavy_small (p : 0<b) (l : 3≤M) (k : M≤r) (u : r ≤ 2*M) (h : r≤m) :
    ∑ j : Slot m,heavy b M r j.val*(j.val:ℝ) ≤ 4*b := by
  let v (j : ℕ) : ℝ := if j=0 then 0 else b-b/(j:ℝ)
  have e : ∀ j : ℕ, (if 2≤j then b/((j:ℝ)^2*(j-1)) else 0)*(j:ℝ) = v j-v (j-1) := by
    intro j; by_cases a : 2≤j
    · have t : (2:ℝ) ≤ j := by exact_mod_cast a
      have d : (0:ℝ) < j := by linarith
      have q : 0 < (j:ℝ)-1 := by linarith
      simp only [ite_eq_left a,v,ite_eq_right (show j≠0 by omega),ite_eq_right (show j-1≠0 by omega),
        Nat.cast_sub (by omega : 1≤j),Nat.cast_one]; field_simp; ring
    · rcases (show j=0 ∨ j=1 by omega) with rfl | rfl <;> simp [v]
  have f (j : ℕ) : ∑ i ∈ range (j+1),(v i-v (i-1)) = v j := by
    induction j with
    | zero => simp [v]
    | succ j ih => rw [sum_range_succ,ih,Nat.add_sub_cancel]; ring
  rw [Fin.sum_univ_eq_sum_range (fun j => heavy b M r j*(j:ℝ))]
  simp only [heavy,add_mul,sum_add_distrib,e,ite_mul,zero_mul,sum_ite_eq',mem_range,
    ite_eq_left (show M<m+1 by omega),ite_eq_left (show r<m+1 by omega),f]
  have q : (0:ℝ) < M := by exact_mod_cast (by omega : 0<M)
  have a : (r:ℝ) ≤ 2*M := by exact_mod_cast u
  have z : v m ≤ b := by unfold v; split <;> first | linarith | exact sub_le_self _ (by positivity)
  have y := mul_le_mul_of_nonneg_left a (show 0≤b/M by positivity)
  rw [← mul_assoc,mul_right_comm,div_mul_cancel₀ _ q.ne'] at y
  rw [div_mul_cancel₀ _ q.ne']; linarith

structure Parameters (C : Counts m) (η b : ℝ) (M r : ℕ) : Prop where
  zero : 1/2 ≤ C.p 0 ∧ C.p 0 ≤ 1/2+3*η
  one : ∀ i : Slot m, i.val=1 → C.p i = 1/2-3*η
  upper : C.mean ≤ 1/2-2*η
  moment : C.second ≤ 1+η^3*m
  cubic : ∀ i : Slot m, 2 ≤ i.val → b ≤ C.p i*(i.val:ℝ)^3
  anchor : ∀ i : Slot m, i.val=M ∨ i.val=r → b ≤ C.p i*M

theorem make_counts (e : 0<η) (es : η≤1/16) (p : 0<b) (s : 4*b ≤ η^3)
    (l : 3≤M) (k : M≤r) (u : r ≤ 2*M) (h : r≤m) : ∃ C : Counts m,Parameters C η b M r := by
  let H := fun i : Slot m => heavy b M r i.val
  have nn (i) : 0 ≤ H i := heavy_pos p .. 
  have z (i : Slot m) (hi : i.val≤1) : H i=0 := by
    simp [H,heavy,show ¬2 ≤ i.val by omega,show i.val≠M by omega,show i.val≠r by omega]
  have e₃ : η^3 ≤ η := by nlinarith [pow_le_pow_left₀ e.le (show η≤1 by linarith) 2,
    mul_le_mul_of_nonneg_right (show η^2≤1 by nlinarith) e.le]
  have a := (heavy_small p l k u h).trans s
  change ∑ i,H i*(i.val:ℝ) ≤ _ at a
  have sm : ∑ i,H i ≤ η := by
    apply le_trans _ (a.trans e₃)
    refine sum_le_sum fun i _ => ?_
    by_cases low : i.val ≤ 1
    · simp [z i low]
    exact le_mul_of_one_le_right (nn i) (by exact_mod_cast (show 1 ≤ i.val by omega))
  let t : Slot m := ⟨1,by omega⟩
  have nt : t≠0 := by intro q; have := congrArg Fin.val q; simp [t] at this
  let x := 1/2+3*η-∑ i,H i
  let y := 1/2-3*η
  let f (i : Slot m) := H i + (if i=0 then x else 0) + if i=t then y else 0
  have nx : 0 ≤ x := by unfold x; linarith
  have ny : 0 ≤ y := by unfold y; linarith
  have lower (i) : H i ≤ f i := by unfold f; split_ifs <;> linarith
  have mass : ∑ i,f i = 1 := by simp [f,sum_add_distrib]; unfold x y; ring
  let C : Counts m := ⟨f,fun i => (nn i).trans (lower i),mass⟩
  refine ⟨C,?_,?_,?_,?_,?_,?_⟩
  · change 1/2 ≤ f 0 ∧ f 0 ≤ _
    simp only [f,z 0 (by simp),ite_true,ite_eq_right (Ne.symm nt),zero_add,add_zero]
    unfold x; constructor <;> linarith [sum_nonneg (s := univ) fun i _ => nn i]
  · intro i hi; have q : i=t := Fin.ext hi
    change f i = _
    simp [q,f,z t (by simp [t]),nt,y]
  · change ∑ i,f i*(i.val:ℝ) ≤ _
    simp only [f,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,Fin.val_zero,Nat.cast_zero,
      mul_zero,add_zero,show t.val=1 from rfl,Nat.cast_one,mul_one]
    unfold y; linarith
  · have a₂ : ∑ i,H i*(i.val:ℝ)^2 ≤ η^3*m := by
      apply le_trans _ (mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α := ℝ) m))
      rw [sum_mul]
      refine sum_le_sum fun i _ => ?_
      have q : (i.val:ℝ) ≤ m := by exact_mod_cast (show i.val ≤ m by omega)
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by nlinarith) (nn i)
    change ∑ i,f i*(i.val:ℝ)^2 ≤ _
    simp only [f,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,Fin.val_zero,Nat.cast_zero,
      zero_pow (by decide : 2≠0),mul_zero,add_zero,show t.val=1 from rfl,Nat.cast_one,one_pow,mul_one]
    unfold y; linarith
  · intro i hi
    have q : (2:ℝ) ≤ i.val := by exact_mod_cast hi
    have d : (0:ℝ) < i.val := by linarith
    have g : 0 < (i.val:ℝ)-1 := by linarith
    have hh : b/((i.val:ℝ)^2*(i.val-1)) ≤ H i := by
      unfold H heavy; rw [ite_eq_left hi]; apply le_add_of_le_of_nonneg
      · apply le_add_of_nonneg_right; split <;> positivity
      · split <;> positivity
    apply le_trans _ (mul_le_mul_of_nonneg_right (hh.trans (lower i)) (by positivity : 0 ≤ (i.val:ℝ)^3))
    field_simp; nlinarith
  · intro i hi
    have q : (0:ℝ) < M := by exact_mod_cast (by omega : 0<M)
    have hh : b/M ≤ H i := by
      have l : 2 ≤ i.val := by omega
      have a' : (2:ℝ) ≤ i.val := by exact_mod_cast l
      have g : 0 < (i.val:ℝ)-1 := by linarith
      have a₀ : 0 ≤ b/((i.val:ℝ)^2*(i.val-1)) := by positivity
      have a₁ : 0 ≤ b/M := by positivity
      unfold H heavy; rw [ite_eq_left l]
      rcases hi with w | w <;> rw [ite_eq_left w] <;> split <;> linarith
    exact (div_le_iff₀ q).mp (hh.trans (lower i))

#print axioms make_counts
#print axioms Counts.variance
#print axioms Counts.retain
#print axioms heavy_small
end
end MissingWord.Xor
