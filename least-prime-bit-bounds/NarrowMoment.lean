module
public import NarrowCenter
@[expose] public section
noncomputable section
namespace LeastPrimeBitBounds.Narrow
open Finset Real GrowingBudget GrowingBudget.FreqModel AdaptiveDivisorBounds SieveModel
open scoped Classical

variable {m h : ℕ} {I : Type} [Fintype I] [Nonempty I]

def wideFee (U : Finset ℕ) (h : ℕ) (C : ℝ) :=
  (boardFee h + 2*(1+harmonic U)) * fog (4*h) (4*C) U ^ 2

private theorem completed (Q U : Finset ℕ) (pq : ∀ q ∈ Q, Nat.Prime q)
    (pu : ∀ p ∈ U, Nat.Prime p) (dj : Disjoint Q U)
    (C D : ℝ) (hc : 0 < C) (hd : 0 < D) (hD : ∀ q ∈ Q, D ≤ q)
    (F G : Finset ℕ → ℝ) (hf : GrowthControl (Fintype.card I) Q C F) (hg : GrowthControl (Fintype.card I) U C G)
    (hc0 : avg (periodOf Q) (fun x => F (active Q x)) = 0)
    (s : I → ℕ) (hm : 0 < m) (hs : ∀ i, s i < 2^m) :
    avg (periodOf (Q∪U)) (fun x => ∏ i, (F (active Q (x+s i)) * G (active U (x+s i)))) ≤
      (if ∃ i, UniqueAt s i then 2*(1+harmonic (Q∪U))*(Fintype.card I * (m:ℝ)/D) else 1) *
        fog (Fintype.card I) (4*C) (Q∪U) ^ 2 := by
  have cop : (periodOf Q).Coprime (periodOf U) := Nat.Coprime.prod_left fun q hq =>
    Nat.Coprime.prod_right fun p hp => (Nat.coprime_primes (pq q hq) (pu p hp)).mpr
      fun e => disjoint_left.mp dj hq (e.symm ▸ hp)
  have pf : Period (periodOf Q) (fun x => ∏ i, F (active Q (x+s i))) := fun _ _ e =>
    prod_congr rfl fun i _ => congrArg F (active_period (e.add_right _))
  have pg : Period (periodOf U) (fun x => ∏ i, G (active U (x+s i))) := fun _ _ e =>
    prod_congr rfl fun i _ => congrArg G (active_period (e.add_right _))
  have hn : 0 ≤ harmonic (Q∪U) := by unfold harmonic;positivity
  simp only [prod_mul_distrib]
  rw [show periodOf (Q∪U) = periodOf Q * periodOf U from prod_union dj,
    avg_mul (period_pos pq) (period_pos pu) cop pf pg]
  apply (le_abs_self _).trans
  rw [abs_mul, sq, ← mul_assoc]
  refine mul_le_mul ?_ (active_average_bound s pu subset_union_right hc G hg) (abs_nonneg _) (by unfold fog;split <;> positivity)
  split
  · next hi =>
      obtain ⟨i,hi⟩ := hi
      rw [mul_right_comm]
      exact unique_cov s pq subset_union_left hc F hf hc0 hd hD hm hs i hi
  · rw [one_mul];exact active_average_bound s pq subset_union_left hc F hf

private theorem board_sum {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (hle : Fintype.card X ≤ Fintype.card Y) (V : Finset ℕ) (C J : ℝ) (hj : 0 ≤ J)
    (f : Board h X Y → ℝ)
    (hf : ∀ z, f z ≤ (if ∃ i, UniqueAt (entry z) i then 2*(1+harmonic V)*J else 1) *
      fog (4*h) (4*C) V ^ 2) :
    ∑ z, f z ≤ Fintype.card (Board h X Y) * (wideFee V h C * (J + 1/(Fintype.card X:ℝ)^h)) := by
  let A := fog (4*h) (4*C) V ^ 2
  let B := 2*(1+harmonic V)
  have hn : 0 ≤ harmonic V := by unfold harmonic; positivity
  have ha : 0 ≤ A := sq_nonneg _
  have hb : 0 ≤ B := by unfold B; positivity
  have bound (z : Board h X Y) : f z ≤ B*J*A + (if z ∈ repeated h X Y then 1 else 0)*A := by
    apply (hf z).trans
    by_cases e : ∃ i, UniqueAt (entry z) i
    · rw [ite_eq_left e]
      exact le_add_of_nonneg_right (mul_nonneg (by split <;> norm_num) ha)
    · simp only [repeated,mem_filter,mem_univ,e,not_false_eq_true,and_self,ite_true,ite_false,one_mul]
      exact le_add_of_nonneg_left (by positivity)
  have card : ((repeated h X Y).card:ℝ) ≤ Fintype.card (Board h X Y) * boardFee h / (Fintype.card X:ℝ)^h :=
    (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast repeated_card (h:=h) hle)
  apply (sum_le_sum fun z _ => bound z).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,← sum_mul,sum_boole,filter_mem_eq_inter,univ_inter]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right card ha)).trans ?_
  change _ ≤ _ * (((boardFee h:ℝ)+B)*A * _)
  have h1 : 0 ≤ (Fintype.card (Board h X Y):ℝ)*boardFee h*A*J := by positivity
  have h2 : 0 ≤ (Fintype.card (Board h X Y):ℝ)*B*A*(1/(Fintype.card X:ℝ)^h) := by positivity
  simp only [div_eq_mul_inv] at h2 ⊢
  linarith only [h1,h2]

set_option maxHeartbeats 800000 in
theorem wide_moment (A B : Finset (Fin m)) (hab : Disjoint A B) (hle : A.card ≤ B.card) (hh : 0 < h)
    (Q U : Finset ℕ) (pq : ∀ q ∈ Q, Nat.Prime q) (pu : ∀ p ∈ U, Nat.Prime p) (dj : Disjoint Q U)
    (C D T : ℝ) (hc : 0 < C) (hd : 0 < D) (ht' : 0 < T) (hD : ∀ q ∈ Q, D ≤ q)
    (F G : Finset ℕ → ℝ) (hf : GrowthControl (4*h) Q C F) (hg : GrowthControl (4*h) U C G)
    (hc0 : avg (periodOf Q) (fun x => F (active Q x)) = 0)
    (g : ℕ → ℝ) (he : ∀ n, g n = F (active Q n) * G (active U n))
    (hshort : ∀ z, Short (periodOf (Q∪U)) T (fun x => g (x+z))) (t X : ℕ) (ht : 0 < t) :
    ∑ x ∈ range X, (trace4 (fun u v => g (x+t*(bitSum A u+bitSum B v))))^h ≤
      (2:ℝ)^(2*(A.card+B.card)*h) * (2*T^(4*h) +
        X * wideFee (Q∪U) h C * ((4*h:ℝ)*(m+t+1)/D + (1:ℝ)/2^(h*A.card))) := by
  let Z := Board h (Bits A) (Bits B)
  let s (z : Z) (i : Corner h) := t*(bitSum A (entry z i).1 + bitSum B (entry z i).2)
  let V := Q∪U
  let f (z : Z) (x : ℕ) := ∏ i, g (x+s z i)
  let k := 4*h
  let J := (4*h:ℝ)*(m+t+1)/D
  have kk : Fintype.card (Corner h) = 4*h := by simp [Corner,Axis];ring
  have hpos : 0 < periodOf V := by
    apply period_pos; intro p hp
    exact (mem_union.mp hp).elim (pq p) (pu p)
  have short (z : Z) : Short (periodOf V) (T^(4*h)) (f z) := by
    have H := Short.prod univ _ _ (fun i _ => hshort (s z i)) (fun i _ => ht'.le)
    rw [prod_const,card_univ,kk] at H
    exact H
  have bound (z : Z) : avg (periodOf V) (f z) ≤
      (if ∃ i, UniqueAt (entry z) i then 2*(1+harmonic V)*J else 1) * fog k (4*C) V ^ 2 := by
    have hu : (∃ i, UniqueAt (s z) i) ↔ ∃ i, UniqueAt (entry z) i := by
      unfold UniqueAt s
      simp only [(offset_injective hab ht).eq_iff]
    have hs (i : Corner h) : s z i < 2^(m+t+1) := by
      have he := Nat.lt_two_pow_self (n := t)
      unfold s
      rw [pow_succ,pow_add]
      nlinarith only [Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add (bitSum_lt (entry z i).1)
        (bitSum_lt (entry z i).2)) ht, Nat.mul_le_mul_left (2^m) he.le]
    have : Nonempty (Fin h) := ⟨⟨0,hh⟩⟩
    have H := completed Q U pq pu dj C D hc hd hD F G (by rw [kk];exact hf) (by rw [kk];exact hg) hc0
      (s z) (by omega : 0 < m+t+1) hs
    simp only [hu,kk] at H
    push_cast at H
    simp only [f,he];exact H
  have hxy : Fintype.card (Bits A) ≤ Fintype.card (Bits B) := by
    simp only [Bits,Fintype.card_fun,Fintype.card_coe,Fintype.card_bool]
    exact Nat.pow_le_pow_right (by decide) hle
  have avgB := board_sum hxy V C J (by unfold J; positivity) (fun z : Z => avg (periodOf V) (f z)) bound
  have hZ : (Fintype.card Z:ℝ) = 2^(2*(A.card+B.card)*h) := by
    rw [board_card]; simp only [Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]
    push_cast; rw [← pow_mul,← pow_mul,← pow_add]; ring_nf
  have hA : (Fintype.card (Bits A):ℝ)^h = 2^(h*A.card) := by simp [Bits,pow_mul,mul_comm h]
  rw [hA] at avgB
  simp_rw [trace_power]
  rw [sum_comm]
  change (∑ z : Z, ∑ x ∈ range X, f z x) ≤ _
  have up (z : Z) := sub_le_iff_le_add.mp ((le_abs_self _).trans ((short z).transfer hpos X))
  refine (sum_le_sum (fun z _ => up z)).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left avgB (Nat.cast_nonneg _))).trans_eq ?_
  rw [← hZ]; unfold V J; ring


lemma wideFee_bound {C : ℝ} {V : Finset ℕ} (hl : 10^20 ≤ log m) (hh : 1 ≤ h) (hm : h ≤ m)
    (hv : ∀ p ∈ V, Nat.Prime p ∧ p ≤ 2^m) (hc : exp (log m ^ 5) ≤ C) : wideFee V h C ≤ C^(16*h) := by
  let l := log m
  have h1 : 10^20 ≤ l := hl
  have h2 : 0 < l := by linarith
  have h3 : l ≤ m := by
    unfold l;exact (log_le_sub_one_of_pos (Nat.cast_pos.mpr (show 0 < m by omega))).trans (by linarith)
  have hr : 1 ≤ (h:ℝ) := by exact_mod_cast hh
  have hu : (h:ℝ) ≤ m := by exact_mod_cast hm
  have h4 : 0 < m := by omega
  have cm : (m:ℝ)^1000 ≤ C := by
    apply le_trans _ hc
    rw [← exp_log (by positivity : 0 < (m:ℝ)^1000),log_pow,exp_le_exp];push_cast
    nlinarith only [show (log m)^2 ≤ (log m)^5 from pow_le_pow_right₀ (by linarith) (by decide),hl]
  have mg : (1000:ℝ) ≤ m := by linarith
  have cm' := (pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ m) (by decide : 2 ≤ 1000)).trans cm
  have cp : 1 ≤ C := by nlinarith
  have cv : 0 < C := by linarith
  have hV : harmonic V ≤ 16*l := by
    have := reciprocal_primes m V hv;unfold l at *;linarith
  have hF : fog (4*h) (4*C) V ≤ C^(5*h) := by
    have e : exp (16*harmonic V) ≤ (m:ℝ)^256 := by
      rw [← exp_log (by positivity : 0 < (m:ℝ)^256),log_pow,exp_le_exp]; push_cast;unfold l at *;linarith
    rw [fog,mul_pow]
    have h5 : (4:ℝ)^(4*h) * ((4*h:ℕ):ℝ) * exp (16*harmonic V) ≤ C^h := by
      apply le_trans (b:=((m:ℝ)^4)^h * ((m:ℝ)^2)^h * ((m:ℝ)^256)^h)
      · apply mul_le_mul _ (e.trans (le_self_pow₀ (by exact one_le_pow₀ (by linarith)) (by omega))) (by positivity) (by positivity)
        apply mul_le_mul _ _ (by positivity) (by positivity)
        · rw [pow_mul];gcongr;linarith
        · push_cast; apply le_trans _ (le_self_pow₀ (show (1:ℝ) ≤ (m:ℝ)^2 by nlinarith) (by omega));nlinarith
      rw [← mul_pow,← mul_pow,← pow_add,← pow_add]
      exact pow_le_pow_left₀ (by positivity) ((pow_le_pow_right₀ (by linarith) (by decide : 4+2+256 ≤ 1000)).trans cm) _
    rw [show 5*h = h+4*h by omega,pow_add]
    linarith only [mul_le_mul_of_nonneg_right h5 (show 0 ≤ C^(4*h) by positivity)]
  have hB : (boardFee h:ℝ) + 2*(1+harmonic V) ≤ C^(6*h) := by
    have e : (boardFee h:ℝ) ≤ C^(5*h) := by
      unfold boardFee;push_cast
      exact (pow_le_pow_left₀ (by positivity) (show 2*(h:ℝ)+1 ≤ C by nlinarith) _).trans
        (pow_le_pow_right₀ cp (by omega))
    have f : 2*(1+harmonic V) ≤ C^(5*h) := (show 2*(1+harmonic V) ≤ C by nlinarith).trans
      (le_self_pow₀ cp (by omega))
    rw [show 6*h = h+5*h by omega,pow_add]
    have : 2 ≤ C^h := (show 2 ≤ C by nlinarith).trans (le_self_pow₀ cp (by omega))
    nlinarith only [e,f,mul_le_mul_of_nonneg_right this (show 0 ≤ C^(5*h) by positivity)]
  rw [wideFee,show 16*h = 6*h+5*h*2 by omega,pow_add,pow_mul C (5*h) 2]
  exact mul_le_mul hB (pow_le_pow_left₀ (by unfold fog;positivity) hF _) (sq_nonneg _) (by positivity)

#print axioms wide_moment
#print axioms wideFee_bound
end LeastPrimeBitBounds.Narrow
