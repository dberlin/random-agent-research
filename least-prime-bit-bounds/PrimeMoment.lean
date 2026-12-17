module
public import PrimeGrouping

/-! Mixed fourth trace moment. The offset is summed over a complete interval,
not over the complement of the feet. Nonnegativity permits that relaxation. -/
@[expose] public section
noncomputable section
namespace LeastPrimeBitBounds
open Finset Real GrowingBudget GrowingBudget.FreqModel
open scoped Classical

variable {m h P R : ℕ} {I : Type} [Fintype I] [Nonempty I]

def fee (U : Finset ℕ) (h : ℕ) (C : ℝ) :=
  (boardFee h + 2*C*(1+harmonic U)) * densityFee U (4*h) C ^ 2

private theorem completed (Q U : Finset ℕ) (pq : ∀ q ∈ Q, Nat.Prime q)
    (pu : ∀ p ∈ U, Nat.Prime p) (dj : Disjoint Q U)
    (L : Finset (Finset ℕ)) (hl : ∀ a ∈ L, a ⊆ U)
    (c : ℕ → ℝ) (b : Finset ℕ → ℝ) (hb : ∀ a ∈ L, |b a| ≤ 1)
    (C D : ℝ) (hc : 1 ≤ C) (hd : 0 < D) (hcq : ∀ q ∈ Q, |c q| ≤ C ∧ D ≤ q)
    (s : I → ℕ) (hm : 0 < m) (hs : ∀ i, s i < 2^m) :
    avg (periodOf (Q∪U)) (fun x => ∏ i, (test Q c (x+s i) * weight L b (x+s i))) ≤
      (if ∃ i, UniqueAt s i then 2*C*(1+harmonic (Q∪U))*(Fintype.card I * (m:ℝ)/D) else 1) *
        densityFee (Q∪U) (Fintype.card I) C ^ 2 := by
  have cop : (periodOf Q).Coprime (periodOf U) := Nat.Coprime.prod_left fun q hq =>
    Nat.Coprime.prod_right fun p hp => (Nat.coprime_primes (pq q hq) (pu p hp)).mpr
      fun e => disjoint_left.mp dj hq (e.symm ▸ hp)
  let F (x : ℕ) := ∏ i, test Q c (x+s i)
  let G (x : ℕ) := ∏ i, weight L b (x+s i)
  have hf : Period (periodOf Q) F := fun _ _ e => prod_congr rfl fun i _ =>
    period_test Q c (e.add_right _)
  have hg : Period (periodOf U) G := fun _ _ e => prod_congr rfl fun i _ =>
    period_weight U hl b (e.add_right _)
  let A := densityFee (Q∪U) (Fintype.card I) C
  have h0 := zero_le_one.trans hc
  have h1 : 1 ≤ 2*C := by linarith
  have hp : 0 ≤ harmonic (Q∪U) := by unfold harmonic; positivity
  have hw : |avg (periodOf U) G| ≤ A := by
    refine crude_estimate s pu subset_union_right hc (F := weight L b) ?_
    intro x
    rw [abs_of_nonneg (show 0 ≤ weight L b x from sq_nonneg _)]
    exact (weight_bound hl hb x).trans (le_mul_of_one_le_left (sq_nonneg _) h1)
  simp only [prod_mul_distrib]
  rw [show periodOf (Q∪U) = periodOf Q * periodOf U from prod_union dj,
    avg_mul (period_pos pq) (period_pos pu) cop hf hg]
  apply (le_abs_self _).trans
  rw [abs_mul, sq, ← mul_assoc]
  refine mul_le_mul ?_ hw (abs_nonneg _) (mul_nonneg (by split <;> positivity) (fee_nonneg h0 ..))
  split
  · next hi =>
      obtain ⟨i,hi⟩ := hi
      rw [mul_right_comm]
      exact unique_test s pq subset_union_left hc (fun q h => (hcq q h).1) hd (fun q h => (hcq q h).2) hm hs i hi
  · rw [one_mul]
    refine crude_estimate s pq subset_union_left hc (F := test Q c) ?_
    intro x
    apply (test_bound pq h0 (fun q h => (hcq q h).1) x).trans
    have hh := shell_ge Q x
    exact mul_le_mul (by linarith) (by nlinarith) (by linarith) (by positivity)

private theorem board_sum {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (hle : Fintype.card X ≤ Fintype.card Y) (V : Finset ℕ) (C J : ℝ) (hc : 1 ≤ C) (hj : 0 ≤ J)
    (f : Board h X Y → ℝ)
    (hf : ∀ z, f z ≤ (if ∃ i, UniqueAt (entry z) i then 2*C*(1+harmonic V)*J else 1) *
      densityFee V (4*h) C ^ 2) :
    ∑ z, f z ≤ Fintype.card (Board h X Y) * (fee V h C * (J + 1/(Fintype.card X:ℝ)^h)) := by
  let A := densityFee V (4*h) C ^ 2
  let B := 2*C*(1+harmonic V)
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

set_option maxHeartbeats 650000 in
theorem mixed_moment (A B : Finset (Fin m)) (hab : Disjoint A B) (hle : A.card ≤ B.card) (hh : 0 < h)
    (Q U : Finset ℕ) (pq : ∀ q ∈ Q, Nat.Prime q ∧ q ≤ P) (pu : ∀ p ∈ U, Nat.Prime p) (dj : Disjoint Q U)
    (L : Finset (Finset ℕ)) (hl : ∀ a ∈ L, a ⊆ U ∧ periodOf a ≤ R) (nl : L.card ≤ R)
    (c : ℕ → ℝ) (b : Finset ℕ → ℝ) (hb : ∀ a ∈ L, |b a| ≤ 1) (C D : ℝ) (hc : 1 ≤ C) (hd : 0 < D)
    (hcq : ∀ q ∈ Q, |c q| ≤ C ∧ D ≤ q) (t X : ℕ) (ht : 0 < t) :
    ∑ x ∈ range X, (trace4 (fun u v => let n := x+t*(bitSum A u+bitSum B v); test Q c n * weight L b n))^h ≤
      (2:ℝ)^(2*(A.card+B.card)*h) * (2*(C*(P*R^2 : ℝ)^2)^(4*h) +
        X * fee (Q∪U) h C * ((4*h:ℝ)*(m+t+1)/D + (1:ℝ)/2^(h*A.card))) := by
  let Z := Board h (Bits A) (Bits B)
  let s (z : Z) (i : Corner h) := t*(bitSum A (entry z i).1 + bitSum B (entry z i).2)
  let V := Q∪U
  let f (z : Z) (x : ℕ) := ∏ i, test Q c (x+s z i) * weight L b (x+s z i)
  let k := 4*h
  let J := (4*h:ℝ)*(m+t+1)/D
  have kk : Fintype.card (Corner h) = 4*h := by simp [Corner,Axis];ring
  have hpos : 0 < periodOf V := by
    apply period_pos; intro p hp
    exact (mem_union.mp hp).elim (fun h => (pq p h).1) (pu p)
  have short (z : Z) : Short (periodOf V) ((C*((P:ℝ)*R^2)^2)^(4*h)) (f z) := by
    have ha : periodOf Q ∣ periodOf V := prod_dvd_prod_of_subset _ _ _ subset_union_left
    have hu : periodOf U ∣ periodOf V := prod_dvd_prod_of_subset _ _ _ subset_union_right
    have h (i : Corner _) := (short_test pq (zero_le_one.trans hc) (fun q h => (hcq q h).1) ha (s z i)).mul
      (short_weight pu hl nl hb hu (s z i)) (by positivity)
    have H := Short.prod univ _ _ (fun i _ => h i) (fun i _ => by positivity)
    rw [prod_const,card_univ,kk,show C*(P:ℝ)^2*((R:ℝ)^2)^2 = C*(P*R^2:ℝ)^2 by ring] at H
    exact H
  have bound (z : Z) : avg (periodOf V) (f z) ≤
      (if ∃ i, UniqueAt (entry z) i then 2*C*(1+harmonic V)*J else 1) * densityFee V k C ^ 2 := by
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
    have H := completed Q U (fun q h => (pq q h).1) pu dj L (fun a h => (hl a h).1) c b hb C D hc hd hcq
      (s z) (by omega : 0 < m+t+1) hs
    simp only [hu,kk] at H
    push_cast at H
    exact H
  have hxy : Fintype.card (Bits A) ≤ Fintype.card (Bits B) := by
    simp only [Bits,Fintype.card_fun,Fintype.card_coe,Fintype.card_bool]
    exact Nat.pow_le_pow_right (by decide) hle
  have avgB := board_sum hxy V C J hc (by unfold J; positivity) (fun z : Z => avg (periodOf V) (f z)) bound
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

#print axioms mixed_moment
end LeastPrimeBitBounds
