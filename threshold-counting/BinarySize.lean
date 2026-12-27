module

public import RationalWidth

@[expose] public section

namespace ThresholdCounting

/-- A possibly unreduced pair of signed integers. Bounding these also bounds
both components after normalization. -/
def Fits (q : ℚ) (n : ℕ) : Prop :=
  ∃ a b : ℤ, b ≠ 0 ∧ q = (a : ℚ) / b ∧ a.natAbs ≤ 2^n ∧ b.natAbs ≤ 2^n

namespace Fits
variable {q r : ℚ} {n m : ℕ}

lemma reduced (h : Fits q n) : q.num.natAbs ≤ 2^n ∧ q.den ≤ 2^n := by
  obtain ⟨a,b,hb,e,x,y⟩ := h
  rw [← Rat.divInt_eq_div] at e
  obtain ⟨k,ka,kb⟩ := Rat.num_den_mk hb e
  have hk : 0 < k.natAbs := Int.natAbs_pos.mpr (by intro g; simp [g] at kb; contradiction)
  rw [ka,Int.natAbs_mul] at x
  rw [kb,Int.natAbs_mul,Int.natAbs_natCast] at y
  exact ⟨(Nat.le_mul_of_pos_left _ hk).trans x,(Nat.le_mul_of_pos_left _ hk).trans y⟩

lemma bits (h : Fits q n) : scalarBits q ≤ 2 * (n+1) := by
  have hn := (Nat.log_mono_right (b := 2) h.reduced.1).trans_eq (Nat.log_pow (by decide) _)
  have hd := (Nat.log_mono_right (b := 2) h.reduced.2).trans_eq (Nat.log_pow (by decide) _)
  unfold scalarBits; omega

lemma of_bits (q : ℚ) : Fits q (scalarBits q) := by
  have h := scalarBits_bound q
  refine ⟨q.num,q.den,by positivity,by rw [Int.cast_natCast,Rat.num_div_den],?_,?_⟩
  · exact (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ q.den_pos).trans h)
  · rw [Int.natAbs_natCast]; exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans h

lemma nat {k : ℕ} (h : k ≤ 2^n) : Fits k n :=
  ⟨k,1,one_ne_zero,by simp,by simpa using h,by simp; exact Nat.succ_le_iff.mpr (by positivity)⟩

lemma digits (k : ℕ) : Fits k (Nat.log 2 k + 1) :=
  nat (Nat.lt_pow_succ_log_self (by decide) _).le

lemma zero : Fits 0 n := by simpa using nat (Nat.zero_le (2^n))
lemma one : Fits 1 0 := by simpa using nat (show 1 ≤ 2^0 by decide)
lemma two : Fits 2 1 := by simpa using nat (show 2 ≤ 2^1 by decide)

lemma neg (h : Fits q n) : Fits (-q) n := by
  obtain ⟨a,b,hb,rfl,x,y⟩ := h
  exact ⟨-a,b,hb,by simp [neg_div],by simpa,y⟩

lemma inv (h : Fits q n) : Fits q⁻¹ n := by
  obtain ⟨a,b,hb,rfl,x,y⟩ := h
  by_cases ha : a = 0
  · simpa [ha] using (zero : Fits 0 n)
  exact ⟨b,a,ha,by rw [inv_div],y,x⟩

lemma mul (h : Fits q n) (g : Fits r m) : Fits (q*r) (n+m) := by
  obtain ⟨a,b,hb,rfl,x,y⟩ := h
  obtain ⟨c,d,hd,rfl,u,v⟩ := g
  refine ⟨a*c,b*d,mul_ne_zero hb hd,by push_cast; rw [div_mul_div_comm],?_,?_⟩
  · rw [Int.natAbs_mul,pow_add]; exact Nat.mul_le_mul x u
  · rw [Int.natAbs_mul,pow_add]; exact Nat.mul_le_mul y v

lemma div (h : Fits q n) (g : Fits r m) : Fits (q/r) (n+m) := by
  rw [div_eq_mul_inv]; exact h.mul g.inv

lemma add (h : Fits q n) (g : Fits r m) : Fits (q+r) (n+m+1) := by
  obtain ⟨a,b,hb,rfl,x,y⟩ := h
  obtain ⟨c,d,hd,rfl,u,v⟩ := g
  refine ⟨a*d+b*c,b*d,mul_ne_zero hb hd,?_,?_,?_⟩
  · push_cast; field_simp
  · refine (Int.natAbs_add_le ..).trans ?_
    rw [Int.natAbs_mul,Int.natAbs_mul,pow_succ,mul_two,pow_add]
    exact Nat.add_le_add (Nat.mul_le_mul x v) (Nat.mul_le_mul y u)
  · rw [Int.natAbs_mul,pow_succ,mul_two,pow_add]
    exact (Nat.mul_le_mul y v).trans (Nat.le_add_right ..)

lemma pow (h : Fits q n) (k : ℕ) : Fits (q^k) (n*k) := by
  induction k with
  | zero => simpa using one
  | succ k ih => rw [pow_succ,Nat.mul_succ]; exact ih.mul h

lemma sum {ι : Type} (s : Finset ι) (f : ι → ℚ) (h : ∀ i, Fits (f i) n) :
    Fits (∑ i ∈ s, f i) ((n+1)*s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,Nat.mul_succ]
    convert (h i).add ih using 1; omega

end Fits
end ThresholdCounting
