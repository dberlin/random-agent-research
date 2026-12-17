module
public import NarrowSignal
public import NarrowScales
public import NarrowCover

@[expose] public section
noncomputable section
namespace LeastPrimeBitBounds.Narrow
open Finset Real Filter GrowingBudget AdaptiveDivisorBounds SieveModel
open scoped Classical
variable {m A k d w : ℕ} {X Q : Finset ℕ} {S : ℝ}

def Numerous (A m k : ℕ) (X : Finset ℕ) :=
  (2:ℝ)^(bits A m k)*(2:ℝ)^(-size A m k/4096) ≤ X.card

lemma Numerous.mass (hn : Numerous A m k X) (hd : dyadic (bits A m k) X) :
    (2:ℝ)^(-size A m k/4096) ≤ harmonic X := by
  have h (p) (hp : p ∈ X) : 1/(2:ℝ)^bits A m k ≤ 1/p :=
    one_div_le_one_div_of_le (by exact_mod_cast (hd p hp).1.pos) (by exact_mod_cast (hd p hp).2.2.le)
  apply le_trans _ (sum_le_sum h)
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),mul_comm]
  exact hn

lemma layer_data (hA : 100 ≤ A) (hk : 8 ≤ k) (hm : Large A m k) (hl : 10^20 ≤ log m)
    (dx : dyadic (bits A m k) X) (dq : dyadic (bits A m k) Q) (dj : Disjoint X Q)
    (nx : Numerous A m k X) (nq : Numerous A m k Q) :
    let L := primes (low A m k)
    Layers m (bits A m k) (low A m k) (depth A m k) X Q ((primes (bits A m k) \ (X ∪ Q)) \ L) L := by
  obtain ⟨he,_,hr,_⟩ := scale_bounds hA hk hm hl
  have h1 : 2 ≤ A*k^2 := by nlinarith
  exact ⟨hl,he,(Nat.mul_le_mul_right _ h1).trans (Nat.mul_div_le ..),Nat.mul_le_mul_right _ hA,
    hr.trans (Nat.div_le_self ..),dx,dq,dj,lt_of_lt_of_le (by positivity) (nx.mass dx),
    lt_of_lt_of_le (by positivity) (nq.mass dq),rfl,rfl⟩

lemma bits_eventual (A : ℕ) (hA : 100 ≤ A) (M : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ {k}, 8 ≤ k → Large A m k → M ≤ bits A m k := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop (max (M:ℝ) (10^20)))] with m hm k hk h
  change max (M:ℝ) (10^20) ≤ log m at hm
  have he := (scale_bounds hA hk h (le_of_max_le_right hm)).1
  apply le_trans _ (show low A m k ≤ bits A m k from Nat.div_le_self ..)
  exact_mod_cast (show (M:ℝ) ≤ low A m k by linarith [le_of_max_le_left hm,le_of_max_le_right hm])

lemma classes_dyadic (d : ℕ) (a : Bool) : dyadic d (classSet d a) := by
  intro p hp
  exact ⟨(mem_filter.mp hp).2.1,mem_Ioo.mp (mem_filter.mp hp).1⟩
lemma classes_disjoint (d : ℕ) : Disjoint (classSet d false) (classSet d true) := by
  apply disjoint_left.mpr;intro p hp hq
  exact (show residue false ≠ residue true by decide) ((mem_filter.mp hp).2.2.symm.trans (mem_filter.mp hq).2.2)

lemma class_size {c : ℝ} (a : Bool) (hA : 100 ≤ A) (hk : 8 ≤ k) (hm : Large A m k)
    (hl : 10^20 ≤ log m) (hx : c*2^(bits A m k)/bits A m k ≤ ((classSet (bits A m k) a).card:ℝ))
    (hs : 32*k*(2:ℝ)^m*(2:ℝ)^(-2*size A m k/4096) ≤ c*2^m*(2:ℝ)^(-size A m k/4096)/(m+3:ℝ)) :
    Numerous A m k (classSet (bits A m k) a) := by
  obtain ⟨he,_,hr,_⟩ := scale_bounds hA hk hm hl
  let d := bits A m k
  let t := (2:ℝ)^(-size A m k/4096)
  have tp : 0 < t := by unfold t;positivity
  have dp : 0 < d := lt_of_lt_of_le (show 0 < low A m k by exact_mod_cast
    (show (0:ℝ) < low A m k by linarith)) (Nat.div_le_self _ _)
  have dm : (d:ℝ) ≤ m := by
    exact_mod_cast (Nat.le_mul_of_pos_left d (show 0 < A by omega)).trans (hr.trans (Nat.div_le_self ..))
  have e : (2:ℝ)^(-2*size A m k/4096) = t*t := by
    unfold t;rw [← rpow_add (by norm_num)];congr 1;ring
  rw [e,le_div_iff₀ (by positivity)] at hs
  have hh : 32*k*t*((m:ℝ)+3) ≤ c := by
    apply le_of_mul_le_mul_right _ (show 0 < (2:ℝ)^m*t by positivity)
    linarith only [hs]
  have k1 : 1 ≤ 32*(k:ℝ) := by exact_mod_cast (show 1 ≤ 32*k by omega)
  have he' : t*(d:ℝ) ≤ c := by
    rw [mul_assoc] at hh
    exact (mul_le_mul (le_mul_of_one_le_left tp.le k1) (show (d:ℝ) ≤ m+3 by linarith) (by positivity) (by positivity)).trans (by linarith only [hh])
  apply le_trans _ hx
  rw [le_div_iff₀ (by positivity)]
  exact (show (2:ℝ)^d*t*d = t*d*2^d by ring).le.trans (mul_le_mul_of_nonneg_right he' (by positivity))

/-- The explicit lower bound obtained when the width budget in Theorem 2 fails. -/
lemma width_consequence (hk : 8 ≤ k) (hw : (w:ℝ) ≤ (2:ℝ)^S) (hs : 0 ≤ S)
    (hn : ¬(w:ℝ)^rounds A k ≤ (2:ℝ)^(size A m k/4096)) :
    (m:ℝ)*(rate A k)^(4*k^2)/(10^6*(k:ℝ)^2) ≤ S := by
  have kp : 0 < k := by omega
  have k1 : (8:ℝ) ≤ k := by exact_mod_cast hk
  have h := lt_of_not_ge hn
  have h' := h.trans_le (pow_le_pow_left₀ (by positivity) hw _)
  rw [← rpow_mul_natCast (by norm_num)] at h'
  have hu := lt_of_not_ge fun he => h'.not_ge (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) he)
  let u := (rate A k)^(2*k^2)
  have up : 0 < u := by unfold u rate;positivity
  have ul : u ≤ 1 := by
    apply pow_le_one₀ (by unfold rate;positivity)
    unfold rate;exact div_le_self zero_le_one (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by linarith)))
  have h1 : (rounds A k:ℝ)*u ≤ 101*(k:ℝ)^2 := by
    have e := Nat.ceil_lt_add_one (show 0 ≤ 100*(k:ℝ)^2/u by positivity)
    change (rounds A k:ℝ) < _ at e
    have e' := mul_lt_mul_of_pos_right e up
    rw [add_mul,div_mul_cancel₀ _ up.ne'] at e'
    nlinarith
  change m*u/2/4096 < S*(rounds A k:ℝ) at hu
  rw [div_le_iff₀ (by positivity),show 4*k^2 = 2*k^2*2 by ring,pow_mul]
  change (m:ℝ)*u^2 ≤ _
  linarith only [mul_lt_mul_of_pos_right hu up,mul_le_mul_of_nonneg_left h1 hs,mul_nonneg hs (sq_nonneg (k:ℝ))]

#print axioms width_consequence
end LeastPrimeBitBounds.Narrow
