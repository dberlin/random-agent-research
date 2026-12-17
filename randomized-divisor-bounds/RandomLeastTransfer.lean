module
public import RandomLeastCharge

@[expose] public section
noncomputable section
namespace LeastPrimeBitBounds.SieveModel
open Real Finset GrowingBudget AdaptiveDivisorBounds RandomizedDivisorBounds
open scoped Classical
variable {m k h w T : ℕ} {Q U : Finset ℕ} {C : Type} [Fintype C] {ε : ℝ}

def side (m : ℕ) (a : Bool) := univ.filter fun x : Input m => Squarefree (number x) ∧ indicated x = a

lemma Band.mean_error (b : Band m k h Q U) (P : RandomBP m w C) {a : Bool}
    (hq : ∀ p ∈ Q, (p:ZMod 4) = residue a) (he : 0 ≤ ε) (hs : ∀ x ∈ side m a, P.prob T x ≤ ε) :
    (∑ c, P.law c * errorSum Q U h (P.code c) T) ≤ ε*(2^m*G U) := by
  unfold errorSum
  simp_rw [mul_sum,← mul_assoc]
  rw [sum_comm,mul_assoc ε]
  apply le_trans _ (mul_le_mul_of_nonneg_left b.total_error_weight he)
  rw [mul_sum]
  apply sum_le_sum;intro x _
  rw [← sum_mul]
  by_cases hx : Squarefree (number x) ∧ (number x).minFac ∈ Q
  · exact mul_le_mul_of_nonneg_right (hs x (mem_filter.mpr ⟨mem_univ _,hx.1,
      indicated_of_residue x _ (hq _ hx.2)⟩)) (errorWeight_nonneg _)
  · simp [errorWeight,hx]

lemma opposite_cover (P : BP m w) (M : Finset (Input m)) (T : ℕ) :
    M.card ≤ 2*(M ∩ P.accepted T).card ∨ M.card ≤ 2*(M ∩ (reverseOutput P).accepted T).card := by
  have sub : M ⊆ (M ∩ P.accepted T) ∪ (M ∩ (reverseOutput P).accepted T) := by
    intro x hx; simp only [mem_union,mem_inter,reverse_mem,hx,true_and,or_not]
  have := (card_le_card sub).trans (card_union_le _ _)
  omega

/-- For each seed one orientation covers half of the same rough set.
The two residue classes have different sieve normalizations, so cross-multiply
before averaging. No correctness is required on the rough set itself. -/
theorem two_class_error (P : RandomBP m w C) (a : Bool) (he : 0 ≤ ε)
    (hs : P.Separates T (side m a) (side m (!a)) ε)
    (bands : ∀ z, ∃ Q U, Band m k h Q U ∧ ∀ p ∈ Q, (p:ZMod 4) = residue z)
    (ht : T+2*m ≤ k*m) (hm : (k:ℝ)^2 ≤ m*(q k)^(4*k^2))
    (hw : log w * (k:ℝ)^2 ≤ m*(q k)^(4*k^2)/2^32) : 1/2^21 ≤ ε*k := by
  obtain ⟨Q,U,b,hq⟩ := bands (!a)
  obtain ⟨D,V,d,hd⟩ := bands a
  have gp : 0 < G U := zero_lt_one.trans_le (G_ge b.pu')
  have gp' : 0 < G V := zero_lt_one.trans_le (G_ge d.pu')
  have e := b.mean_error P hq he hs.2
  have e' := d.mean_error (T:=T) P.flip hd he (fun x hx => by rw [RandomBP.flip_prob];linarith [hs.1 x hx])
  have lower (c : C) : 2^m*G U*G V/2^20 ≤
      k*G V*errorSum Q U h (P.code c) T + k*G U*errorSum D V h (P.flip.code c) T := by
    rcases opposite_cover (P.code c) (marks m (1024*window m k h)) T with l|r
    · linarith only [mul_le_mul_of_nonneg_right (b.error_lower (P.code c) ht hm hw l) gp'.le,
        mul_nonneg (show 0 ≤ (k:ℝ)*G U by positivity) (error_nonneg (T:=T) (Q:=D) (U:=V) (h:=h) (P.flip.code c))]
    · linarith only [mul_le_mul_of_nonneg_right (d.error_lower (P.flip.code c) ht hm hw r) gp.le,
        mul_nonneg (show 0 ≤ (k:ℝ)*G V by positivity) (error_nonneg (T:=T) (Q:=Q) (U:=U) (h:=h) (P.code c))]
  have mean := sum_le_sum (s:=univ) fun c _ => mul_le_mul_of_nonneg_left (lower c) (P.nonneg c)
  rw [← sum_mul,P.total,one_mul] at mean
  simp only [mul_add,mul_left_comm (P.law _) (k*G V) _,mul_left_comm (P.law _) (k*G U) _,
    sum_add_distrib,← mul_sum] at mean
  change (∑ c, P.law c * errorSum D V h (P.flip.code c) T) ≤ ε*(2^m*G V) at e'
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^m*G U*G V)
  linarith only [mean,mul_le_mul_of_nonneg_left e (show 0 ≤ (k:ℝ)*G V by positivity),
    mul_le_mul_of_nonneg_left e' (show 0 ≤ (k:ℝ)*G U by positivity)]

#print axioms two_class_error
end LeastPrimeBitBounds.SieveModel
