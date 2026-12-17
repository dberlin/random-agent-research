module
public import SieveMass
public import PrimeEnvelope
public import RandomPrograms

@[expose] public section
noncomputable section
namespace RandomizedDivisorBounds
open LeastPrimeBitBounds Finset GrowingBudget Real
open scoped Classical

variable {R m q : ℕ} {Q : Finset ℕ}

def forbidden (m : ℕ) : Finset (Input m) :=
  univ.filter fun x => ∃ d : ℕ, 2 ≤ d ∧ d ≤ 2^((m+1)/6) ∧ d ∣ value x

def coeff (Q : Finset ℕ) (q : ℕ) := (q:ℝ)/Q.card

def square (R : ℕ) := weight (support R) (fun _ => 1)

def signed (Q : Finset ℕ) (R n : ℕ) := -(test Q (coeff Q) n * square R n)

theorem test_centered (hp : ∀ p ∈ Q, Nat.Prime p) (hq : 0 < Q.card) (n : ℕ) :
    test Q (coeff Q) n = 1 - (∑ q ∈ Q, (q:ℝ) * hit q n) / Q.card := by
  have eq (q) (h : q ∈ Q) : coeff Q q * (1 / (q:ℝ) - hit q n) = (1-q*hit q n) / Q.card := by
    have := (hp q h).pos
    unfold coeff
    field_simp
  rw [test,sum_congr rfl eq,← sum_div,sum_sub_distrib,sub_div,sum_const,nsmul_eq_mul,mul_one,
    div_self (by positivity)]

theorem outside_forbidden (hQ : ∀ q ∈ Q, Nat.Prime q ∧ q ≤ 2^((m+1)/6))
    (hq : 0 < Q.card) (hr : R ≤ 2^((m+1)/6)) {x : Input m} (hx : x ∉ forbidden m) :
    signed Q R (value x) = - (normFactor R)^2 := by
  have e (p) (hp : Nat.Prime p) (hs : p ≤ 2^((m+1)/6)) : hit p (value x) = 0 :=
    ite_eq_right fun h => hx (mem_filter.mpr ⟨mem_univ _,p,hp.two_le,hs,h⟩)
  have ha (a) (h : a ∈ support R) : (∏ p ∈ a, basis p (value x)) = mass a := by
    apply prod_congr rfl
    intro p hp
    have hh := (support_spec h).1 p hp
    simp [basis,e p hh.1 (hh.2.trans hr)]
  rw [signed,test_centered (fun p hp => (hQ p hp).1) hq,sum_eq_zero
    (fun p hp => by rw [e p (hQ p hp).1 (hQ p hp).2,mul_zero]),zero_div,sub_zero,one_mul]
  simp only [square,weight,one_mul,sum_congr rfl ha,normFactor]

private def atom (q : ℕ) (a d : Finset ℕ) (x : ℕ) :=
  hit q x * ((∏ p ∈ a, basis p x) * ∏ p ∈ d, basis p x)

private theorem atom_error (hq : q.Prime) (L : ℕ) {a d : Finset ℕ}
    (ha : a ∈ support R) (hd : d ∈ support R) :
    (∑ x ∈ range L, atom q a d x) ≤ L * avg (q * periodOf (Nat.primesLE R)) (atom q a d) +
      2*q*(R:ℝ)^2 := by
  let U := Nat.primesLE R
  let V := a ∪ d
  have hu : ∀ p ∈ U, Nat.Prime p := fun p hp => Nat.prime_of_mem_primesLE hp
  have hv : V ⊆ U := by
    intro p hp
    rcases mem_union.mp hp with h|h
    · exact Nat.mem_primesLE.mpr ((support_spec ha).1 p h).symm
    · exact Nat.mem_primesLE.mpr ((support_spec hd).1 p h).symm
  have hv' (p) (hp : p ∈ V) := hu p (hv hp)
  have hper : Period (q * periodOf V) (atom q a d) := by
    intro x y e
    have he := e.of_dvd (dvd_mul_left (periodOf V) q)
    have eq (p) (hp : p ∈ V) := (period_basis p).mono (dvd_prod_of_mem id hp) he
    rw [atom,atom,period_hit q (e.of_dvd (dvd_mul_right q _)),
      prod_congr rfl (fun p h => eq p (mem_union_left d h)),
      prod_congr rfl (fun p h => eq p (mem_union_right a h))]
  have hbound (x : ℕ) : |atom q a d x| ≤ 1 := by
    have pert (b : Finset ℕ) (hb : b ⊆ V) : |∏ p ∈ b, basis p x| ≤ 1 := by
      rw [abs_prod]
      exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun p h => basis_bound (hv' p (hb h)) x
    rw [atom,abs_mul,abs_mul,abs_of_nonneg (hit_bounds q x).1]
    exact (mul_le_of_le_one_left (by positivity) (hit_bounds q x).2).trans
      ((mul_le_of_le_one_left (abs_nonneg _) (pert a subset_union_left)).trans (pert d subset_union_right))
  have hle : periodOf V ≤ R^2 := by
    have h : periodOf (a ∪ d) * periodOf (a ∩ d) = periodOf a * periodOf d :=
      prod_union_inter (f := id)
    have h' : 0 < periodOf (a ∩ d) := period_pos fun p hp => ((support_spec ha).1 p (mem_inter.mp hp).1).1
    rw [sq]
    exact (Nat.le_mul_of_pos_right _ h').trans (h.le.trans (Nat.mul_le_mul
      (support_spec ha).2 (support_spec hd).2))
  have h := interval_error (Nat.mul_pos hq.pos (period_pos hv')) (Nat.mul_pos hq.pos (period_pos hu))
    (Nat.mul_dvd_mul_left q (prod_dvd_prod_of_subset V U id hv)) hper hbound L
  have h' : (periodOf V:ℝ) ≤ (R:ℝ)^2 := by exact_mod_cast hle
  rw [Nat.cast_mul] at h
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans (h.trans (by
    rw [mul_one,← mul_assoc]; exact mul_le_mul_of_nonneg_left h' (by positivity))))

theorem weighted_multiples (hq : q.Prime) (hr : R < q) (L : ℕ) :
    (q:ℝ) * (∑ x ∈ range L, hit q x * square R x) ≤
      L * normFactor R + 2*(q:ℝ)^2*R^4 := by
  let U := Nat.primesLE R
  let N := q * periodOf U
  have hu : ∀ p ∈ U, Nat.Prime p := fun p hp => Nat.prime_of_mem_primesLE hp
  have sub (a) (ha : a ∈ support R) : a ⊆ U := fun p hp => Nat.mem_primesLE.mpr ((support_spec ha).1 p hp).symm
  have hcop := coprime_product hu hq (fun h => hr.not_ge (Nat.le_of_mem_primesLE h))
  have hex (x : ℕ) : hit q x * square R x = ∑ a ∈ support R, ∑ d ∈ support R, atom q a d x := by
    simp only [square,weight,one_mul,sq,sum_mul_sum]
    simp only [mul_sum,atom]
  have havg : avg N (fun x => hit q x * square R x) = 1/(q:ℝ)*normFactor R := by
    unfold N square
    rw [avg_mul hq.pos (period_pos hu) hcop (period_hit q) (period_weight U sub _),
      avg_hit hq.pos,avg_weight U hu _ sub]
    simp [normFactor]
  have h : (∑ x ∈ range L, hit q x * square R x) ≤
      L * (1/(q:ℝ)*normFactor R) + (support R).card * ((support R).card * (2*q*(R:ℝ)^2)) := by
    rw [← havg]
    simp_rw [hex]
    rw [sum_comm,avg_sum, mul_sum,← nsmul_eq_mul,← sum_const, ← sum_add_distrib]
    apply sum_le_sum
    intro a ha
    rw [sum_comm,avg_sum,mul_sum,← nsmul_eq_mul,← sum_const,← sum_add_distrib]
    exact sum_le_sum fun d hd => atom_error hq L ha hd
  refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg q)).trans ?_
  have hcard : ((support R).card:ℝ) ≤ R := by exact_mod_cast support_card R
  have hp := hq.pos
  rw [mul_add,show (q:ℝ) * (L * (1/(q:ℝ)*normFactor R)) = L * normFactor R by field_simp]
  apply add_le_add le_rfl
  calc
    _ ≤ (q:ℝ)*(R*(R*(2*q*(R:ℝ)^2))) := by gcongr
    _ = _ := by ring

theorem positive_mass (hQ : ∀ q ∈ Q, Nat.Prime q ∧ R < q ∧ 2*(q:ℝ)^2*R^4 ≤ (2:ℝ)^m)
    (hq : 0 < Q.card) (hr : 0 < R) :
    (∑ x : Input m, max (signed Q R (value x)) 0) ≤ 3*(2:ℝ)^m*normFactor R := by
  let L := 2*2^m
  have pos : ∀ n, 0 ≤ square R n := fun _ => sq_nonneg _
  have he (n : ℕ) : max (signed Q R n) 0 ≤
      (∑ q ∈ Q, (q:ℝ)*(hit q n * square R n)) / Q.card := by
    rw [signed,test_centered (fun q h => (hQ q h).1) hq]
    simp_rw [← mul_assoc,← sum_mul,← div_mul_eq_mul_div]
    apply max_le
    · linarith [pos n]
    · exact mul_nonneg (div_nonneg (sum_nonneg fun q _ => mul_nonneg (Nat.cast_nonneg _)
        (hit_bounds q n).1) (Nat.cast_nonneg _)) (pos n)
  have hv : Function.Injective (value (m:=m)) := fun x y e =>
    (digits m).symm.injective (Fin.ext (Nat.add_left_cancel e))
  have hsub : (univ : Finset (Input m)).image value ⊆ range L := by
    intro n hn
    obtain ⟨x,_,rfl⟩ := mem_image.mp hn
    rw [mem_range,value]; unfold L; have := ((digits m).symm x).isLt; omega
  calc
    _ = ∑ n ∈ (univ : Finset (Input m)).image value, max (signed Q R n) 0 := (sum_image hv.injOn).symm
    _ ≤ ∑ n ∈ range L, max (signed Q R n) 0 := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => le_max_right _ _
    _ ≤ ∑ n ∈ range L, (∑ q ∈ Q, (q:ℝ)*(hit q n * square R n)) / Q.card := sum_le_sum fun n _ => he n
    _ ≤ _ := by
      rw [← sum_div,sum_comm,div_le_iff₀ (by positivity),mul_comm _ (Q.card:ℝ),← nsmul_eq_mul,← sum_const]
      apply sum_le_sum
      intro q h
      rw [← mul_sum]
      obtain ⟨hp,hp',hb⟩ := hQ q h
      refine (weighted_multiples hp hp' L).trans ?_
      unfold L; push_cast
      linarith [mul_le_mul_of_nonneg_left (norm_one hr) (show (0:ℝ) ≤ 2^m by positivity)]

#print axioms positive_mass
#print axioms outside_forbidden
end RandomizedDivisorBounds
