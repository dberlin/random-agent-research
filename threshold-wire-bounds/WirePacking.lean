import WireInduction
import ProductPacking
import WirePrime

noncomputable section
namespace Wire
open ProductPacking Finset Real
open scoped Classical BigOperators
variable {I : Type} [Fintype I] {b : ℕ}

def bits (b n : ℕ) : Word b := fun i => n.testBit i
lemma bits_inj {p q : ℕ} (hp : p < 2^b) (hq : q < 2^b) (e : bits b p = bits b q) : p = q := by
  apply Nat.eq_of_testBit_eq; intro i; by_cases h : i < b
  · exact congrFun e ⟨i,h⟩
  have u : 2^b ≤ 2^i := Nat.pow_le_pow_right (by decide) (not_lt.mp h)
  rw [Nat.testBit_lt_two_pow (hp.trans_le u),Nat.testBit_lt_two_pow (hq.trans_le u)]

def primes (b : ℕ) := (Ico (2^(b-1)) (2^b)).filter Nat.Prime
def low (n m : ℕ) := univ.filter fun i : Fin n => i.val < m
lemma low_card {n m : ℕ} (h : m ≤ n) : (low n m).card = m := by
  have eq : low n m = univ.image (fun i : Fin m => (⟨i.val,i.isLt.trans_le h⟩ : Fin n)) := by
    ext i; simp [low]; exact ⟨fun hi => ⟨⟨i,hi⟩,rfl⟩,fun ⟨j,hj⟩ => by subst i; exact j.isLt⟩
  rw [eq,card_image_of_injective _ (by intro i j e; exact Fin.ext (congrArg (Fin.val (n:=n)) e)),card_univ,Fintype.card_fin]

def clean (b m k n : ℕ) := n ∉ deleted (2^(b-1)) b (2^m) k

def event (b m k : ℕ) (ρ : ℝ) (x : Word (2*b)) (w : Word b) : Prop :=
  ∃ p ∈ primes b, ∃ q ∈ primes b, clean b m k (p*q) ∧ bits (2*b) (p*q) = x ∧ dist (bits b p) w ≤ ρ*b

lemma prod_lt {p q : ℕ} (hp : p ∈ primes b) (hq : q ∈ primes b) : p*q < 2^(2*b) := by
  rw [two_mul,pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt (mem_Ico.mp (mem_filter.mp hp).1).2
    (mem_Ico.mp (mem_filter.mp hq).1).2

lemma dist_eq (p : ℕ) (v : ℕ → Bool) :
    distance b p.testBit v = dist (bits b p) (fun i => v i) := by
  unfold distance; rw [← Fin.sum_univ_eq_sum_range]; apply sum_congr rfl
  intro i _; unfold bits mismatch ind; split_ifs <;> grind

lemma dist_tri (x y z : Word b) : dist x z ≤ dist x y + dist y z := by
  unfold dist; rw [← sum_add_distrib]; apply sum_le_sum; intro i _; unfold ind; split_ifs <;> grind

lemma hit (T : Finset I) (x : Cube I) :
    (𝔼 y : Cube I, ind (∀ i ∈ T, y i = x i)) = 1 / 2^T.card := by
  let f := fun i a => if i ∈ T then ind (a = x i) else 1
  have eq (y : Cube I) : ind (∀ i ∈ T, y i = x i) = ∏ i, f i (y i) := by
    unfold f; rw [prod_ite_mem, univ_inter]
    by_cases h : ∀ i ∈ T, y i = x i
    · rw [ind,ite_eq_left h]; exact (prod_eq_one fun i hi => by simp [ind,h i hi]).symm
    rw [ind,ite_eq_right h]; push Not at h; obtain ⟨i,hi,hh⟩ := h
    exact (prod_eq_zero hi (by simp [ind,hh])).symm
  simp_rw [eq]; rw [Fintype.expect_eq_sum_div_card,← Fintype.prod_sum f]
  have e (i : I) : (∑ a, f i a) = (if i ∈ T then (1:ℝ)/2 else 1)*2 := by
    by_cases h : i ∈ T <;> cases a : x i <;> norm_num [Fintype.sum_bool, f,h,a,ind]
  simp_rw [e]; rw [prod_mul_distrib,prod_ite_mem,univ_inter,prod_const,prod_const,card_univ]
  simp [Cube,Fintype.card_fun,div_pow]

lemma same_interval {p q n m : ℕ} (hp : p < 2^n) (hq : q < 2^n)
    (h : ∀ i : Fin n, i ∉ low n m → bits n p i = bits n q i) : q-p < 2^m := by
  have e : p / 2^m = q / 2^m := by
    apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_div_two_pow,Nat.testBit_div_two_pow]
    by_cases hi : i+m < n
    · exact h ⟨_,hi⟩ (by simp [low])
    have u : 2^n ≤ 2^(i+m) := Nat.pow_le_pow_right (by decide) (not_lt.mp hi)
    rw [Nat.testBit_lt_two_pow (hp.trans_le u), Nat.testBit_lt_two_pow (hq.trans_le u)]
  have eq := Nat.mod_add_div q (2^m); rw [← e] at eq
  have := Nat.mod_lt q (Nat.two_pow_pos m); have := Nat.mod_add_div p (2^m); omega

def extend (c : Word b) (i : ℕ) := if h : i < b then c ⟨i,h⟩ else false

theorem product_packed {m k : ℕ} {ρ β D H : ℝ} (hb : 0 < b) (hρ : ρ+β ≤ 1/2)
    (hd : 0 ≤ D) (gap : 0 < D-2*(ρ+β)*(1-(ρ+β))) (hh : D ≤ H*(D-2*(ρ+β)*(1-(ρ+β))))
    (hk : D*b ≤ k+1) : Packed (low (2*b) m) (event b m k ρ) (β*b) H := by
  intro T ht z c
  let good := fun n => ∃ p ∈ primes b, ∃ q ∈ primes b, n = p*q ∧ clean b m k n ∧
      (∀ i ∉ T, bits (2*b) n i = z i) ∧ dist (bits b p) c ≤ (ρ+β)*b
  let U := (range (2^(2*b))).filter good
  have h (n : ℕ) (hn : n ∈ U) := (mem_filter.mp hn).2
  choose! p hp q hq he hc ho hv using h
  have e : 2^b = 2*2^(b-1) := by rw [mul_comm,← pow_succ,Nat.sub_add_cancel hb]
  have l := product_list (B:=2^(b-1)) (L:=2^m) (k:=k) U p q (extend c) (fun n hn => (he n hn).symm)
    (fun n hn => ⟨(mem_filter.mp (hp n hn)).2,mem_Ico.mp (mem_filter.mp (hp n hn)).1⟩)
    (fun n hn => by rw [← e]; exact mem_Ico.mp (mem_filter.mp (hq n hn)).1)
    (fun i hi j hj _ => same_interval (mem_range.mp (mem_filter.mp hi).1) (mem_range.mp (mem_filter.mp hj).1)
      (fun a ha => (ho i hi a (fun h => ha (ht h))).trans (ho j hj a (fun h => ha (ht h))).symm))
    hc hb hρ hd hk (fun n hn => by rw [dist_eq]; simpa [extend] using hv n hn)
  have uc := le_of_mul_le_mul_right (l.trans hh) gap
  have pt (x : Word (2*b)) : ind (∃ w, event b m k ρ (fill T z x) w ∧ dist w c ≤ β*b) ≤
      ∑ n ∈ U, ind (∀ i ∈ T, x i = bits (2*b) n i) := by
    have nn (n : ℕ) (_ : n ∈ U) := ind_nonneg (∀ i ∈ T, x i = bits (2*b) n i)
    unfold ind; split
    · rename_i h
      obtain ⟨w,⟨a,ha,d,hd',cl,eq,dh⟩,hw⟩ := h
      have hU : a*d ∈ U := mem_filter.mpr ⟨mem_range.mpr (prod_lt ha hd'),a,ha,d,hd',rfl,cl,
        (fun i hi => by rw [eq]; simp [fill,hi]), (dist_tri _ w _).trans (by linarith)⟩
      apply le_trans _ (single_le_sum nn hU)
      simp [ind,eq,fill]; split <;> grind
    · exact sum_nonneg nn
  have bound := expect_le_expect (s:=univ) fun x _ => pt x
  convert bound.trans ?_ using 1
  · congr 2; exact Subsingleton.elim _ _
  rw [expect_sum_comm]
  have he (n : ℕ) : (𝔼 x : Word (2*b), ind (∀ i ∈ T, x i = bits (2*b) n i)) = 1 / 2^T.card := by
    convert hit T (bits (2*b) n) using 2; congr 1; exact Subsingleton.elim _ _
  simp_rw [he,sum_const,nsmul_eq_mul]
  apply mul_le_mul uc _ (by positivity) ((Nat.cast_nonneg _).trans uc)
  rw [div_eq_mul_inv,one_mul,← inv_pow,show -(T.card:ℝ)/2 = T.card * (-(1:ℝ)/2) by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (-(1:ℝ)/2)]) _

#print axioms product_packed
end Wire
