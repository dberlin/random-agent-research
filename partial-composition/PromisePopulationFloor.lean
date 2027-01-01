module

public import PromisePopulationTail
public import PromisePopulationAccounting

@[expose] public section
noncomputable section
namespace PartialComposition.Population
open Finset PriceDensity Spectral BinExtraction
open scoped Classical
variable {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]
    {g : ∀ i, Promise (Cube (J i))} {r n D j h : ℕ}

def floorAt (g : ∀ i, Promise (Cube (J i))) (D j : ℕ) (c : I → Fin h) (K : Kernel J) :=
  ∀ p, Deg (blocks J).coord D p → (∀ x, |p x| ≤ 2) → ∀ z a b,
    (∀ e : rotations c, (j = 0 ∨ j = topBin D → e = 1) → ∀ x, complete g x (z ∘ e.val) → a ≤ sgn b * p x) →
    a - 2*toll (topBin D-j) ≤ sgn b * act K p z

lemma floor_cap {c : I → Fin h} {K : Kernel J} (s : floorAt g D j c K)
    {p : Blocks J → ℝ} {a : ℝ} (d : Deg (blocks J).coord D p) (b : ∀ x, |p x| ≤ a)
    (le : a ≤ 2) (z : Cube I) : |act K p z| ≤ a+2*toll (topBin D-j) := by
  have l := s p d (fun x => (b x).trans le) z (-a) true
    (fun _ _ x _ => by simpa [sgn] using (abs_le.mp (b x)).1)
  have u := s p d (fun x => (b x).trans le) z (-a) false
    (fun _ _ x _ => by simpa [sgn] using neg_le_neg (abs_le.mp (b x)).2)
  norm_num [sgn] at l u
  rw [abs_le]; constructor <;> linarith

lemma ordinary_floor {K : Kernel J} (s : Safe g D (topBin D-j) K) (c : I → Fin h) :
    floorAt g D j c K := by
  intro p hp cap z a b valid
  have v := s.floor p hp cap z a b (valid 1 (fun _ => rfl))
  linarith [show 0 ≤ toll (topBin D-j) by unfold toll; positivity]

lemma compare_depth (dp : 0 < D) (lt : j < topBin D) : topBin D-j ≤ depth D j := by
  have le : j ≤ Nat.log 2 D := Nat.le_of_lt_succ lt
  have growth (a : ℕ) : a+1 ≤ 2^a := by
    induction a with
    | zero => simp
    | succ a ih => rw [pow_succ]; omega
  have b := growth (Nat.log 2 D-j)
  rw [topBin,show Nat.log 2 D+1-j = Nat.log 2 D-j+1 by omega]
  refine b.trans ((Nat.le_div_iff_mul_le (by positivity : 0 < (2:ℕ)^j)).mpr ?_)
  rw [← pow_add,Nat.sub_add_cancel le]
  exact Nat.pow_log_le_self 2 dp.ne'

lemma floor_tail (P : System g (16384*2^j)) (c : I → Fin h) (dp : 0 < D) (lt : j < topBin D)
    (hj : 0 < j) (hn : 0 < n) (fit : 32*n ≤ 2^j) :
    ∃ K : Kernel J, floorAt g D j c K ∧ ∀ d p, Deg (blocks J).coord d p →
      Deg bit (min (depth D j) (max (threshold D h j) (d/n))) (act K p) := by
  have size : (depth D j+1)^h ≤ 2^(threshold D h j) := by
    apply (dimension_fit D h j lt.le).trans
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨K,small,cost⟩ := tail c P hn size (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ fit)
  refine ⟨K,?_,cost⟩
  intro p hp bound z a b valid
  have near (k : ℕ) (le : topBin D-j ≤ k) : toll k ≤ toll (topBin D-j) := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_succ le)
  have enough : topBin D-j ≤ threshold D h j :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have e := abs_le.mp ((small p bound z).trans (near _ enough))
  have hit (u : rotations c) : a - toll (topBin D-j) ≤ sgn b * slice P (depth D j) p (z ∘ u.val) := by
    have lo := avg_floor P p (z ∘ u.val) a (sgn b) (valid u (by intro e; omega))
    have sub := abs_le.mp ((deviation P (n:=2^j) (by positivity) le_rfl p hp bound (z ∘ u.val)).trans
      (near _ (compare_depth dp lt)))
    unfold depth
    cases b <;> norm_num [sgn] at lo ⊢ <;> linarith only [lo,sub]
  have avgHit : a - toll (topBin D-j) ≤ sgn b * rotate c (slice P (depth D j) p) z := by
    rw [rotate_apply,← mul_div_assoc,le_div_iff₀ (by positivity),mul_sum]
    simpa only [sum_const,card_univ,nsmul_eq_mul,mul_comm (a - _)] using
      (sum_le_sum (s:=univ) (fun u _ => hit u))
  cases b <;> norm_num [sgn] at avgHit ⊢ <;> linarith only [avgHit,e]

end PartialComposition.Population
