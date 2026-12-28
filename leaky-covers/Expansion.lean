module

public import SignChoice
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace LeakyCovers.Promise
open Finset
open scoped Classical
noncomputable section

private theorem binom (n s : ℕ) : n.choose s * s^s ≤ (3*n)^s := by
  have f : (s:ℝ)^s / (s.factorial:ℝ) ≤ 3^s := by
    apply (Real.pow_div_factorial_le_exp s (Nat.cast_nonneg s) s).trans
    rw [← mul_one (s : ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  have g : (n.choose s:ℝ) * (s:ℝ)^s ≤ (3*(n:ℝ))^s := by
    apply (mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div s n) (by positivity : (0:ℝ) ≤ (s:ℝ)^s)).trans
    rw [div_mul_eq_mul_div,mul_div_assoc,mul_pow,mul_comm (3^s : ℝ)]
    exact mul_le_mul_of_nonneg_left f (by positivity)
  exact_mod_cast g

private theorem price {n s : ℕ} (hs : 0 < s) (small : 2^26*s ≤ n) :
    2^s * ((16*n).choose s * (n.choose (8*s) * (8*s)^(10*s))) ≤ n^(10*s) := by
  have le : 2 * (3*(16*n)) * (3*n)^8 * 8^2 * s ≤ n^10 := by
    calc
      _ = n^9 * (40310784*s) := by ring
      _ ≤ n^9 * n := Nat.mul_le_mul_left _ (by omega)
      _ = n^10 := by ring
  apply Nat.le_of_mul_le_mul_right _ (show 0 < s^s by positivity)
  calc
    _ = 2^s * (((16*n).choose s * s^s) * ((n.choose (8*s) * (8*s)^(8*s)) * (8*s)^(2*s))) := by
      rw [show 10*s = 8*s + 2*s by omega, pow_add]; ring
    _ ≤ 2^s * ((3*(16*n))^s * ((3*n)^(8*s) * (8*s)^(2*s))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (binom _ _) (Nat.mul_le_mul_right _ (binom _ _)))
    _ = (2 * (3*(16*n)) * (3*n)^8 * 8^2 * s)^s * s^s := by
      rw [pow_mul (3*n),pow_mul (8*s)]; simp only [mul_pow]; ring
    _ ≤ _ := by rw [pow_mul n]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left le s)

variable {n : ℕ}

/-- All choices outside S are free. Each pin inside S has its own independent address. -/
private def trapped (S : Finset (Gates n)) (T : Finset (Fin n)) : Finset (Wiring n) :=
  Fintype.piFinset fun i => if i ∈ S then Fintype.piFinset (fun _ : Pins => T) else univ

private theorem trapped_size (S : Finset (Gates n)) (T : Finset (Fin n)) :
    (trapped S T).card = T.card^(10*S.card) * (n^10)^(16*n-S.card) := by
  unfold trapped
  rw [Fintype.card_piFinset]
  have eq (i : Gates n) : (if i ∈ S then Fintype.piFinset (fun _ : Pins => T) else univ).card =
      (if i ∈ S then T.card^10 else 1) * (if i ∈ S then 1 else n^10) := by
    by_cases h : i ∈ S <;> simp [h,Fintype.card_piFinset,Pins]
  simp_rw [eq]
  rw [prod_mul_distrib,Fintype.prod_ite_mem,prod_const,pow_mul]
  have comp (i : Gates n) : (if i ∈ S then 1 else n^10) = if i ∈ Sᶜ then n^10 else 1 := by simp
  simp_rw [comp]
  rw [Fintype.prod_ite_mem,prod_const,card_compl,Fintype.card_fin]

private def badSize (n s : ℕ) : Finset (Wiring n) :=
  (powersetCard s univ).biUnion fun S => (powersetCard (8*s) univ).biUnion fun T => trapped S T

private theorem bad_bound {s : ℕ} (hs : 0 < s) (small : 2^26*s ≤ n) :
    2^s * (badSize n s).card ≤ Fintype.card (Wiring n) := by
  let U := (8*s)^(10*s) * (n^10)^(16*n-s)
  have upper : (badSize n s).card ≤ (16*n).choose s * (n.choose (8*s) * U) := by
    apply card_biUnion_le.trans
    apply (sum_le_sum (g := fun _ => n.choose (8*s) * U) ?_).trans
    · simp [Gates]
    intro S hS
    apply card_biUnion_le.trans
    apply (sum_le_sum (g := fun _ => U) ?_).trans
    · simp
    intro T hT
    rw [trapped_size,(mem_powersetCard.mp hS).2,(mem_powersetCard.mp hT).2]
  apply (Nat.mul_le_mul_left _ upper).trans
  unfold U
  have bound := Nat.mul_le_mul_right ((n^10)^(16*n-s)) (price hs small)
  simp only [← Nat.mul_assoc] at bound ⊢
  apply bound.trans_eq
  rw [pow_mul n,← pow_add,Nat.add_sub_of_le (by omega : s ≤ 16*n),Fintype.card_fun,
      Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]

private theorem geometric (f : ℕ → ℕ) (B k : ℕ) (h : ∀ j < k, 2^(j+1) * f j ≤ B) :
    2^k * (∑ j ∈ range k, f j) + B ≤ 2^k * B := by
  induction k with
  | zero => simp
  | succ k ih =>
    have prev := ih fun j hj => h j (by omega)
    have last := h k (by omega)
    rw [sum_range_succ,Nat.mul_add]
    rw [pow_succ] at last ⊢
    linarith

theorem expanding (hn : 0 < n) : ∃ a : Wiring n, Expands a (n / 2^26) := by
  let k := n / 2^26
  let bad := (range k).biUnion fun j => badSize n (j+1)
  have pos : 0 < Fintype.card (Wiring n) := by
    rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin]; positivity
  have total := geometric (fun j => (badSize n (j+1)).card) (Fintype.card (Wiring n)) k
    (fun j hj => bad_bound (by omega) (by unfold k at hj; omega))
  have less : bad.card < (univ : Finset (Wiring n)).card := by
    rw [card_univ]
    apply lt_of_le_of_lt card_biUnion_le
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2^k))
    exact lt_of_lt_of_le (Nat.lt_add_of_pos_right pos) total
  obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card less
  refine ⟨a,?_⟩
  intro S hS
  by_contra! fail
  have live : 0 < S.card := by omega
  obtain ⟨T,sub,_,sz⟩ := exists_subsuperset_card_eq (subset_univ _) fail.le
    (by rw [card_univ,Fintype.card_fin]; omega)
  apply ha
  apply mem_biUnion.mpr
  refine ⟨S.card-1,mem_range.mpr (by unfold k; omega),?_⟩
  rw [Nat.sub_add_cancel live]
  refine mem_biUnion.mpr ⟨S,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,mem_biUnion.mpr
    ⟨T,mem_powersetCard.mpr ⟨subset_univ _,sz⟩,Fintype.mem_piFinset.mpr ?_⟩⟩
  intro i
  split
  · rename_i hi
    exact Fintype.mem_piFinset.mpr fun j => sub (mem_biUnion.mpr ⟨i,hi,mem_image_of_mem _ (mem_univ j)⟩)
  · exact mem_univ _

private theorem tabulate {I : Type} [DecidableEq I] (f : Input I → Bool)
    (L : List I) (z : Input I) :
    ∃ t : Tree I Bool, ∀ y, (∀ i, i ∉ L → y i = z i) → t.run y = f y := by
  induction L generalizing z with
  | nil =>
    refine ⟨.leaf (f z),fun y agree => ?_⟩
    have eq : y = z := funext fun i => agree i (by simp)
    rw [eq,Tree.run]
  | cons i L ih =>
    obtain ⟨yes,hy⟩ := ih (Function.update z i true)
    obtain ⟨no,hn⟩ := ih (Function.update z i false)
    refine ⟨.query i yes no,fun y agree => ?_⟩
    have step : ∀ j, j ∉ L → y j = Function.update z i (y i) j := by
      intro j hj
      by_cases e : j = i
      · simp [e]
      · rw [Function.update_of_ne e,agree j (by simp [e,hj])]
    cases e : y i <;> rw [e] at step
    · simpa only [Tree.run,e,Bool.false_eq_true,↓reduceIte] using hn y step
    · simpa only [Tree.run,e,↓reduceIte] using hy y step

def decode (y : Input (Gates n)) : Bool :=
  decide (8*n < (univ.filter fun i => y i = true).card)

private theorem recovers (hn : 0 < n) (y : Input (Gates n)) (h : Bool)
    (good : 4 * (univ.filter fun i => y i ≠ h).card ≤ Fintype.card (Gates n)) :
    decode y = h := by
  have total := card_filter_add_card_filter_not (s := univ) (fun i => y i = true)
  rw [card_univ,Fintype.card_fin] at total
  rw [Fintype.card_fin] at good
  cases h <;> simp [decode] at good total ⊢ <;> omega

/-- The promise is the entire image of an unrestricted Boolean cube.
    Exact trees see the majority outputs, not the raw header and data. -/
theorem majority_obstruction (hn : 0 < n) :
    ∃ (a : Wiring n) (σ : Gates n → Signs) (w : Gates n × Bool → ℝ),
      (∀ p, 0 ≤ w p) ∧ (∑ p, w p) = 8/3 ∧
      (∀ h x, 1 ≤ ∑ p ∈ hits literal (output a σ h x) h, w p ∧
        ∀ d, d ≠ h → ∑ p ∈ hits literal (output a σ h x) d, w p ≤ 1/3) ∧
      (∀ h x, decode (output a σ h x) = h) ∧
      (∃ t : Tree (Gates n) Bool, Exact (output a σ) t) ∧
      Rich (output a σ) (n / 2^26) ∧
      ∀ t : Tree (Gates n) Bool, Exact (output a σ) t →
        (∀ h x, n / 2^26 < (asked t (output a σ h x)).card) ∧
        2^(n / 2^26 + 1) ≤ reached t {y | ∃ h x, output a σ h x = y} := by
  obtain ⟨a,ha⟩ := expanding hn
  obtain ⟨σ,good⟩ := accurate hn a
  obtain ⟨w,hw,total,hit⟩ := votes _ (by rw [Fintype.card_fin]; omega) good
  have rich := rich_output ha σ
  have dec h x := recovers hn (output a σ h x) h (good h x)
  obtain ⟨t,ht⟩ := tabulate (decode (n := n)) univ.toList (fun _ => false)
  refine ⟨a,σ,w,hw,total,hit,dec,⟨t,?_⟩,rich,lower rich⟩
  intro h x
  exact (ht _ (by simp)).trans (dec h x)

end
end LeakyCovers.Promise
