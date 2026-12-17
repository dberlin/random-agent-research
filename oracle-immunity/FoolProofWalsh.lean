module
public import FoolProofSwitch

@[expose] public section
noncomputable section
namespace Oracle.PH.Fool
open Finset
variable {n k q t : ℕ}

abbrev SetN (n : ℕ) := Finset (Fin n)

def sign (b : Bool) : ℚ := if b then -1 else 1

def χ (s : SetN n) (x : Cube n) := ∏ i ∈ s, sign (x i)

def coeff (f : Fn n) (s : SetN n) := avg (fun x => f x * χ s x)

def val (f : Test n) : Fn n := fun x => bit (f x)

def tail (k : ℕ) (f : Fn n) := ∑ s : SetN n, if k < s.card then coeff f s ^ 2 else 0

def On (s : SetN n) (h : Fn n) := ∀ x y, (∀ i ∈ s, x i = y i) → h x = h y

theorem chi_on (s : SetN n) : On s (χ s) := by
  intro x y h
  exact prod_congr rfl (fun i hi => congrArg sign (h i hi))

theorem chi_abs (s : SetN n) (x : Cube n) : |χ s x| = 1 := by
  induction s using Finset.induction_on with
  | empty => simp [χ]
  | @insert i s hi ih =>
    unfold χ at *
    rw [prod_insert hi,abs_mul,ih]; cases x i <;> simp [sign]

theorem flip_zero (s : SetN n) (g : Fn n) {i : Fin n} (hi : i ∈ s)
    (hg : ∀ x, g (Function.update x i (!(x i))) = g x) : coeff g s = 0 := by
  let swap := fun x : Cube n => Function.update x i (!(x i))
  have hinv : Function.Involutive swap := by intro x; simp [swap]
  have he (x : Cube n) : χ s (swap x) = - χ s x := by
    have hh : χ (s.erase i) (swap x) = χ (s.erase i) x :=
      chi_on _ _ _ (fun j hj => by simp [swap,(mem_erase.mp hj).1])
    unfold χ at *
    rw [← mul_prod_erase _ _ hi,← mul_prod_erase s (fun j => sign (x j)) hi,hh]
    simp only [swap,Function.update_self]
    cases x i <;> simp [sign]
  have eq := Equiv.sum_comp (show Equiv.Perm (Cube n) from ⟨swap,swap,hinv,hinv⟩) (fun x => g x * χ s x)
  change (∑ x, g (swap x) * χ s (swap x)) = _ at eq
  have hswap (x) : g (swap x) = g x := hg x
  simp only [hswap,he,mul_neg,sum_neg_distrib] at eq
  have hz : (∑ x, g x * χ s x) = 0 := by linarith
  simp [coeff,avg,hz]

theorem On.vanish {s : SetN n} {g : Fn n} (hg : On s g) {z : SetN n}
    (h : ¬ z ⊆ s) : coeff g z = 0 := by
  obtain ⟨i,hi,hni⟩ := not_subset.mp h
  exact flip_zero z g hi (fun x => hg _ x (fun j hj => by
    have hji : j ≠ i := by rintro rfl; contradiction
    simp [hji]))

theorem chi_coeff (s z : SetN n) : coeff (χ s) z = if s = z then 1 else 0 := by
  split
  · next e =>
    subst z
    have h (x : Cube n) : χ s x * χ s x = 1 := by
      rw [← sq,← sq_abs,chi_abs,one_pow]
    simp [coeff,h]
  · next e =>
    by_cases he : z ⊆ s
    · have hn : ¬ s ⊆ z := fun h => e (Subset.antisymm h he)
      unfold coeff
      simp_rw [mul_comm (χ s _)]
      exact (chi_on z).vanish hn
    exact (chi_on s).vanish he

theorem inversion (f : Fn n) (x : Cube n) : (∑ s, coeff f s * χ s x) = f x := by
  have kernel (y : Cube n) : (∑ s : SetN n, χ s y * χ s x) =
      if y = x then (Fintype.card (Cube n) : ℚ) else 0 := by
    simp only [χ,← prod_mul_distrib]
    rw [← powerset_univ,← prod_one_add]
    split
    · next h =>
      subst y
      have he (i : Fin n) : 1 + sign (x i)*sign (x i) = 2 := by cases x i <;> norm_num [sign]
      simp [he,Cube]
    · next h =>
      obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      apply prod_eq_zero (mem_univ i)
      cases h₁ : y i <;> cases h₂ : x i <;> rw [h₁,h₂] at hi <;> first | contradiction | norm_num [sign]
  unfold coeff avg
  simp only [div_mul_eq_mul_div,sum_mul,mul_assoc]
  rw [← sum_div,sum_comm]
  simp_rw [← mul_sum,kernel]
  simp

def synth (a : SetN n → ℚ) : Fn n := fun x => ∑ s, a s * χ s x

theorem synth_coeff (a : SetN n → ℚ) (z : SetN n) : coeff (synth a) z = a z := by
  unfold coeff synth
  simp only [sum_mul,mul_assoc]
  rw [avg_sum _ (fun s x => a s * (χ s x * χ z x))]
  simp_rw [avg_mul]
  change (∑ s, a s * coeff (χ s) z) = _
  simp [chi_coeff]

theorem parseval (f : Fn n) : avg (fun x => f x ^ 2) = ∑ s, coeff f s ^ 2 := by
  have he (x) : f x ^ 2 = ∑ s, coeff f s * (f x * χ s x) := by
    conv_lhs => rw [sq]; rhs; rw [← inversion f x]
    rw [mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  simp_rw [he]
  rw [avg_sum _ (fun s x => coeff f s * (f x * χ s x))]
  simp_rw [avg_mul]
  exact sum_congr rfl (fun _ _ => (sq _).symm)

theorem coeff_sub (f g : Fn n) (s : SetN n) :
    coeff (fun x => f x - g x) s = coeff f s - coeff g s := by
  simp only [coeff,sub_mul,avg_sub]

theorem Tree.high {f : Test n} (h : Tree t f) (s z : SetN n) (g : Fn n) (hg : On s g)
    (hz : t + s.card < z.card) : coeff (fun x => g x * val f x) z = 0 := by
  induction h generalizing s g with
  | const t b =>
    apply On.vanish (s := s)
    · intro x y e; simp only [val,hg x y e]
    · exact fun he => by have := card_le_card he; omega
  | @query t i f _ ih =>
    let w := fun (b : Bool) (x : Cube n) => if x i = b then g x else 0
    have hw (b) : On (insert i s) (w b) := by
      intro x y e
      simp only [w,e i (mem_insert_self ..),hg x y (fun j hj => e j (mem_insert_of_mem hj))]
    have hi (b) := ih b _ _ (hw b) (by have := card_insert_le i s; omega)
    have he : (fun x => g x * val (fun y => f (y i) y) x) =
        fun x => w false x * val (f false) x - -(w true x * val (f true) x) := by
      funext x
      cases e : x i <;> simp [val,w,e]
    rw [he,coeff_sub,hi]
    have hh := hi true
    simp only [coeff,avg,neg_mul,sum_neg_distrib,neg_div] at hh ⊢
    linarith

theorem Tree.tail_zero {f : Test n} (h : Tree t f) {k : ℕ} (ht : t ≤ k) :
    tail k (val f) = 0 := by
  apply sum_eq_zero
  intro z _
  split
  · next hz =>
    have hh := h.high ∅ z (fun _ => 1) (fun _ _ _ => rfl) (by simp; omega)
    simp only [one_mul] at hh
    simp [hh]
  · rfl

theorem tail_le_one (f : Test n) (k : ℕ) : tail k (val f) ≤ 1 := by
  refine le_trans (b := ∑ s, coeff (val f) s ^ 2) (sum_le_sum (fun s _ => ?_)) ?_
  · split; exact le_rfl; exact sq_nonneg _
  rw [← parseval]
  apply le_trans _ (avg_const (α := Cube n) 1).le
  apply avg_mono
  intro x
  cases e : f x <;> norm_num [val,bit,e]

#print axioms parseval
end Oracle.PH.Fool
