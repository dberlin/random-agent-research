module

public import PromiseSharpResidual

@[expose] public section
noncomputable section
namespace PartialComposition.Sharp
open Finset Unbounded.PromiseCode
open scoped Classical
variable {G : ℕ} (E : Concrete G) (P : Filter G) (t : Data G) (z : Index (100*G) → ℝ)

def aux (x : Letters G) (j : Index (100*G)) := E.frame.code x (none,j)

def guard (x : Letters G) := corr (word (aux E) x) z

def term (x : Letters G) := sgn (hidden E.target x) *
  ((guard E z x)^exponent G * (response E P t x)^4)

def output := (∑ x, term E P t z x)/2

def waste (x : Letters G) := if 4/5 < |guard E z x| then 0 else term E P t z x

lemma guard_unique (h : 0 < G) (zu : ∀ j, |z j| ≤ 1) {x y : Letters G}
    (a : 4/5 < |guard E z x|) (b : 4/5 < |guard E z y|) : x = y := by
  let : Nonempty (Index (100*G)) := ⟨⟨0,by positivity⟩⟩
  apply PromiseGuard.unique (aux E) z zu _ a b
  intro u v ne
  obtain ⟨i,diff⟩ := Function.ne_iff.mp ne
  have visible : ∃ r ∈ see (none : Class G), u r ≠ v r := ⟨i,by rw [all_seen]; simp,diff⟩
  exact (E.frame.cross none visible).trans (eps_tenth h)

lemma term_bound (zu : ∀ j, |z j| ≤ 1) (x) : |term E P t z x| ≤ (response E P t x)^4 := by
  let : Nonempty (Index (100*G)) := ⟨⟨0,by positivity⟩⟩
  rw [term,abs_mul,abs_sgn,one_mul,abs_mul,abs_pow,abs_of_nonneg (by positivity : 0 ≤ (response E P t x)^4)]
  exact mul_le_of_le_one_left (by positivity)
    (pow_le_one₀ (abs_nonneg _) (Unbounded.PromiseCode.range (c:=aux E) x zu))

lemma waste_bound (h : 0 < G) (unit : ∀ i j, |t i j| ≤ 1) (zu : ∀ j, |z j| ≤ 1) :
    |∑ x, waste E P t z x| ≤ 1/10 := by
  have p := scale_pos G
  apply (abs_sum_le_sum_abs ..).trans
  apply residual E P t h unit _ (fun _ => abs_nonneg _)
  · intro x
    unfold waste
    split
    · rw [abs_zero]; positivity
    exact term_bound E P t z zu x
  intro x
  unfold waste
  split
  · rw [abs_zero]; positivity
  rename_i small
  rw [term,abs_mul,abs_sgn,one_mul,abs_mul,abs_pow,abs_pow]
  exact (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (abs_nonneg _) (response_unit E P t unit x))).trans (decay (not_lt.mp small))

lemma split_peak (h : 0 < G) (zu : ∀ j, |z j| ≤ 1) (x) (a : 4/5 < |guard E z x|) :
    output E P t z = (term E P t z x + ∑ y, waste E P t z y)/2 := by
  unfold output
  have eq : (∑ y, (term E P t z y - waste E P t z y)) = term E P t z x := by
    rw [sum_eq_single x]
    · simp [waste,a]
    · intro y _ ne
      have no : ¬4/5 < |guard E z y| := fun b => ne (guard_unique E z h zu b a)
      simp [waste,no]
    simp
  rw [sum_sub_distrib] at eq
  rw [sub_eq_iff_eq_add.mp eq]

theorem selector_unit (h : 0 < G) (unit : ∀ i j, |t i j| ≤ 1) (zu : ∀ j, |z j| ≤ 1) :
    |output E P t z| ≤ 1 := by
  have w := waste_bound E P t z h unit zu
  by_cases yes : ∃ x, 4/5 < |guard E z x|
  · obtain ⟨x,a⟩ := yes
    have cap := (term_bound E P t z zu x).trans (show response E P t x ^ 4 ≤ 1 by
      exact (le_abs_self _).trans (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (response_unit E P t unit x)))
    rw [split_peak E P t z h zu x a,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [cap,w,abs_add_le (term E P t z x) (∑ y, waste E P t z y)]
  have e (x) : waste E P t z x = term E P t z x := ite_eq_right (not_exists.mp yes x)
  simp_rw [e] at w
  rw [output,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith

theorem selector_margin (h : 0 < G) (unit : ∀ i j, |t i j| ≤ 1) (x : Letters G)
    (hit : ∀ i : Fin G, 1/(2:ℝ)^i.val ≤ score E t x i) :
    1/3 ≤ sgn (hidden E.target x)*output E P t (word (aux E) x) := by
  let : Nonempty (Index (100*G)) := ⟨⟨0,by positivity⟩⟩
  have zu (j) : |word (aux E) x j| ≤ 1 := (abs_sgn _).le
  have g : guard E (word (aux E) x) x = 1 := diagonal (aux E) x
  have hi : 99/100 ≤ response E P t x := P.plateau _ (fun i => Unbounded.PromiseCode.range
    (c:=fun y j => E.frame.code y (some i,j)) x (unit i)) hit
  have lo := pow_le_pow_left₀ (by norm_num) hi 4
  have w := waste_bound E P t (word (aux E) x) h unit zu
  have u : |sgn (hidden E.target x)*(∑ y, waste E P t (word (aux E) x) y)| ≤ 1/10 := by
    rw [abs_mul,abs_sgn,one_mul]; exact w
  rw [split_peak E P t _ h zu x (by rw [g]; norm_num),term,g,one_pow,one_mul,← mul_div_assoc,
    mul_add,← mul_assoc,← sq,sgn_sq,one_mul]
  linarith only [lo,(abs_le.mp u).1]

end PartialComposition.Sharp
