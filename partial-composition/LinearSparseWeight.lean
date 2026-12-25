module
public import Amplify

@[expose] public section
namespace PartialComposition.Secret
open Finset
open scoped Classical
noncomputable section

variable {I J B R T A S W : Type} [Fintype I] [Fintype J] [Fintype B] [Fintype R]
  [Fintype T] [Fintype A] {k q r L D θ' : ℕ} {δ : ℝ}

/-- The large correction subsets cancel as functionals. Only in the other branch
is there a weight restriction on their supporting points. -/
theorem correction_support (μ u : R → Cube B → ℝ) (C : Finset R)
    (width : Fintype.card B ≤ k*q) (quarter : k ≤ 4*r)
    (baseWeight : ∀ i z, μ i z ≠ 0 → weight z ≤ k) (low : ∀ i, Vanishes (u i) r)
    (p : Cube (R × B) → ℝ) (hp : Deg (ordinary _).coord L p) :
    (4*L < C.card*k ∧ mean (chooseRows μ u C) (fun x => p (joint x)) = 0) ∨
    (C.card*k ≤ 4*L ∧ ∀ x : R → Cube B, (∏ i, chooseRows μ u C i (x i)) ≠ 0 →
      weight (joint x) ≤ k*Fintype.card R + 4*L*q) := by
  by_cases h : 4*L < C.card*k
  · have hc : C.card*k ≤ 4*(C.card*r) := by
      exact (Nat.mul_le_mul_left _ quarter).trans_eq (by ring)
    exact Or.inl ⟨h, cancels μ u C (by omega) low p hp⟩
  have paid := not_lt.mp h
  refine Or.inr ⟨paid, ?_⟩
  intro x hx
  calc
    weight (joint x) = ∑ i, weight (x i) := by
      unfold weight; rw [Fintype.sum_prod_type]; rfl
    _ ≤ ∑ i, (k + if i ∈ C then k*q else 0) := by
      apply sum_le_sum; intro i _
      by_cases hi : i ∈ C
      · rw [ite_eq_left hi]; apply le_add_left; apply le_trans _ width
        simpa [weight] using sum_le_card_nsmul univ
          (fun j => if x i j then (1:ℕ) else 0) 1 (by intros; split <;> omega)
      · rw [ite_eq_right hi, add_zero]; apply baseWeight i
        simpa [chooseRows, hi] using prod_ne_zero_iff.mp hx i (mem_univ _)
    _ = k*Fintype.card R + C.card*k*q := by
      rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter]
      simp only [sum_const, smul_eq_mul, card_univ]; ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right q paid) _

/-- Error for a fixed placement of labels. The unit bound is used only after
both the degree cancellation and the zero-density test. -/
theorem linear_sparse_error (μ u : R → Cube B → ℝ)
    (width : Fintype.card B ≤ k*q) (quarter : k ≤ 4*r)
    (pos : ∀ i z, 0 ≤ μ i z) (mass : ∀ i, ∑ z, μ i z = 1)
    (baseWeight : ∀ i z, μ i z ≠ 0 → weight z ≤ k) (low : ∀ i, Vanishes (u i) r)
    (hδ : 0 ≤ δ) (norm : ∀ i, ∑ z, |u i z| ≤ δ)
    (p : Cube (R × B) → ℝ) (hp : Deg (ordinary _).coord L p)
    (bound : ∀ z, weight z ≤ k*Fintype.card R + 4*L*q → |p z| ≤ 1) :
    |mean (fun i z => μ i z + u i z) (fun x => p (joint x)) -
      mean μ (fun x => p (joint x))| ≤ (1+δ)^Fintype.card R - 1 := by
  rw [expansion]; apply (abs_sum_le_sum_abs ..).trans
  have total : (1+δ)^Fintype.card R - 1 =
      ∑ C ∈ (univ : Finset R).powerset.erase ∅, ∏ _ ∈ C, δ := by
    rw [sum_erase_eq_sub (by simp), ← prod_one_add]; simp
  rw [total]; apply sum_le_sum; intro C _
  rcases correction_support μ u C width quarter baseWeight low p hp with ⟨_, kill⟩ | ⟨_, support⟩
  · rw [kill, abs_zero]; positivity
  let M := chooseRows μ u C
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ x : R → Cube B, ∏ i, |M i (x i)| := by
      apply sum_le_sum; intro x _; rw [abs_mul, ← abs_prod]
      by_cases hx : (∏ i, M i (x i)) = 0
      · change _ * |∏ i, M i (x i)| ≤ _; rw [hx, abs_zero, mul_zero]
      · exact mul_le_of_le_one_left (abs_nonneg _) (bound _ (support x hx))
    _ ≤ _ := by
      rw [← Fintype.prod_sum (fun i z => |M i z|), ← univ_inter C, ← prod_ite_mem]
      apply prod_le_prod₀ (fun i _ => by positivity); intro i _
      by_cases hi : i ∈ C
      · simpa only [M, chooseRows, ite_eq_left hi] using norm i
      · simp only [M, chooseRows, ite_eq_right hi, abs_of_nonneg (pos i _), mass, le_refl]

omit [Fintype I] in
/-- One digit (`Unit`) per slot: a permutation changes the labels but neither
its correction error nor the sparse budget. -/
theorem shuffled_sparse_error (w : Option I → Unit → S) (μ u : S → Cube B → ℝ)
    (width : Fintype.card B ≤ k*q) (quarter : k ≤ 4*r)
    (pos : ∀ s z, 0 ≤ μ s z) (mass : ∀ s, ∑ z, μ s z = 1)
    (baseWeight : ∀ s z, μ s z ≠ 0 → weight z ≤ k) (low : ∀ s, Vanishes (u s) r)
    (hδ : 0 ≤ δ) (norm : ∀ s, ∑ z, |u s z| ≤ δ)
    (p : Cube ((R × Unit) × B) → ℝ) (hp : Deg (ordinary _).coord L p)
    (bound : ∀ z, weight z ≤ k*Fintype.card R + 4*L*q → |p z| ≤ 1) (y : R → Option I) :
    |shuffled w (fun s z => μ s z + u s z) p y - shuffled w μ p y| ≤
      (1+δ)^Fintype.card R - 1 := by
  unfold shuffled; rw [← sum_sub_distrib]; apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _ : Equiv.Perm R, uni (Equiv.Perm R) * ((1+δ)^Fintype.card R - 1) := by
      apply sum_le_sum; intro σ _
      have hu : 0 ≤ uni (Equiv.Perm R) := by unfold uni; positivity
      rw [← mul_sub, abs_mul, abs_of_nonneg hu]; apply mul_le_mul_of_nonneg_left _ hu
      let s := fun i : R × Unit => w (y (σ i.1)) i.2
      have card : Fintype.card (R × Unit) = Fintype.card R := by simp
      simpa only [card] using linear_sparse_error (fun i => μ (s i)) (fun i => u (s i))
        width quarter (fun i => pos _) (fun i => mass _) (fun i => baseWeight _)
        (fun i => low _) hδ (fun i => norm _) p hp (by rw [card]; exact bound)
    _ = _ := by rw [← sum_mul, uniform, one_mul]

/-- The corrected shuffle is realized by a low-degree polynomial. Its error
against the actual base shuffle is controlled for every packing, and both the
unit bound and the signed legal margin transfer on the old sparse cube. -/
theorem Family.linear_corrected (F : Family I J W) [DecidableEq S]
    (decode : (T → A) → S) (w : Option I → Unit → S) (inj : Function.Injective w)
    (μ u : S → Cube (T × A) → ℝ) (pos : ∀ s z, 0 ≤ μ s z) (mass : ∀ s, ∑ z, μ s z = 1)
    (good : ∀ s z, μ s z ≠ 0 → ∃ a, decode a = s ∧ z = single a)
    (quarter : Fintype.card T ≤ 4*r) (low : ∀ s, Vanishes (u s) r)
    (hδ : 0 ≤ δ) (norm : ∀ s, ∑ z, |u s z| ≤ δ)
    (small : (1+δ)^Fintype.card R - 1 ≤ 1/32) (hD : 0 < D)
    (equal : ∀ s t f, Deg (ordinary _).coord D f →
      ∑ z, (μ s z + u s z)*f z = ∑ z, (μ t z + u t z)*f z)
    (p : Cube (Family.Bits R Unit T A) → ℝ) (hp : Deg (ordinary _).coord L p)
    (budget : Fintype.card T*Fintype.card R + 4*L*Fintype.card A ≤ θ')
    (bound : ∀ z, weight z ≤ θ' → |p z| ≤ 1)
    (legal : ∀ z, weight z ≤ θ' → ∀ b, (F.expand R decode w).Unique z b → 1/3 ≤ sgn b*p z) :
    ∃ P, Deg (ordinary I).coord (L/D) P ∧
      (∀ x y, Codes x y → P x = shuffled w (fun s z => μ s z + u s z) p y ∧
        |P x - shuffled w μ p y| ≤ (1+δ)^Fintype.card R - 1) ∧
      ∀ x, weight x ≤ Fintype.card R → Margin (F.Unique x) (1/32) (P x) := by
  have eq : @univ (Row T A) (inferInstance : Fintype (Row T A)) =
      @univ (Cube (T × A)) (by letI : DecidableEq (T × A) := Classical.typeDecidableEq _; infer_instance) := by
    ext; simp
  simp only [eq] at mass norm equal
  obtain ⟨P, deg, eval⟩ := shuffle_degree w (fun s z => μ s z + u s z) equal p hp hD
  have err := shuffled_sparse_error w μ u (Fintype.card_prod T A).le quarter pos mass
    (by intro s z h; obtain ⟨a, _, rfl⟩ := good s z h; exact (weight_one a).le)
    low hδ norm p hp (fun z h => bound z (h.trans budget))
  refine ⟨P, deg, fun x y c => ⟨eval x y c, by rw [eval x y c]; exact err y⟩, ?_⟩
  intro x hx
  obtain ⟨y, c⟩ := pack x hx
  rw [eval x y c]; apply perturb _ ((err y).trans small)
  rw [shuffled]; simp only [mul_comm (uni (Equiv.Perm R))]
  apply average_margin _ _ (fun _ => by unfold uni; positivity) uniform; intro σ _
  let s := fun i : R × Unit => w (y (σ i.1)) i.2
  let _ : Fintype (Row T A) := by letI : DecidableEq (T × A) := Classical.typeDecidableEq _; infer_instance
  apply product_margin (fun i => μ (s i)) _ (fun i => pos _) (fun i => mass _)
  intro z hz
  choose a ha he using fun i => good (s i) (z i) (hz i)
  rw [show z = (fun i => single (a i)) from funext he]
  have sz : weight (joint fun i => single (a i)) ≤ θ' := by
    unfold weight; rw [Fintype.sum_prod_type]
    change ∑ i, weight (single (a i)) ≤ θ'
    simp only [weight_one, sum_const, smul_eq_mul, card_univ, Fintype.card_prod,
      Fintype.card_unit, mul_one]
    rw [mul_comm (Fintype.card R)]
    exact (Nat.le_add_right _ _).trans budget
  refine ⟨by rw [add_zero]; exact bound _ sz, ?_⟩
  intro b hb; rw [sub_zero]
  exact legal _ sz b (F.expand_unique decode inj (c.permute σ) hb a ha)

/-- A bound on the single-slot discrepancy suffices: the extension preserves
zero moments below `r`, since all of those tests already have degree at most `D`. -/
theorem linear_corrections (μ : S → Cube B → ℝ) (target : Cube B → ℝ)
    (hr : r ≤ D) (hδ : 0 ≤ δ)
    (low : ∀ s, Vanishes (fun z => target z - μ s z) r)
    (gap : ∀ s f, Deg (ordinary B).coord D f → (∀ z, |f z| ≤ 1) →
      |∑ z, (target z - μ s z)*f z| ≤ δ) :
    ∃ u : S → Cube B → ℝ, (∀ s, Vanishes (u s) r) ∧ (∀ s, ∑ z, |u s z| ≤ δ) ∧
      ∀ s f, Deg (ordinary B).coord D f → ∑ z, (μ s z + u s z)*f z = ∑ z, target z*f z := by
  choose u norm eval using fun s => extend_small (space (ordinary B).coord D)
    (fun z => target z - μ s z) hδ (gap s)
  refine ⟨u, ?_, norm, ?_⟩
  · intro s n hn f hf
    exact (eval s f (hf.mono (hn.le.trans hr))).trans (low s n hn f hf)
  · intro s f hf
    have he := eval s f hf
    simp only [sub_mul, sum_sub_distrib] at he
    rw [show (∑ z, (μ s z + u s z)*f z) = ∑ z, μ s z*f z + ∑ z, u s z*f z by
      simp only [add_mul, sum_add_distrib], he, add_sub_cancel]

/-- One linear-hardness stage, with the paper's exact integer budget. The
remaining analytic input is the discrepancy of the *uncorrected* slot law. -/
theorem Family.linear_step (F : Family I J W) [DecidableEq S] [Nonempty T] {d : ℕ}
    (decode : (T → A) → S) (w : Option I → Unit → S) (inj : Function.Injective w)
    (old : F.Hard (Fintype.card R) d (1/3))
    (μ : S → Cube (T × A) → ℝ) (target : Cube (T × A) → ℝ)
    (pos : ∀ s z, 0 ≤ μ s z) (mass : ∀ s, ∑ z, μ s z = 1)
    (good : ∀ s z, μ s z ≠ 0 → ∃ a, decode a = s ∧ z = single a)
    (hk : 4 ∣ Fintype.card T) (hd : 3 ∣ D) (hr : Fintype.card T / 4 ≤ D)
    (low : ∀ s, Vanishes (fun z => target z - μ s z) (Fintype.card T / 4))
    (hδ : 0 ≤ δ) (small : (1+δ)^Fintype.card R - 1 ≤ 1/32)
    (gap : ∀ s f, Deg (ordinary (T × A)).coord D f → (∀ z, |f z| ≤ 1) →
      |∑ z, (target z - μ s z)*f z| ≤ δ)
    (budget : Fintype.card T*Fintype.card R + 4*(d*D/3)*Fintype.card A ≤ θ') :
    (F.expand R decode w).Hard θ' (d*D/3) (1/3) := by
  have eq : @univ (Row T A) (inferInstance : Fintype (Row T A)) =
      @univ (Cube (T × A)) (by letI : DecidableEq (T × A) := Classical.typeDecidableEq _; infer_instance) := by
    ext; simp
  simp only [eq] at gap
  obtain ⟨u, vanish, norm, eval⟩ := linear_corrections μ target hr hδ low gap
  have t := Nat.mul_div_cancel' hk
  have e := Nat.mul_div_cancel' hd
  have kpos := Fintype.card_pos (α := T)
  rw [Nat.mul_div_assoc d hd] at budget ⊢
  refine F.amplify_slots decode w inj old (by omega) (r := Fintype.card T/4) (by omega)
    μ u pos mass good vanish ?_ ?_ hδ (by simpa using small) ?_
  · simp only [eq]; exact norm
  · simp only [eq, e]
    exact fun s t f hf => (eval s f hf).trans (eval t f hf).symm
  · rw [Fintype.card_prod, Fintype.card_unit, mul_one, Fintype.card_prod,
      mul_comm (Fintype.card R)]
    apply le_trans _ budget; apply Nat.add_le_add_left
    let m := d*(D/3)
    let r := Fintype.card T/4
    calc
      m/r*(Fintype.card T*Fintype.card A) = 4*(m/r*r)*Fintype.card A := by
        rw [show Fintype.card T = 4*r from t.symm]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (Nat.div_mul_le_self m r))

#check linear_corrections
#print axioms linear_corrections
#check Family.linear_step
#print axioms Family.linear_step
#check correction_support
#print axioms correction_support
#check linear_sparse_error
#print axioms linear_sparse_error
#check shuffled_sparse_error
#print axioms shuffled_sparse_error
#check Family.linear_corrected
#print axioms Family.linear_corrected
end
end PartialComposition.Secret
