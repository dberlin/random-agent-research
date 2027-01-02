module

public import ChartOrbit

@[expose] public section

namespace SphericalCovering.ChartGaussian.Inversion

open Module Finset MeasureTheory Equiv
open scoped Classical

noncomputable section

variable {ι : Type} [Fintype ι] {k n : ℕ}

/-- A partition is its equality relation; the order goes from finer to coarser. -/
scoped instance partitionFintype : Fintype (Setoid ι) :=
  Fintype.ofInjective (fun p : Setoid ι => fun i j => decide (p i j)) (by
    intro p q h
    exact Setoid.ext fun i j => by simpa using congrFun (congrFun h i) j)

private theorem signed_stabilizer {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
    (f : α → β) :
    (∑ σ : Perm α, if ∀ a, f (σ a) = f a then (Perm.sign σ : ℤ) else 0) =
      if Function.Injective f then 1 else 0 := by
  by_cases hf : Function.Injective f
  · have he (σ : Perm α) : (∀ a, f (σ a) = f a) ↔ σ = 1 :=
      ⟨fun h => Equiv.ext fun i => hf (h i), by rintro rfl; exact fun _ => rfl⟩
    simp [he, hf]
  rw [ite_eq_right hf]
  unfold Function.Injective at hf
  push Not at hf
  obtain ⟨a, b, hab, hne⟩ := hf
  let g := fun σ : Perm α => if ∀ i, f (σ i) = f i then (Perm.sign σ : ℤ) else 0
  have hs (x : α) : f (swap a b x) = f x := by
    by_cases h : x = a
    · simp [h, hab]
    by_cases h' : x = b
    · simp [h', hab]
    rw [swap_apply_of_ne_of_ne h h']
  have neg (σ : Perm α) : g (Equiv.mulLeft (swap a b) σ) = -g σ := by
    change g (swap a b * σ) = _
    simp [g, Perm.mul_apply, hs, Perm.sign_swap hne]
    split <;> simp
  have H := Equiv.sum_comp (Equiv.mulLeft (swap a b)) g
  simp only [neg, sum_neg_distrib] at H
  change (∑ σ, g σ) = 0
  omega

/-- Merge the blocks of `π` along the cycles of `σ`. -/
def merge (π : Setoid ι) (σ : Perm (Quotient π)) : Setoid ι :=
  sInf {τ | π ≤ τ ∧ ∀ q, τ (σ q).out q.out}

omit [Fintype ι] in
theorem merge_le_iff {π τ : Setoid ι} {σ : Perm (Quotient π)} :
    merge π σ ≤ τ ↔ π ≤ τ ∧ ∀ q, τ (σ q).out q.out := by
  constructor
  · intro h
    refine ⟨le_trans ?_ h, fun q => Setoid.le_def.mp h (Setoid.sInf_iff.mpr ?_)⟩
    · exact Setoid.le_def.mpr fun {_ _} he => Setoid.sInf_iff.mpr fun _ ht =>
        Setoid.le_def.mp ht.1 he
    · exact fun _ ht => ht.2 q
  · exact fun h => sInf_le h

/-- Signed cycle count of permutations on the finer blocks inducing exactly `τ`. -/
def mobius (π τ : Setoid ι) : ℤ :=
  ∑ σ : Perm (Quotient π), if merge π σ = τ then (Perm.sign σ : ℤ) else 0

theorem mobius_zero {π τ : Setoid ι} (h : ¬π ≤ τ) : mobius π τ = 0 := by
  refine sum_eq_zero fun σ _ => ite_eq_right ?_
  exact fun e => h (merge_le_iff.mp e.le).1

/-- The zeta sum is the signed stabilizer of the map between the two sets of blocks.
A transposition cancels it whenever that map identifies two blocks. -/
theorem mobius_sum (π θ : Setoid ι) :
    (∑ τ : Setoid ι, if τ ≤ θ then mobius π τ else 0) = if π = θ then 1 else 0 := by
  have expand (τ : Setoid ι) : (if τ ≤ θ then mobius π τ else 0) =
      ∑ σ : Perm (Quotient π), if merge π σ = τ then
        (if merge π σ ≤ θ then (Perm.sign σ : ℤ) else 0) else 0 := by
    unfold mobius
    by_cases h : τ ≤ θ
    · rw [ite_eq_left h]
      refine sum_congr rfl fun σ _ => ?_
      by_cases e : merge π σ = τ <;> simp [e, h]
    · rw [ite_eq_right h]
      symm
      refine sum_eq_zero fun σ _ => ?_
      by_cases e : merge π σ = τ <;> simp [e, h]
  simp only [expand]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ite_true, merge_le_iff]
  by_cases h : π ≤ θ
  · let f := fun q : Quotient π => Quotient.mk θ q.out
    have hinj : Function.Injective f ↔ π = θ := by
      constructor
      · intro hf
        refine le_antisymm h (Setoid.le_def.mpr fun {i j} hij => ?_)
        apply Quotient.exact (s := π)
        apply hf
        apply Quotient.sound
        exact θ.trans (Setoid.le_def.mp h (Quotient.mk_out i))
          (θ.trans hij (θ.symm (Setoid.le_def.mp h (Quotient.mk_out j))))
      · rintro rfl
        intro a b he
        simpa only [f, Quotient.out_eq] using he
    have he (a b : Quotient π) : θ a.out b.out ↔ f a = f b :=
      ⟨fun e => Quotient.sound e, fun e => Quotient.exact e⟩
    simpa only [h, true_and, he, hinj] using (signed_stabilizer f)
  · have hn : π ≠ θ := fun e => h e.le
    simp [h, hn]

/-- The coefficient before the common `2⁻ᵏ` factor, with integer Möbius weights. -/
def gamma (m : Setoid ι → ℝ) (τ : Setoid ι) : ℝ := ∑ π, m π * (mobius π τ : ℝ)

theorem gamma_eq (m : Setoid ι → ℝ) (τ : Setoid ι) :
    gamma m τ = ∑ π : Setoid ι with π ≤ τ, m π * (mobius π τ : ℝ) := by
  rw [sum_filter]
  refine sum_congr rfl fun π _ => ?_
  by_cases h : π ≤ τ
  · simp [h]
  · simp [h, mobius_zero h]

theorem gamma_sum (m : Setoid ι → ℝ) (θ : Setoid ι) :
    (∑ τ : Setoid ι, if τ ≤ θ then gamma m τ else 0) = m θ := by
  have he (τ : Setoid ι) : (if τ ≤ θ then gamma m τ else 0) =
      ∑ π, m π * (if τ ≤ θ then (mobius π τ : ℝ) else 0) := by
    by_cases h : τ ≤ θ <;> simp [h, gamma]
  have hz (π : Setoid ι) : (∑ τ, if τ ≤ θ then (mobius π τ : ℝ) else 0) =
      if π = θ then 1 else 0 := by exact_mod_cast mobius_sum π θ
  simp only [he]
  rw [sum_comm]
  simp only [← mul_sum, hz]
  simp

abbrev Slot (k : ℕ) := Fin k × Bool
abbrev Label (k n : ℕ) := Slot k → Fin n

def weight (A : Fin n → Fin n → ℝ) (a : Label k n) :=
  ∏ i, A (a (i, false)) (a (i, true))

def monomial (a : Label k n) (x : Fin n → ℝ) :=
  ∏ i, x (a (i, false)) * x (a (i, true))

/-- Each block has one label. Distinct blocks may carry equal labels. -/
def graph (A : Fin n → Fin n → ℝ) (τ : Setoid (Slot k)) : ℝ :=
  ∑ c : Quotient τ → Fin n, weight A (fun t => c (Quotient.mk τ t))

theorem graph_eq (A : Fin n → Fin n → ℝ) (τ : Setoid (Slot k)) :
    graph A τ = ∑ a : Label k n, if τ ≤ Setoid.ker a then weight A a else 0 := by
  rw [← sum_filter]
  refine sum_bij (fun c _ t => c (Quotient.mk τ t)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro c _
    exact mem_filter.mpr ⟨mem_univ _, Setoid.le_def.mpr fun {_ _} h =>
      congrArg c (Quotient.sound h)⟩
  · intro c _ d _ he
    funext q
    simpa only [Quotient.out_eq] using congrFun he q.out
  · intro a ha
    have h := (mem_filter.mp ha).2
    exact ⟨fun q => a q.out, mem_univ _, funext fun t => Setoid.le_def.mp h (Quotient.mk_out t)⟩

theorem graph_loop {A : Fin n → Fin n → ℝ} (hd : ∀ i, A i i = 0)
    {τ : Setoid (Slot k)} (i : Fin k) (hi : τ (i, false) (i, true)) : graph A τ = 0 := by
  refine sum_eq_zero fun c _ => prod_eq_zero (mem_univ i) ?_
  change A (c (Quotient.mk τ (i, false))) (c (Quotient.mk τ (i, true))) = 0
  rw [Quotient.sound hi, hd]

private def splitPair {α : Type} (p q : α) (hne : p ≠ q) :
    (α → Fin n) ≃ (({r : α // r ≠ p ∧ r ≠ q} → Fin n) × (Fin n × Fin n)) where
  toFun a := (fun r => a r, a p, a q)
  invFun v r := if hp : r = p then v.2.1 else if hq : r = q then v.2.2 else v.1 ⟨r, hp, hq⟩
  left_inv a := by
    funext r
    by_cases hp : r = p
    · simp [hp]
    by_cases hq : r = q <;> simp [hp, hq, hne.symm]
  right_inv v := by
    rcases v with ⟨c, a, b⟩
    simp [hne.symm, funext_iff]
    intro r hp hq
    simp [hp, hq]

theorem graph_isolated {A : Fin n → Fin n → ℝ} (hz : (∑ i, ∑ j, A i j) = 0)
    {τ : Setoid (Slot k)} (i : Fin k) (hne : ¬ τ (i, false) (i, true))
    (hi : ∀ j, j ≠ i → ∀ s t, ¬ τ (j, s) (i, t)) : graph A τ = 0 := by
  let p := Quotient.mk τ (i, false)
  let q := Quotient.mk τ (i, true)
  have hpq : p ≠ q := fun h => hne (Quotient.exact h)
  let e := splitPair (n := n) p q hpq
  unfold graph
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  refine sum_eq_zero fun c _ => ?_
  let a := fun (v : Fin n × Fin n) (j : Fin k) (s : Bool) =>
    e.symm (c, v) (Quotient.mk τ (j, s))
  have rest (v w : Fin n × Fin n) (j : Fin k) (hj : j ≠ i) (s : Bool) :
      a v j s = a w j s := by
    have hp : Quotient.mk τ (j, s) ≠ p := fun h => hi j hj s false (Quotient.exact h)
    have hq : Quotient.mk τ (j, s) ≠ q := fun h => hi j hj s true (Quotient.exact h)
    simp [a, e, splitPair, hp, hq]
  by_cases hn : Nonempty (Fin n)
  · obtain ⟨z⟩ := hn
    let C := ∏ j ∈ univ.erase i, A (a (z, z) j false) (a (z, z) j true)
    have he (v : Fin n × Fin n) :
        weight A (fun t => e.symm (c, v) (Quotient.mk τ t)) = A v.1 v.2 * C := by
      change (∏ j, A (a v j false) (a v j true)) = _
      rw [← mul_prod_erase _ _ (mem_univ i)]
      congr 1
      · change A (e.symm (c, v) p) (e.symm (c, v) q) = _
        simp [e, splitPair, hpq.symm]
      · exact prod_congr rfl fun j hj => by rw [rest v (z, z) j (mem_erase.mp hj).1,
          rest v (z, z) j (mem_erase.mp hj).1]
    simp only [he, ← sum_mul, Fintype.sum_prod_type, hz, zero_mul]
  · have := not_nonempty_iff.mp hn
    simp

theorem monomial_eq {M : Law n} (hM : SymmetricLaw M) {a b : Label k n}
    (hab : Setoid.ker a = Setoid.ker b) : M (monomial a) = M (monomial b) := by
  let π := Setoid.ker a
  have ha : Function.Injective (fun q : Quotient π => a q.out) := by
    intro i j h
    simpa only [Quotient.out_eq] using (Quotient.sound (s := π) h)
  have hb : Function.Injective (fun q : Quotient π => b q.out) := by
    intro i j h
    apply ha
    exact Setoid.le_def.mp hab.ge (show Setoid.ker b i.out j.out from h)
  obtain ⟨σ, hs⟩ := Perm.exists_extending_pair _ _ ha hb
  have he (t : Slot k) : σ (a t) = b t := by
    have e : a (Quotient.mk π t).out = a t := Quotient.mk_out t
    have e' : b (Quotient.mk π t).out = b t := Setoid.le_def.mp hab.le (Quotient.mk_out t)
    simpa only [e, e'] using hs (Quotient.mk π t)
  rw [← hM σ (monomial a)]
  simp only [monomial, he]
  rfl

/-- The value of a moment on an equality partition, extended by zero on unrealizable types. -/
def blockMoment (M : Law n) (π : Setoid (Slot k)) : ℝ :=
  if h : ∃ a : Label k n, Setoid.ker a = π then M (monomial h.choose) else 0

theorem blockMoment_ker {M : Law n} (hM : SymmetricLaw M) (a : Label k n) :
    blockMoment M (Setoid.ker a) = M (monomial a) := by
  have h : ∃ b : Label k n, Setoid.ker b = Setoid.ker a := ⟨a, rfl⟩
  rw [blockMoment, dite_eq_left h]
  exact monomial_eq hM h.choose_spec

def blockSize (π : Setoid (Slot k)) (q : Quotient π) :=
  (univ.filter fun t => Quotient.mk π t = q).card

/-- On a realizable partition, any injection of its blocks computes the moment
with exponents given by the block sizes. -/
theorem blockMoment_eq {M : Law n} (hM : SymmetricLaw M) (π : Setoid (Slot k))
    (c : Quotient π ↪ Fin n) :
    blockMoment M π = M (fun x => ∏ q, x (c q) ^ blockSize π q) := by
  let a : Label k n := fun t => c (Quotient.mk π t)
  have ha : Setoid.ker a = π := by
    refine Setoid.ext fun i j => ?_
    rw [Setoid.ker_def]
    exact ⟨fun e => Quotient.exact (c.injective e), fun e => congrArg c (Quotient.sound e)⟩
  have he := blockMoment_ker hM a
  rw [ha] at he
  rw [he]
  congr 1; funext x
  have hp := prod_fiberwise' univ (Quotient.mk π) (fun q => x (c q))
  rw [Fintype.prod_prod_type] at hp
  simpa [monomial, a, blockSize, Fintype.prod_bool, mul_comm] using hp.symm

theorem graph_expansion {M : Law n} (hM : SymmetricLaw M) (A : Fin n → Fin n → ℝ) (k : ℕ) :
    (∑ a : Label k n, weight A a * M (monomial a)) =
      ∑ τ : Setoid (Slot k), gamma (blockMoment M) τ * graph A τ := by
  simp only [graph_eq, mul_sum, mul_ite, mul_zero]
  rw [sum_comm (s := (univ : Finset (Setoid (Slot k))))]
  refine sum_congr rfl fun a _ => ?_
  rw [← blockMoment_ker hM a, ← gamma_sum (blockMoment M) (Setoid.ker a), mul_comm, sum_mul]
  simp only [ite_mul, zero_mul]

private def pairs : Label k n ≃ (Fin k → Fin n × Fin n) where
  toFun a i := (a (i, false), a (i, true))
  invFun f t := if t.2 then (f t.1).2 else (f t.1).1
  left_inv a := by funext ⟨i, b⟩; cases b <;> rfl
  right_inv f := by funext i; rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (b : Basis (Fin n) ℝ E) {u : ℝ}

theorem V_pow (u : ℝ) (k : ℕ) (x : Fin n → ℝ) :
    V b u x ^ k = (∑ a : Label k n, weight (Z b u) a * monomial a x) / 2 ^ k := by
  let F := fun p : Fin n × Fin n => Z b u p.1 p.2 * (x p.1 * x p.2)
  have e : V b u x = (∑ p, F p) / 2 := by
    rw [Fintype.sum_prod_type]
    simp only [F, V, Z, div_mul_eq_mul_div, ← sum_div]
    ring
  rw [e, div_pow]
  have hp : (∑ p, F p) ^ k = ∏ _ : Fin k, ∑ p, F p := by simp
  rw [hp, Fintype.prod_sum (κ := fun _ : Fin k => Fin n × Fin n) (fun _ p => F p)]
  congr 1
  symm
  exact Fintype.sum_equiv pairs _ _ fun a => by
    simp only [F, pairs, Equiv.coe_fn_mk, prod_mul_distrib, weight, monomial]

theorem weighted_moment_expansion {μ : Measure (Fin n → ℝ)} {d : (Fin n → ℝ) → ℝ}
    (hs : SymmetricLaw (weightedLaw μ d)) (u : ℝ) (k : ℕ)
    (hi : ∀ a : Label k n, Integrable (fun x => monomial a x * d x) μ) :
    weightedLaw μ d (fun x => V b u x ^ k) =
      (∑ τ : Setoid (Slot k), gamma (blockMoment (weightedLaw μ d)) τ * graph (Z b u) τ) /
        2 ^ k := by
  rw [← graph_expansion hs]
  have he (x : Fin n → ℝ) : V b u x ^ k * d x =
      (∑ a : Label k n, weight (Z b u) a * (monomial a x * d x)) / 2 ^ k := by
    rw [V_pow, div_mul_eq_mul_div, sum_mul]
    simp only [mul_assoc]
  unfold weightedLaw
  simp_rw [he]
  rw [integral_div, integral_finsetSum _ (fun a _ => (hi a).const_mul _)]
  simp only [integral_const_mul, ← mul_div_assoc, ← sum_div]
  ring

theorem monomial_integrable (hn : 1 < n) (hu : 1 ≤ u) (hun : u < n) (a : Label k n) :
    Integrable (fun x => monomial a x * density (regularForm n u) x) := by
  obtain ⟨c, hc, hQ⟩ := regular_coercive hn hu hun
  let S := fun x : Fin n → ℝ => ∑ t, x t ^ 2
  have hS (x : Fin n → ℝ) : 0 ≤ S x := sum_nonneg fun _ _ => sq_nonneg _
  have h := power_integrable (by unfold regularForm; fun_prop) hc hQ (f := S)
    (by unfold S; fun_prop) zero_le_one (fun x => by rw [abs_of_nonneg (hS x), one_mul]) k
  refine h.mono' (Continuous.aestronglyMeasurable (by unfold monomial density regularForm; fun_prop))
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < density (regularForm n u) x from Real.exp_pos _)]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [monomial, abs_prod]
  calc
    _ ≤ ∏ _ : Fin k, S x := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ =>
        pair_bound (a (i, false)) (a (i, true)) x
    _ = _ := by simp

/-- Partition expansion for the actual normalized Gaussian moments, in every degree. -/
theorem moment_expansion (hn : 1 < n) (hu : 1 ≤ u) (hun : u < n)
    {s : Set (Fin n → ℝ)}
    (hs : ∀ (σ : Perm (Fin n)) (x : Fin n → ℝ), (fun i => x (σ i)) ∈ s ↔ x ∈ s)
    (k : ℕ) :
    moment b u s k =
      (∑ τ : Setoid (Slot k), gamma (blockMoment (mean u s)) τ * graph (Z b u) τ) / 2 ^ k :=
  weighted_moment_expansion b (μ := volume.restrict s) (d := density (regularForm n u))
    (symmetric_mean hs) u k (fun a => (monomial_integrable hn hu hun a).integrableOn)

theorem positive_moment_expansion (hn : 1 < n) (hu : 1 ≤ u) (hun : u < n) (k : ℕ) :
    moment b u (positiveCone n) k =
      (∑ τ : Setoid (Slot k), gamma (blockMoment (mean u (positiveCone n))) τ * graph (Z b u) τ) /
        2 ^ k :=
  moment_expansion b hn hu hun positive_perm k

theorem single_moment_expansion (hn : 1 < n) (hu : 1 ≤ u) (hun : u < n) (k : ℕ) :
    moment b u (singleCone n) k =
      (∑ τ : Setoid (Slot k), gamma (blockMoment (mean u (singleCone n))) τ * graph (Z b u) τ) /
        2 ^ k :=
  moment_expansion b hn hu hun single_perm k

end

end SphericalCovering.ChartGaussian.Inversion
