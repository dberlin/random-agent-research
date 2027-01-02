module

public import ExteriorWeights

@[expose] public section

/-! The regular exterior tensors use only canonical index patterns.
Their scalar bounds can be certified with polynomials in `n ∑ zᵢ² - 1`
and the factorial recurrence for mixed Dirichlet moments. -/
noncomputable section
namespace SphericalCovering.ExteriorHigh.Weights.Indices
open MeasureTheory Real Finset ChartGaussian ChartGaussian.Dirichlet
open scoped Classical Polynomial

variable {n d : ℕ} {K u : ℝ}

lemma cone_law (hn : 0 < n) {f : Vec n → ℝ} (hf : Continuous f) :
    uniform f = ∫ x in positiveCone n, f (simplex x) * exp (-total x) := by
  have h₀ : (∫ x in positiveCone n, exp (-total x)) = 1 := by
    simpa [monomial] using cone_monomial (fun _ : Fin n => 0)
  have hi : IntegrableOn (fun x => exp (-total x)) (positiveCone n) := by
    by_contra h
    rw [integral_undef h] at h₀
    exact zero_ne_one h₀
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0:Vec n)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  have h : IntegrableOn (fun x => f (simplex x)*exp (-total x)) (positiveCone n) := by
    have hm : Measurable (fun x => f (simplex x)*exp (-total x)) := by
      unfold simplex total
      have := hf.measurable
      fun_prop
    apply (hi.const_mul M).mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem open_positiveCone.measurableSet] with x hx
    have hp : ∀ i, 0 ≤ simplex x i := fun i => mul_nonneg (inv_nonneg.mpr (total_pos hn hx).le) (hx i).le
    have hs : simplex x ∈ Set.Icc (0:Vec n) 1 := ⟨hp,fun i =>
      (single_le_sum (f := simplex x) (fun i _ => hp i) (mem_univ i)).trans (simplex_total hn hx).le⟩
    rw [norm_mul,Real.norm_eq_abs (exp _),abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_right (hM _ hs) (exp_pos _).le
  have hg : (∫ s in Set.Ioi (0:ℝ), s^(n-1)*exp (-s)) = ((n-1).factorial:ℝ) := by
    rw [← Gamma_nat_eq_factorial, Gamma_eq_integral (by positivity)]
    simp only [add_sub_cancel_right,Real.rpow_natCast,mul_comm]
  rw [disintegrate hn h,uniform,← angular_mul]
  apply angular_congr hn
  intro z hz
  rw [← hg,← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have he : simplex (s • z) = z := by
    rw [simplex,total_smul,hz,mul_one,smul_smul,inv_mul_cancel₀ (ne_of_gt hs.out),one_smul]
  rw [he,total_smul,hz,mul_one];ring

theorem uniform_permute (hn : 0 < n) (σ : Equiv.Perm (Fin n)) {f : Vec n → ℝ} (hf : Continuous f) :
    uniform (fun x => f (fun i => x (σ i))) = uniform f := by
  let T := MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ.symm
  have ht (x : Vec n) (i : Fin n) : T x i = x (σ i) := by
    simp [T,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply]
  have he : T ⁻¹' positiveCone n = positiveCone n := by
    ext x
    simp only [Set.mem_preimage,positiveCone,Set.mem_ofPred_eq,ht]
    exact ⟨fun h j => by simpa using h (σ.symm j),fun h i => h _⟩
  have hp : MeasurePreserving T volume volume := volume_measurePreserving_piCongrLeft (fun _ => ℝ) σ.symm
  have hc : Continuous (fun x : Vec n => f (fun i => x (σ i))) := by fun_prop
  rw [cone_law hn hc,cone_law hn hf,← hp.setIntegral_preimage_emb T.measurableEmbedding
    (fun x => f (simplex x) * exp (-total x)) (positiveCone n),he]
  refine setIntegral_congr_fun open_positiveCone.measurableSet fun x _ => ?_
  simp only [simplex,total,ht,Equiv.sum_comp σ x,Pi.smul_apply,smul_eq_mul]
  congr 2
  ext i
  rw [Pi.smul_apply,smul_eq_mul,ht]

/-- Radial on the simplex: the function `kernel` itself need not be
continuous at negative arguments outside the support. -/
structure Radial (n : ℕ) where
  body : Fun n
  kernel : ℝ → ℝ
  eq : ∀ z, body z = kernel (Dirichlet.spread z)

private theorem relabel (hn : 0 < n) (w : Radial n) (σ : Equiv.Perm (Fin n))
    (f g : Fun n) (h : ∀ x, f x = g (fun i => x (σ i))) : law hn w.body f = law hn w.body g := by
  change uniform (fun z => w.body z * f z) = uniform (fun z => w.body z * g z)
  rw [← uniform_permute hn σ (show Continuous (fun z => w.body z * g z) by fun_prop)]
  congr 1
  funext z
  simp only [h,w.eq,Dirichlet.spread,Equiv.sum_comp σ (fun i => z i ^ 2)]

section Relabel
variable {a b c e i j k l : Fin n}

private lemma move₂ (hab : a ≠ b) (hij : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin n), σ a = i ∧ σ b = j := by
  let τ := Equiv.swap a i
  have h : τ a = i := Equiv.swap_apply_left _ _
  have h' : i ≠ τ b := h ▸ τ.injective.ne hab
  exact ⟨τ.trans (Equiv.swap (τ b) j),by simp [h,Equiv.swap_apply_of_ne_of_ne h' hij],
    by simp⟩

private lemma move₃ (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ σ : Equiv.Perm (Fin n), σ a = i ∧ σ b = j ∧ σ c = k := by
  obtain ⟨τ,rfl,rfl⟩ := move₂ hab hij
  exact ⟨τ.trans (Equiv.swap (τ c) k),Equiv.swap_apply_of_ne_of_ne (τ.injective.ne hac) hik,
    Equiv.swap_apply_of_ne_of_ne (τ.injective.ne hbc) hjk, Equiv.swap_apply_left _ _⟩

private lemma move₄ (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hae : a ≠ e)
    (hbe : b ≠ e) (hce : c ≠ e) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hil : i ≠ l) (hjl : j ≠ l) (hkl : k ≠ l) :
    ∃ σ : Equiv.Perm (Fin n), σ a = i ∧ σ b = j ∧ σ c = k ∧ σ e = l := by
  obtain ⟨τ,rfl,rfl,rfl⟩ := move₃ hab hac hbc hij hik hjk
  exact ⟨τ.trans (Equiv.swap (τ e) l),Equiv.swap_apply_of_ne_of_ne (τ.injective.ne hae) hil,
    Equiv.swap_apply_of_ne_of_ne (τ.injective.ne hbe) hjl,
    Equiv.swap_apply_of_ne_of_ne (τ.injective.ne hce) hkl,Equiv.swap_apply_left _ _⟩

end Relabel

/-- Exponents of the first four coordinates, remaining exponents zero. -/
structure Pattern where
  a : ℕ
  b : ℕ
  c : ℕ
  e : ℕ

section Canonical
variable (hn : 4 ≤ n)

def i₀ : Fin n := ⟨0,by omega⟩
def i₁ : Fin n := ⟨1,by omega⟩
def i₂ : Fin n := ⟨2,by omega⟩
def i₃ : Fin n := ⟨3,by omega⟩

private lemma h₀₁ : i₀ hn ≠ i₁ hn := by simp [i₀,i₁]
private lemma h₀₂ : i₀ hn ≠ i₂ hn := by simp [i₀,i₂]
private lemma h₀₃ : i₀ hn ≠ i₃ hn := by simp [i₀,i₃]
private lemma h₁₂ : i₁ hn ≠ i₂ hn := by simp [i₁,i₂]
private lemma h₁₃ : i₁ hn ≠ i₃ hn := by simp [i₁,i₃]
private lemma h₂₃ : i₂ hn ≠ i₃ hn := by simp [i₂,i₃]

def exponents (p : Pattern) (i : Fin n) := (if i = i₀ hn then p.a else 0) +
  (if i = i₁ hn then p.b else 0) + (if i = i₂ hn then p.c else 0) + (if i = i₃ hn then p.e else 0)

def product (p : Pattern) : Fun n := coord (i₀ hn)^p.a * coord (i₁ hn)^p.b *
  coord (i₂ hn)^p.c * coord (i₃ hn)^p.e

theorem product_eq (p : Pattern) (z : Vec n) : product hn p z = monomial (exponents hn p) z := by
  have h (j : Fin n) (k : ℕ) : (∏ i, z i^(if i=j then k else 0)) = z j^k := by
    rw [prod_eq_single j]
    · simp
    · intro i _ hi;simp [hi]
    · simp
  simp only [product,coord,ContinuousMap.mul_apply,ContinuousMap.pow_apply,ContinuousMap.coe_mk,
    monomial,exponents,pow_add,prod_mul_distrib,h]

def value (w : Radial n) (p : Pattern) := law (by omega : 0 < n) w.body (product hn p)

variable (w : Radial n)
local notation "M" => law (by omega : 0 < n) w.body

private lemma first : One M (value hn w ⟨1,0,0,0⟩) := by
  intro i
  apply relabel _ w (Equiv.swap (i₀ hn) i)
  intro x
  simp [product,coord]

lemma pair : Pair M (value hn w ⟨1,1,0,0⟩) := by
  intro i j hij
  obtain ⟨σ,h₀,h₁⟩ := move₂ (h₀₁ hn) hij
  apply relabel _ w σ
  intro x
  simp [product,coord,h₀,h₁]

lemma two : Two M (value hn w ⟨2,0,0,0⟩-value hn w ⟨1,1,0,0⟩) (value hn w ⟨1,1,0,0⟩) := by
  intro i j
  by_cases hij : i = j
  · subst j
    simp only [δ,ite_true,mul_one,sub_add_cancel]
    apply relabel _ w (Equiv.swap (i₀ hn) i)
    intro x
    simp [product,coord,pow_two]
  simpa [δ,Ne.symm hij] using pair hn w i j hij

lemma three : Three M
    (value hn w ⟨3,0,0,0⟩-3*value hn w ⟨2,1,0,0⟩+2*value hn w ⟨1,1,1,0⟩)
    (value hn w ⟨2,1,0,0⟩-value hn w ⟨1,1,1,0⟩) (value hn w ⟨1,1,1,0⟩) := by
  have h₂₁ (i j : Fin n) (hij : i ≠ j) :
      M (coord i * coord i * coord j) = value hn w ⟨2,1,0,0⟩ := by
    obtain ⟨σ,h₀,h₁⟩ := move₂ (h₀₁ hn) hij
    apply relabel _ w σ
    intro x;simp [product,coord,h₀,h₁,pow_two]
  intro i j k
  by_cases hij : i = j
  · subst j
    by_cases hik : i = k
    · subst k
      have h : M (coord i * coord i * coord i) = value hn w ⟨3,0,0,0⟩ := by
        apply relabel _ w (Equiv.swap (i₀ hn) i)
        intro x;simp [product,coord,pow_succ]
      simp only [h,δ,ite_true];ring
    simp [h₂₁ i k hik,δ,Ne.symm hik]
  by_cases hik : i = k
  · subst k
    rw [mul_right_comm,h₂₁ i j hij]
    simp [δ,hij,Ne.symm hij]
  by_cases hjk : j = k
  · subst k
    rw [show coord i * coord j * coord j = coord j * coord j * coord i by ring,h₂₁ j i (Ne.symm hij)]
    simp [δ,Ne.symm hij]
  simp only [δ,ite_eq_right (Ne.symm hij),ite_eq_right (Ne.symm hik),ite_eq_right (Ne.symm hjk),mul_zero,zero_add]
  obtain ⟨σ,h₀,h₁,h₂⟩ := move₃ (h₀₁ hn) (h₀₂ hn) (h₁₂ hn) hij hik hjk
  apply relabel _ w σ
  intro x;simp [product,coord,h₀,h₁,h₂]

lemma four : Four M
    (value hn w ⟨2,2,0,0⟩-2*value hn w ⟨2,1,1,0⟩+value hn w ⟨1,1,1,1⟩)
    (value hn w ⟨2,1,1,0⟩-value hn w ⟨1,1,1,1⟩) (value hn w ⟨1,1,1,1⟩) := by
  have h₂₂ (i j : Fin n) (hij : i ≠ j) :
      M (coord i*coord j*(coord i*coord j)) = value hn w ⟨2,2,0,0⟩ := by
    obtain ⟨σ,h₀,h₁⟩ := move₂ (h₀₁ hn) hij
    apply relabel _ w σ
    intro x;simp [product,coord,h₀,h₁];ring
  have h₂₁₁ (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      M (coord i*coord j*(coord i*coord k)) = value hn w ⟨2,1,1,0⟩ := by
    obtain ⟨σ,h₀,h₁,h₂⟩ := move₃ (h₀₁ hn) (h₀₂ hn) (h₁₂ hn) hij hik hjk
    apply relabel _ w σ
    intro x;simp [product,coord,h₀,h₁,h₂];ring
  intro i j k l hij hkl
  by_cases hik : i = k
  · subst k
    by_cases hjl : j = l
    · subst l;simp [h₂₂ i j hij,δ,hij,(Ne.symm hij)];ring
    simp [h₂₁₁ i j l hij hkl hjl,δ,hij,hkl.symm,(Ne.symm hjl)]
  by_cases hil : i = l
  · subst l
    rw [mul_comm (coord k) (coord i)]
    by_cases hjk : j = k
    · subst k;simp [h₂₂ i j hij,δ,hij,(Ne.symm hij)];ring
    simp [h₂₁₁ i j k hij hik hjk,δ,hij,(Ne.symm hik),(Ne.symm hjk)]
  by_cases hjk : j = k
  · subst k
    rw [mul_comm (coord i) (coord j),h₂₁₁ j i l (Ne.symm hij) hkl hil]
    simp [δ,(Ne.symm hij),(Ne.symm hil),hkl.symm]
  by_cases hjl : j = l
  · subst l
    rw [mul_comm (coord i) (coord j),mul_comm (coord k) (coord j),h₂₁₁ j i k (Ne.symm hij) hjk hik]
    simp [δ,(Ne.symm hij),(Ne.symm hik),(Ne.symm hjk)]
  simp only [δ,ite_eq_right (Ne.symm hik),ite_eq_right (Ne.symm hil),ite_eq_right (Ne.symm hjk),
    ite_eq_right (Ne.symm hjl),mul_zero,zero_add]
  obtain ⟨σ,h₀,h₁,h₂,h₃⟩ := move₄ (h₀₁ hn) (h₀₂ hn) (h₁₂ hn) (h₀₃ hn) (h₁₃ hn) (h₂₃ hn)
    hij hik hjk hil hjl hkl
  apply relabel _ w σ
  intro x;simp [product,coord,h₀,h₁,h₂,h₃];ring

end Canonical

/-! Factorial recurrence. Rather than enumerating `n^j` coordinate
increments, keep through order `j` the coefficient table of the product
of the one-coordinate exponential generating functions. -/
namespace Table

def factor (m j : ℕ) : ℝ := (m+2*j).factorial / (j.factorial:ℝ)

def convolution (f g : ℕ → ℝ) (j : ℕ) :=
  ∑ k ∈ range (j+1), f k * g (j-k)

def series (p : Fin n → ℕ) : List (Fin n) → ℕ → ℝ
  | [] => fun j => if j = 0 then 1 else 0
  | i::l => convolution (factor (p i)) (series p l)

private lemma product_rule (f g : ℕ → ℝ) (j : ℕ) :
    (j+1:ℝ)*convolution f g (j+1) =
    convolution (fun k => (k+1:ℝ)*f (k+1)) g j +
    convolution f (fun k => (k+1:ℝ)*g (k+1)) j := by
  have hl : (∑ k ∈ range (j+1+1), (k:ℝ)*f k*g (j+1-k)) =
      convolution (fun k => (k+1:ℝ)*f (k+1)) g j := by
    rw [sum_range_succ']
    simp [convolution]
  have hr : (∑ k ∈ range (j+1+1), f k*((↑(j+1-k:ℕ):ℝ)*g (j+1-k))) =
      convolution f (fun k => (k+1:ℝ)*g (k+1)) j := by
    rw [sum_range_succ]
    simp only [Nat.sub_self,Nat.cast_zero,zero_mul,mul_zero,add_zero,convolution]
    refine sum_congr rfl fun k hk => ?_
    have h : j+1-k = j-k+1 := by have := mem_range.mp hk;omega
    rw [h,Nat.cast_add,Nat.cast_one]
  rw [← hl,← hr,convolution,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  rw [Nat.cast_sub (by have := mem_range.mp hk;omega),Nat.cast_succ];ring

private lemma factor_deriv (m j : ℕ) : (j+1:ℝ)*factor m (j+1) = factor (m+2) j := by
  rw [factor,factor,show m+2*(j+1) = m+2+2*j by omega,Nat.factorial_succ j]
  push_cast
  field_simp

private lemma series_congr {l : List (Fin n)} {p q : Fin n → ℕ}
    (h : ∀ i ∈ l,p i = q i) : series p l = series q l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [series,series,h i (by simp),ih (fun j hj => h j (by simp [hj]))]

private lemma step (p : Fin n → ℕ) {l : List (Fin n)} (hl : l.Nodup) (j : ℕ) :
    (j+1:ℝ)*series p l (j+1) = ∑ i ∈ l.toFinset,series (bump p i) l j := by
  induction l generalizing j with
  | nil => simp [series]
  | cons i l ih =>
    obtain ⟨h₁,h₂⟩ := List.nodup_cons.mp hl
    have h₃ : series (bump p i) l = series p l := by
      apply series_congr
      exact fun k hk => by simp [bump,show k ≠ i by rintro rfl; contradiction]
    rw [series,product_rule,List.toFinset_cons,sum_insert (by simpa using h₁),
      series,h₃,show bump p i i = p i+2 by simp [bump]]
    simp only [factor_deriv,ih h₂]
    congr 1
    unfold convolution
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k hk => ?_
    have h : i ≠ k := by rintro rfl;exact h₁ (List.mem_toFinset.mp hk)
    rw [series,show bump p k i = p i by simp [bump,h]]
    rfl

private lemma base (p : Fin n → ℕ) {l : List (Fin n)} (hl : l.Nodup) :
    series p l 0 = ∏ i ∈ l.toFinset, ((p i).factorial:ℝ) := by
  induction l with
  | nil => simp [series]
  | cons i l ih =>
    obtain ⟨h₁,h₂⟩ := List.nodup_cons.mp hl
    rw [List.toFinset_cons,prod_insert (by simpa using h₁),series]
    simp [convolution,ih h₂,factor]

def coeff (p : Fin n → ℕ) (j : ℕ) := (j.factorial:ℝ)*series p (List.finRange n) j

theorem coeff_eq (p : Fin n → ℕ) (j : ℕ) : coeff p j = (momentA p j:ℝ) := by
  have hl : (List.finRange n).Nodup := List.nodup_finRange n
  have he : (List.finRange n).toFinset = univ := by ext i;simp
  induction j generalizing p with
  | zero =>
    rw [coeff,base p hl,he,momentA]
    simp
  | succ j ih =>
    rw [coeff,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,mul_comm (j+1:ℝ),mul_assoc,
      step p hl j,he,mul_sum,momentA,Nat.cast_sum]
    exact sum_congr rfl fun i _ => ih _

/-- A certificate may materialize one row of `k+1` coefficients per
coordinate. Only the previous row is read by each convolution, so a
table of order `k` takes `O(n k²)` scalar operations to check. -/
inductive Cached (p : Fin n → ℕ) (k : ℕ) : List (Fin n) → (ℕ → ℝ) → Prop where
  | nil {a : ℕ → ℝ} (entry : ∀ j ≤ k, a j = if j = 0 then 1 else 0) : Cached p k [] a
  | cons {a b : ℕ → ℝ} {i : Fin n} {l : List (Fin n)}
      (prev : Cached p k l b) (entry : ∀ j ≤ k, a j = convolution (factor (p i)) b j) :
      Cached p k (i::l) a

theorem Cached.sound {p : Fin n → ℕ} {k : ℕ} {l : List (Fin n)} {a : ℕ → ℝ}
    (h : Cached p k l a) (j : ℕ) (hj : j ≤ k) : series p l j = a j := by
  induction h generalizing j with
  | nil entry => rw [series,entry _ hj]
  | cons _ entry ih =>
    rw [series,entry _ hj,convolution,convolution]
    exact sum_congr rfl fun i _ => by rw [ih _ ((Nat.sub_le _ _).trans hj)]

end Table

/-- Numerical expectation of a canonical monomial times a polynomial in
`v=n*b-1`. No integral remains. -/
def eval (hn : 4 ≤ n) (p : Pattern) (P : ℝ[X]) :=
  let q := exponents hn p
  let Q := P.comp (Polynomial.X - 1)
  ∑ j ∈ Q.support, Q.coeff j * ((n:ℝ)^j * Table.coeff q j /
    (n.ascFactorial ((∑ i,q i) + 2*j):ℝ))

theorem eval_cached (hn : 4 ≤ n) (p : Pattern) (P : ℝ[X]) {k : ℕ} {a : ℕ → ℝ}
    (h : Table.Cached (exponents hn p) k (List.finRange n) a)
    (hdeg : (P.comp (Polynomial.X - 1)).natDegree ≤ k) :
    eval hn p P =
      let q := exponents hn p
      let Q := P.comp (Polynomial.X - 1)
      ∑ j ∈ Q.support, Q.coeff j * ((n:ℝ)^j * ((j.factorial:ℝ)*a j) /
        (n.ascFactorial ((∑ i,q i) + 2*j):ℝ)) := by
  unfold eval
  refine sum_congr rfl fun j hj => ?_
  rw [Table.coeff,h.sound j ((Polynomial.le_natDegree_of_mem_supp j hj).trans hdeg)]

def poly (P : ℝ[X]) : Radial n :=
  ⟨⟨fun z => P.eval (Dirichlet.spread z),by
    have hc : Continuous P.eval := continuous_iff_continuousAt.mpr fun x => (P.hasDerivAt x).continuousAt
    exact hc.comp (show Continuous (Dirichlet.spread (n := n)) by unfold Dirichlet.spread;fun_prop)⟩,
    P.eval,fun _ => rfl⟩

theorem eval_eq (hn : 4 ≤ n) (p : Pattern) (P : ℝ[X]) : eval hn p P = value hn (poly P) p := by
  change _ = uniform (fun z => P.eval (Dirichlet.spread z) * product hn p z)
  simp only [product_eq,mul_comm (P.eval _),uniform_polynomial (by omega : 0 < n),eval,Table.coeff_eq]

private theorem value_mono (hn : 4 ≤ n) (p : Pattern) {f g : Radial n}
    (h : ∀ v ∈ Set.Icc (0:ℝ) (n-1:ℝ),f.kernel v ≤ g.kernel v) : value hn f p ≤ value hn g p := by
  let M := law (by omega : 0 < n) (1 : Fun n)
  have he (w : Radial n) : value hn w p = M (w.body * product hn p) := by
    change uniform (fun z => w.body z * product hn p z) = uniform (fun z => (1:Fun n) z * _)
    simp
  rw [he,he,← sub_nonneg,← map_sub]
  apply mul_nonneg (by positivity)
  apply integral_nonneg
  intro z
  dsimp only
  split
  · next hz =>
    have hp := total_pos (by omega) hz
    have hs := simplex_total (by omega) hz
    have hx (i) : 0 ≤ simplex z.val i := mul_nonneg (inv_nonneg.mpr hp.le) (hz i).le
    have hu : ∑ i,simplex z.val i^2 ≤ 1 := by
      simpa [show ∑ i,simplex z.val i = 1 from hs] using
        sum_sq_le_sq_sum_of_nonneg (s := univ) (f := simplex z.val) (fun i _ => hx i)
    have hv : Dirichlet.spread (simplex z.val) ≤ (n:ℝ)-1 := by
      unfold Dirichlet.spread
      exact sub_le_sub_right (mul_le_of_le_one_right (Nat.cast_nonneg _) hu) _
    simp only [ContinuousMap.one_apply,one_mul,ContinuousMap.sub_apply,ContinuousMap.mul_apply,
      product_eq,f.eq,g.eq]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr
      (mul_le_mul_of_nonneg_right (h _ ⟨spread_nonneg hs,hv⟩)
        (prod_nonneg fun i _ => pow_nonneg (hx i) _)))
  exact le_rfl

/-- Two univariate polynomial bounds, with their exact factorial sums.
The choice of degrees and subdivision method for the scalar inequalities
is independent of the tensor reduction. -/
structure Interval (hn : 4 ≤ n) (p : Pattern) (w : ℝ → ℝ) (lo hi : ℝ) : Prop where
  lower : ∃ P : ℝ[X], lo ≤ eval hn p P ∧ ∀ v ∈ Set.Icc (0:ℝ) (n-1:ℝ),P.eval v ≤ w v
  upper : ∃ P : ℝ[X], eval hn p P ≤ hi ∧ ∀ v ∈ Set.Icc (0:ℝ) (n-1:ℝ),w v ≤ P.eval v

theorem Interval.mem {hn : 4 ≤ n} {p : Pattern} {w : Radial n} {lo hi : ℝ}
    (h : Interval hn p w.kernel lo hi) : value hn w p ∈ Set.Icc lo hi := by
  obtain ⟨⟨P,hP,h₁⟩,⟨Q,hQ,h₂⟩⟩ := h
  rw [eval_eq] at hP hQ
  exact ⟨hP.trans (value_mono hn p (f := poly P) h₁),(value_mono hn p (g := poly Q) h₂).trans hQ⟩

private theorem eval_scale (hn : 4 ≤ n) (p : Pattern) (P : ℝ[X]) (c : ℝ) :
    eval hn p (Polynomial.C c*P) = c*eval hn p P := by
  rw [eval_eq,eval_eq]
  change uniform (fun z => (Polynomial.C c*P).eval (Dirichlet.spread z) * product hn p z) =
    c*uniform (fun z => P.eval (Dirichlet.spread z) * product hn p z)
  simp only [Polynomial.eval_mul,Polynomial.eval_C,mul_assoc,uniform_const_mul]

/-- Factor out an arbitrary common scale before enclosing the weight,
for instance `Z(0)^(-d/2)` on the link or `(K/n)^(-n/2)` for volume. -/
theorem Interval.scale {hn : 4 ≤ n} {p : Pattern} {w w' : ℝ → ℝ} {lo hi c : ℝ}
    (h : Interval hn p w lo hi) (hc : 0 ≤ c)
    (he : ∀ v ∈ Set.Icc (0:ℝ) (n-1:ℝ),w' v = c*w v) :
    Interval hn p w' (c*lo) (c*hi) := by
  obtain ⟨⟨P,hP,h₁⟩,⟨Q,hQ,h₂⟩⟩ := h
  constructor
  · refine ⟨Polynomial.C c*P,by rw [eval_scale]; exact mul_le_mul_of_nonneg_left hP hc,?_⟩
    intro v hv
    rw [Polynomial.eval_mul,Polynomial.eval_C,he v hv]
    exact mul_le_mul_of_nonneg_left (h₁ v hv) hc
  · refine ⟨Polynomial.C c*Q,by rw [eval_scale]; exact mul_le_mul_of_nonneg_left hQ hc,?_⟩
    intro v hv
    rw [Polynomial.eval_mul,Polynomial.eval_C,he v hv]
    exact mul_le_mul_of_nonneg_left (h₂ v hv) hc

/-- For the constant terms compare the difference of the two weights
*before* enclosure. The zero polynomial certifies the zero difference. -/
def Base (hn : 4 ≤ n) (w : ℝ → ℝ) :=
  ∃ P : ℝ[X], 0 ≤ eval hn ⟨0,0,0,0⟩ P ∧ ∀ v ∈ Set.Icc (0:ℝ) (n-1:ℝ), P.eval v ≤ w v

private lemma value_const (hn : 4 ≤ n) (w : Radial n) :
    value hn w ⟨0,0,0,0⟩ = uniform w.body := by
  change uniform (fun z => w.body z * product hn ⟨0,0,0,0⟩ z) = _
  simp [product]

theorem Base.nonneg {hn : 4 ≤ n} {w : Radial n} (h : Base hn w.kernel) :
    0 ≤ uniform w.body := by
  obtain ⟨P,hP,h⟩ := h
  rw [eval_eq] at hP
  rw [← value_const hn]
  exact hP.trans (value_mono hn _ (f := poly P) h)

theorem Base.of_nonneg {hn : 4 ≤ n} {w : ℝ → ℝ}
    (h : ∀ v ∈ Set.Icc (0:ℝ) (n-1:ℝ), 0 ≤ w v) : Base hn w := by
  refine ⟨0,by simp [eval],?_⟩
  simpa using h

/-- In particular the excess `q` may be factored out of a difference
uniformly down to zero; no division by `q` is required. -/
theorem Base.scale {hn : 4 ≤ n} {w w' : ℝ → ℝ} {c : ℝ} (h : Base hn w) (hc : 0 ≤ c)
    (he : ∀ v ∈ Set.Icc (0:ℝ) (n-1:ℝ),w' v = c*w v) : Base hn w' := by
  obtain ⟨P,hP,h₁⟩ := h
  refine ⟨Polynomial.C c*P,by rw [eval_scale];exact mul_nonneg hc hP,?_⟩
  intro v hv
  rw [Polynomial.eval_mul,Polynomial.eval_C,he v hv]
  exact mul_le_mul_of_nonneg_left (h₁ v hv) hc

/-- Scalar kernels. The variable here is `v=n*b-1`, with `n` replaced
by `d` for link kernels. The common support is `0 ≤ v ≤ n-1`. -/
def b (n : ℕ) (v : ℝ) := (v+1)/n

def norm (n : ℕ) (u v : ℝ) := ExteriorHigh.a n u+(1-ExteriorHigh.a n u)*b n v

def V (n : ℕ) (u v : ℝ) := power n (norm n u v)

def V₂ (n : ℕ) (K u v : ℝ) :=
  let p := -(n:ℝ)/2
  p*(p-1)*(1/3*norm n u v ^ (p-2)+(K/n)^(p-2)/6)

def Z (d : ℕ) (K v : ℝ) := (1-ExteriorHigh.a (d+1) K)*(ExteriorHigh.a (d+1) K+b d v)

def W (d : ℕ) (K v : ℝ) := power d (Z d K v)

def J (d : ℕ) (K v : ℝ) := W d K v * (d/2:ℝ) / Z d K v

def T (d : ℕ) (K u : ℝ) (P : Trial) (v : ℝ) :=
  let m := ExteriorHigh.a (d+1) u
  J d K v * (Z d K v + m^2 - (m+(1-m)*b d v)) + P.shift*W d K v

def W₂ (d : ℕ) (K u : ℝ) (P : Trial) (t v : ℝ) :=
  let m := ExteriorHigh.a (d+1) u
  square P*T d K u P v + (1+2*m*slope P-penalty P+t*(1-2*s (d+1) K-m))*J d K v -
    charge P*W d K v

def linkBase (d : ℕ) (K u : ℝ) (k : Coeff) (v : ℝ) :=
  W d K v + T d K u k.P v - k.L*W d K v

def volumeBase (n : ℕ) (K u : ℝ) (k : Coeff) (v : ℝ) :=
  k.V*V n K v - V n u v

theorem linkBase_zero {hd : 4 ≤ d} (K : ℝ) (k : Coeff) (hl : k.L = 1) (hp : k.P.shift = 0) :
    Base hd (linkBase d K K k) := by
  apply Base.of_nonneg
  intro v _
  unfold linkBase T Z
  rw [hl,hp];dsimp;apply le_of_eq;ring

theorem volumeBase_zero {hn : 4 ≤ n} (K : ℝ) (k : Coeff) (hv : k.V = 1) :
    Base hn (volumeBase n K K k) := by
  apply Base.of_nonneg
  intro v _
  simp [volumeBase,hv]

private lemma recover (hn : 0 < n) (z : Vec n) : b n (Dirichlet.spread z) = sqNorm z := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [b,Dirichlet.spread,sub_add_cancel,mul_div_cancel_left₀ _ hn'.ne'];rfl

namespace Radial

def link (g : Range (d+1) K u) : Radial d :=
  ⟨weight g,W d K,by
    intro z
    rw [W,Z,recover g.dpos]
    rfl⟩

def deriv (g : Range (d+1) K u) : Radial d :=
  ⟨derivative g,J d K,by
    intro z
    rw [J,W,Z,recover g.dpos]
    rfl⟩

def linear (g : Range (d+1) K u) (P : Trial) : Radial d :=
  ⟨Weights.first g P,fun v => slope P*T d K u P v + 2*ExteriorHigh.a (d+1) u*J d K v,by
    intro z
    simp only [T,J,W,Z,recover g.dpos]
    rfl⟩

def quadratic (g : Range (d+1) K u) (P : Trial) (t : ℝ) : Radial d :=
  ⟨second g P t,W₂ d K u P t,by
    intro z
    simp only [W₂,T,J,W,Z,recover g.dpos]
    rfl⟩

def linkDiff (g : Range (d+1) K u) (k : Coeff) : Radial d :=
  ⟨weight g + shift g k.P - k.L • weight g,linkBase d K u k,by
    intro z
    simp only [linkBase,T,J,W,Z,recover g.dpos]
    rfl⟩

def volume (g : Range n K u) : Radial n :=
  ⟨volPower g (-(n:ℝ)/2),V n u,by
    intro z
    rw [V,norm,recover g.dim0]
    rfl⟩

def reference (g : Range n K u) : Radial n :=
  volume (show Range n K K from ⟨g.dim,g.lower,le_rfl,g.order.trans_lt g.upper⟩)

def volLin (g : Range n K u) : Radial n :=
  ⟨volLinear g,fun v => (-(n:ℝ)/2)*norm n u v ^ (-(n:ℝ)/2-1),by
    intro z
    rw [norm,recover g.dim0]
    rfl⟩

def volQuad (g : Range n K u) : Radial n :=
  ⟨volSecond g,V₂ n K u,by
    intro z
    simp only [V₂,norm,recover g.dim0]
    simp only [volSecond,ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.one_apply,
      smul_eq_mul,mul_one]
    rfl⟩

def volDiff (g : Range n K u) (k : Coeff) : Radial n :=
  ⟨k.V • (reference g).body - (volume g).body,volumeBase n K u k,by
    intro z
    simp only [volumeBase,V,norm,recover g.dim0]
    rfl⟩

theorem regular (g : Range n K u) : uniform (reference g).body = regularVolume n K := by
  unfold regularVolume uniform
  congr 1
  apply angular_congr g.dim0
  intro z hz
  simp only [regularForm,show ∑ i,z i = 1 from hz,one_pow,mul_one]
  rw [add_comm]
  rfl

end Radial

private theorem as_law (hn : 0 < n) (x : Fun n) : uniform x = law hn 1 x := by
  change uniform x = uniform (fun z => (1:Fun n) z * x z)
  simp

theorem Base.link {hd : 4 ≤ d} (g : Range (d+1) K u) {k : Coeff}
    (h : Base hd (linkBase d K u k)) :
    regularLink d K*k.L ≤ uniform (weight g + shift g k.P) := by
  have h₁ := Base.nonneg (w := Radial.linkDiff g k) h
  change 0 ≤ uniform (weight g + shift g k.P - k.L • weight g : Fun d) at h₁
  rw [as_law g.dpos,map_sub,map_smul,smul_eq_mul,← as_law,← as_law,sub_nonneg,mul_comm] at h₁
  exact h₁

theorem Base.volume {hn : 4 ≤ n} (g : Range n K u) {k : Coeff}
    (h : Base hn (volumeBase n K u k)) :
    uniform (volPower g (-(n:ℝ)/2)) ≤ regularVolume n K*k.V := by
  have h₁ := Base.nonneg (w := Radial.volDiff g k) h
  change 0 ≤ uniform (k.V • (Radial.reference g).body - (Radial.volume g).body : Fun n) at h₁
  rw [as_law g.dim0,map_sub,map_smul,smul_eq_mul,← as_law,← as_law,sub_nonneg,mul_comm,
    Radial.regular] at h₁
  exact h₁

/-- Exactly the scalar quantities that survive cancellation for the
link. In particular there are no inputs for either linear moment. -/
inductive LinkSlot
  | ref | m2 | m11 | m3 | m21 | m111 | m22 | m211 | m1111
  deriving DecidableEq

inductive VolSlot
  | ref | m22 | m211 | m1111
  deriving DecidableEq

def LinkSlot.pattern : LinkSlot → Pattern
  | .ref => ⟨0,0,0,0⟩
  | .m2 => ⟨2,0,0,0⟩
  | .m11 => ⟨1,1,0,0⟩
  | .m3 => ⟨3,0,0,0⟩
  | .m21 => ⟨2,1,0,0⟩
  | .m111 => ⟨1,1,1,0⟩
  | .m22 => ⟨2,2,0,0⟩
  | .m211 => ⟨2,1,1,0⟩
  | .m1111 => ⟨1,1,1,1⟩

def VolSlot.pattern : VolSlot → Pattern
  | .ref => ⟨0,0,0,0⟩
  | .m22 => ⟨2,2,0,0⟩
  | .m211 => ⟨2,1,1,0⟩
  | .m1111 => ⟨1,1,1,1⟩

def LinkSlot.kernel (d : ℕ) (K u : ℝ) (P : Trial) (t : ℝ) : LinkSlot → ℝ → ℝ
  | .ref => W d K
  | .m2 | .m11 => W₂ d K u P t
  | _ => J d K

def VolSlot.kernel (n : ℕ) (K u : ℝ) : VolSlot → ℝ → ℝ
  | .ref => V n K
  | _ => V₂ n K u

def LinkSlot.radial (g : Range (d+1) K u) (P : Trial) (t : ℝ) : LinkSlot → Radial d
  | .ref => .link g
  | .m2 | .m11 => .quadratic g P t
  | _ => .deriv g

def VolSlot.radial (g : Range n K u) : VolSlot → Radial n
  | .ref => .reference g
  | _ => .volQuad g

def linkValues (hd : 4 ≤ d) (g : Range (d+1) K u) (P : Trial) (t : ℝ) (i : LinkSlot) :=
  value hd (i.radial g P t) i.pattern

def volValues (hn : 4 ≤ n) (g : Range n K u) (i : VolSlot) :=
  value hn (i.radial g) i.pattern

/-- From equality classes to the coefficients of the delta tensors. -/
def index (x : LinkSlot → ℝ) (t lin₁ lin₂ : ℝ) : Index where
  t := t
  lin₁ := lin₁
  lin₂ := lin₂
  two₁ := x .m2 - x .m11
  two₂ := x .m11
  three₁ := x .m3 - 3*x .m21 + 2*x .m111
  three₂ := x .m21 - x .m111
  three₃ := x .m111
  four₁ := x .m22 - 2*x .m211 + x .m1111
  four₂ := x .m211 - x .m1111
  four₃ := x .m1111

/-- Canonical moments determine *all* entries in the tensors. -/
theorem matches_index (hd : 4 ≤ d) (g : Range (d+1) K u) (P : Trial) {t : ℝ} (ht : 0 ≤ t) :
    (index (linkValues hd g P t) t (value hd (.linear g P) ⟨1,0,0,0⟩)
      (value hd (.deriv g) ⟨1,1,0,0⟩)).Matches g P :=
  ⟨ht,first hd (.linear g P),pair hd (.deriv g),two hd (.quadratic g P t),
    three hd (.deriv g),four hd (.deriv g)⟩

/-- Scalar comparisons; `lin₁` and `lin₂` cancel identically. -/
structure LinkTest (d : ℕ) (K u : ℝ) (k : Coeff) (t : ℝ) (x : LinkSlot → ℝ) : Prop where
  variance : x .ref*k.Lσ ≤ (index x t 0 0).variance d K u k.P
  rows : x .ref*k.Lρ*(d+1:ℕ) ≤ (index x t 0 0).rows d K u k.P
  mixed : (index x t 0 0).mixed d u k.P*s (d+1) K ≤ x .ref*k.J

structure VolumeTest (n : ℕ) (k : Coeff) (x : VolSlot → ℝ) : Prop where
  variance : 2*(x .m22 - 2*x .m211 + x .m1111)*n*(n-1) ≤ x .ref*k.Vσ
  rows : 4*(x .m211 - x .m1111)*(n-1)^2 ≤ x .ref*k.Vρ

theorem LinkTest.link {hd : 4 ≤ d} {g : Range (d+1) K u} {k : Coeff} {t : ℝ}
    (h : LinkTest d K u k t (linkValues hd g k.P t)) (ht : 0 ≤ t)
    (hb : Base hd (linkBase d K u k)) : Nonempty (Link g k) := by
  have he : linkValues hd g k.P t .ref = regularLink d K := value_const hd (.link g)
  obtain ⟨h₁,h₂,h₃⟩ := h
  rw [he] at h₁ h₂ h₃
  exact ⟨⟨_,matches_index hd g k.P ht,hb.link g,h₁,h₂,h₃⟩⟩

theorem VolumeTest.volume {hn : 4 ≤ n} {g : Range n K u} {k : Coeff}
    (h : VolumeTest n k (volValues hn g)) (hb : Base hn (volumeBase n K u k)) :
    Nonempty (Volume g k) := by
  have he : volValues hn g .ref = regularVolume n K :=
    (value_const hn (.reference g)).trans (Radial.regular g)
  obtain ⟨h₁,h₂⟩ := h
  rw [he] at h₁ h₂
  exact ⟨⟨_,_,_,_,pair hn (.volLin g),four hn (.volQuad g),hb.volume g,h₁,h₂⟩⟩

/-- Certified closed enclosures for a finite family of patterns. -/
structure Box (ι : Type) where
  lo : ι → ℝ
  hi : ι → ℝ

def Box.Inside {ι : Type} (b : Box ι) (x : ι → ℝ) := ∀ i,x i ∈ Set.Icc (b.lo i) (b.hi i)

/-- An integral-free certificate at a single `d,K,u`. The kernels
contain only scalar powers and arithmetic. The interval tests use
nine link slots and four volume slots for *all* dimensions. -/
structure Certificate (hd : 4 ≤ d) (K u : ℝ) where
  coeff : Coeff
  t : ℝ
  tpos : 0 ≤ t
  trial : coeff.P.Valid (d+1) K
  pass : coeff.Pass (d+1) K (gap (d+1) K u)
  link : Box LinkSlot
  volume : Box VolSlot
  linkBase : Base hd (Indices.linkBase d K u coeff)
  volumeBase : Base (by omega : 4 ≤ d+1) (Indices.volumeBase (d+1) K u coeff)
  links : ∀ i : LinkSlot, Interval hd i.pattern (i.kernel d K u coeff.P t) (link.lo i) (link.hi i)
  volumes : ∀ i : VolSlot, Interval (by omega : 4 ≤ d+1) i.pattern (i.kernel (d+1) K u)
    (volume.lo i) (volume.hi i)
  linkTest : ∀ x,link.Inside x → LinkTest d K u coeff t x
  volumeTest : ∀ x,volume.Inside x → VolumeTest (d+1) coeff x

theorem Certificate.checks {hd : 4 ≤ d} (p : Certificate hd K u) (g : Range (d+1) K u) :
    Checks g := by
  have hn : 4 ≤ d+1 := by omega
  have hl : p.link.Inside (linkValues hd g p.coeff.P p.t) := by
    intro i
    apply Interval.mem
    have h : (i.radial g p.coeff.P p.t).kernel = i.kernel d K u p.coeff.P p.t := by cases i <;> rfl
    rw [h]
    exact p.links i
  have hv : p.volume.Inside (volValues hn g) := by
    intro i
    apply Interval.mem
    have h : (i.radial g).kernel = i.kernel (d+1) K u := by cases i <;> rfl
    rw [h]
    exact p.volumes i
  exact ⟨p.coeff,p.trial,(p.linkTest _ hl).link p.tpos p.linkBase,
    (p.volumeTest _ hv).volume p.volumeBase,p.pass⟩

def Certified : ℕ → ℝ → ℝ → Prop
  | 0, _, _ => False
  | d+1, K, u => ∃ hd : 4 ≤ d, Nonempty (Certificate hd K u)

theorem Certified.checks (p : Certified n K u) (g : Range n K u) : Checks g := by
  cases n with
  | zero => exact False.elim p
  | succ d =>
    obtain ⟨_,⟨c⟩⟩ := p
    exact c.checks g

/-- `q=0` belongs to both parameter ranges. The breakpoint `s=.52`
belongs to the first strip, whose upper `q` endpoint is strict.
The extended strip includes both its table cut and radius endpoint. -/
structure Inputs (n : ℕ) (K : ℝ) : Prop where
  small : s n K ≤ 0.52 → ∀ u, K ≤ u → u < n → ((n:ℝ)-1)*gap n K u < 2.18 → Certified n K u
  large : 0.52 < s n K → s n K ≤ upper n → ∀ u, K ≤ u → u < n →
    (n:ℝ)*gap n K u ≤ Localization.radius n K → Certified n K u

theorem Inputs.weights (p : Inputs n K) : Weights.Inputs n K :=
  ⟨fun hs u g h => (p.small hs u g.order g.upper h).checks g,
    fun hs hu u g h => (p.large hs hu u g.order g.upper h).checks g⟩

end SphericalCovering.ExteriorHigh.Weights.Indices
