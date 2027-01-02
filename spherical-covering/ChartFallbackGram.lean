module

public import ChartFallbackPairs

@[expose] public section
noncomputable section
namespace SphericalCovering.ChartGaussian.Direct.Fallback
open Finset Real Equiv

abbrev Tensor (n : ℕ) := Edge n → Edge n → Edge n → ℝ
abbrev Matrix (n : ℕ) := Edge n → Edge n → ℝ

variable {n : ℕ} {a b c : Vector n} {p q r : Part} {T : Tensor n} {G : Matrix n}

def action (σ : Perm (Fin n)) := Equiv.prodCongr σ σ

structure Invariant (T : Tensor n) : Prop where
  flip : ∀ i j f g, T (i,j) f g = T (j,i) f g
  perm : ∀ σ e f g, T (action σ e) (action σ f) (action σ g) = T e f g

structure Orbital (G : Matrix n) : Prop where
  left : ∀ i j e, G (i,j) e = G (j,i) e
  right : ∀ e i j, G e (i,j) = G e (j,i)
  perm : ∀ σ e f, G (action σ e) (action σ f) = G e f

variable (l : Fin 4 ↪ Fin n)

def same (G : Matrix n) := G (l 0,l 1) (l 0,l 1)
def incident (G : Matrix n) := G (l 0,l 1) (l 0,l 2)
def disjoint (G : Matrix n) := G (l 0,l 1) (l 2,l 3)

def scalar (G : Matrix n) (p : Part) :=
  same l G - 2*incident l G + disjoint l G + index n p*(incident l G-disjoint l G)

lemma Orbital.eq_kernel (h : Orbital G) {i j k m : Fin n} (hij : i ≠ j) (hkm : k ≠ m) :
    G (i,j) (k,m) = kernel (same l G - 2*incident l G + disjoint l G)
      (incident l G-disjoint l G) (disjoint l G) (i,j) (k,m) := by
  have two (s t : Fin n) (hst : s ≠ t) : G (s,t) (s,t) = same l G := by
    obtain ⟨σ,hσ⟩ := Perm.exists_extending_pair (fun x : Fin 2 => l (Fin.castLE (by decide) x))
      ![s,t] (l.injective.comp (Fin.castLE_injective (by decide))) (by
        intro x y; fin_cases x <;> fin_cases y <;> simp [hst,hst.symm])
    have hs : σ (l 0) = s := hσ 0
    have ht : σ (l 1) = t := hσ 1
    simpa [action,hs,ht,same] using h.perm σ (l 0,l 1) (l 0,l 1)
  have three (s t u : Fin n) (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u) :
      G (s,t) (s,u) = incident l G := by
    obtain ⟨σ,hσ⟩ := Perm.exists_extending_pair (fun x : Fin 3 => l (Fin.castLE (by decide) x))
      ![s,t,u] (l.injective.comp (Fin.castLE_injective (by decide))) (by
        intro x y; fin_cases x <;> fin_cases y <;> simp [hst,hsu,htu,hst.symm,hsu.symm,htu.symm])
    have hs : σ (l 0) = s := hσ 0
    have ht : σ (l 1) = t := hσ 1
    have hu : σ (l 2) = u := hσ 2
    simpa [action,hs,ht,hu,incident] using h.perm σ (l 0,l 1) (l 0,l 2)
  simp only [kernel,δ]
  by_cases hik : i = k
  · subst k
    by_cases hjm : j = m
    · subst m; rw [two i j hij]; simp [hij,hij.symm]; ring
    rw [three i j m hij hkm hjm]; simp [hij.symm,hkm,hjm]
  by_cases him : i = m
  · subst m
    rw [h.right]
    by_cases hjk : j = k
    · subst k; rw [two i j hij]; simp [hij,hij.symm]; ring
    rw [three i j k hij hik hjk]; simp [hik,hjk,hij.symm]
  by_cases hjk : j = k
  · subst k; rw [h.left,three j i m hij.symm hkm him]; simp [hik,him,hkm]
  by_cases hjm : j = m
  · subst m; rw [h.left,h.right,three j i k hij.symm hjk hik]; simp [hik,him,hjk]
  obtain ⟨σ,hσ⟩ := Perm.exists_extending_pair l ![i,j,k,m] l.injective (by
    intro x y; fin_cases x <;> fin_cases y <;>
      simp [hij,hkm,hik,him,hjk,hjm,hij.symm,hkm.symm,Ne.symm hik,Ne.symm him,Ne.symm hjk,Ne.symm hjm])
  simp only [hik,him,hjk,hjm,ite_false,mul_zero,zero_add]
  simpa [action,hσ,disjoint] using h.perm σ (l 0,l 1) (l 2,l 3)

lemma Orbital.contract (h : Orbital G) (ha : InPart a p) :
    (∑ e, a e * ∑ f, a f * G e f) = 2*scalar l G p * ∑ e, a e^2 := by
  rw [mul_sum]
  refine sum_congr rfl fun ⟨i,j⟩ _ => ?_
  by_cases hij : i = j
  · simp [hij,ha.diag]
  have he := ha.apply_kernel (same l G-2*incident l G+disjoint l G)
    (incident l G-disjoint l G) (disjoint l G) i j hij
  rw [sq,← mul_assoc,mul_comm (2*scalar l G p),mul_assoc]
  congr 1
  refine Eq.trans (sum_congr rfl fun ⟨k,m⟩ _ => ?_) he
  by_cases hkm : k = m
  · simp [hkm,ha.diag]
  rw [h.eq_kernel l hij hkm]

def project (T : Tensor n) (q r : Part) (e f g : Edge n) :=
  ∑ j, proj q j f * ∑ k, proj r k g * T e j k

def gram (T : Tensor n) (e e' : Edge n) := ∑ f, ∑ g, T e f g * T e' f g

lemma proj_perm (p : Part) (σ : Perm (Fin n)) (e f : Edge n) :
    proj p (action σ e) (action σ f) = proj p e f := by
  cases p <;> simp [action,proj,kernel,δ]

lemma Invariant.project (h : Invariant T) (q r : Part) : Invariant (Fallback.project T q r) := by
  constructor
  · intro i j f g; simp only [Fallback.project,h.flip i j]
  intro σ e f g
  unfold Fallback.project
  refine Fintype.sum_equiv (action σ).symm _ _ ?_
  intro j
  obtain ⟨j,rfl⟩ := (action σ).surjective j
  rw [Equiv.symm_apply_apply,proj_perm]
  congr 1
  exact Fintype.sum_equiv (action σ).symm _ _ fun k => by
    obtain ⟨k,rfl⟩ := (action σ).surjective k
    rw [Equiv.symm_apply_apply,proj_perm,h.perm]

lemma Invariant.gram (h : Invariant T) : Orbital (Fallback.gram T) := by
  refine ⟨fun i j e => ?_,fun e i j => ?_,fun σ e f => ?_⟩
  · simp only [Fallback.gram,h.flip i j]
  · simp only [Fallback.gram,h.flip i j]
  unfold Fallback.gram
  symm
  refine Fintype.sum_equiv (action σ) _ _ fun j => Fintype.sum_equiv (action σ) _ _ fun k => ?_
  rw [h.perm,h.perm]

def apply₃ (T : Tensor n) (a b c : Vector n) := ∑ e, a e * ∑ f, b f * ∑ g, c g * T e f g

private lemma swap_four (f : Edge n → Edge n → Edge n → Edge n → ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ m, f i j k m = ∑ k, ∑ m, ∑ i, ∑ j, f i j k m := by
  simpa only [Fintype.sum_prod_type] using
    (sum_comm (s := univ) (t := univ) (f := fun i j : Edge n × Edge n => f i.1 i.2 j.1 j.2))

lemma apply_project (hn : (2:ℝ) < n) (hb : InPart b q) (hc : InPart c r) :
    apply₃ (project T q r) a b c = apply₃ T a b c := by
  unfold apply₃ project
  refine sum_congr rfl fun e _ => congrArg (a e * ·) ?_
  simp only [mul_sum]
  rw [swap_four]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  trans (∑ f, b f * proj q j f) * ((∑ g, c g * proj r k g) * T e j k)
  · rw [sum_mul,sum_mul]
    refine sum_congr rfl fun f _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun g _ => by ring
  rw [hb.project hn,hc.project hn]

/-- Ordered-pair Gram eigenvalue divided by four; the last two ordered
slots contribute four copies of the unordered Frobenius square. -/
def thetaSq (T : Tensor n) (p q r : Part) := scalar l (gram (project T q r)) p / 4

private lemma first_sq (h : Invariant T) (ha : InPart a p) :
    (∑ f, ∑ g, (∑ e, a e * T e f g)^2) = 2*scalar l (gram T) p * ∑ e, a e^2 := by
  rw [← h.gram.contract l ha]
  simp only [sq,gram,mul_sum,sum_mul,mul_assoc]
  rw [swap_four]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma tensor_bound (hn : (2:ℝ) < n) (h : Invariant T) {x y z θ : ℝ}
    (ha : Size a p x) (hb : Size b q y) (hc : Size c r z)
    (ht : thetaSq l T p q r ≤ θ^2) (hθ : 0 ≤ θ) :
    |apply₃ T a b c / 8| ≤ θ*x*y*z := by
  let S := project T q r
  have hcs : (apply₃ S a b c)^2 ≤
      (∑ f, ∑ g, (∑ e, a e*S e f g)^2) * ∑ f, ∑ g, (b f*c g)^2 := by
    have he : apply₃ S a b c = ∑ f, ∑ g, (∑ e, a e*S e f g) * (b f*c g) := by
      simp only [apply₃,mul_sum,sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun f _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun g _ => sum_congr rfl fun e _ => by ring
    rw [he]
    simpa only [Fintype.sum_prod_type] using sum_mul_sq_le_sq_mul_sq
      (univ : Finset (Edge n × Edge n)) (fun t => ∑ e, a e*S e t.1 t.2) (fun t => b t.1*c t.2)
  have hs : (∑ f, ∑ g, (b f*c g)^2) = (2*y^2)*(2*z^2) := by
    simp only [mul_pow,← mul_sum,← sum_mul,hb.norm,hc.norm]
  rw [first_sq l (h.project q r) ha.toInPart,ha.norm,hs,apply_project hn hb.toInPart hc.toInPart] at hcs
  have hp := ha.pos
  have hq := hb.pos
  have hr := hc.pos
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,div_pow]
  unfold thetaSq at ht
  linarith only [hcs,mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ x^2*y^2*z^2)]

end SphericalCovering.ChartGaussian.Direct.Fallback
