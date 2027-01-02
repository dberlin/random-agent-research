module

public import ChartFallbackGram
public import ChartInversion

@[expose] public section
noncomputable section
namespace SphericalCovering.ChartGaussian.Direct.Fallback
open Finset Real Module Inversion
open scoped Classical

variable {n : ℕ} {u q : ℝ} {T : Tensor n}

def sixth (M : Law n) (e f g : Edge n) :=
  M fun x => (x e.1*x e.2) * (x f.1*x f.2) * (x g.1*x g.2)

def cubic (n : ℕ) (u q : ℝ) (e f g : Edge n) :=
  q * sixth (mean u (singleCone n)) e f g - sixth (mean u (positiveCone n)) e f g / 6

lemma sixth_invariant {M : Law n} (h : SymmetricLaw M) : Invariant (sixth M) := by
  constructor
  · intro i j f g
    unfold sixth; congr 1; funext; ring
  · intro σ e f g
    exact h σ (fun x => (x e.1*x e.2) * (x f.1*x f.2) * (x g.1*x g.2))

lemma cubic_invariant (n : ℕ) (u q : ℝ) : Invariant (cubic n u q) := by
  have h := sixth_invariant (symmetric_mean (u := u) (n := n) single_perm)
  have k := sixth_invariant (symmetric_mean (u := u) (n := n) positive_perm)
  exact ⟨fun i j f g => by rw [cubic,cubic,h.flip i j,k.flip i j],
    fun σ e f g => by rw [cubic,cubic,h.perm,k.perm]⟩

private def triple (n : ℕ) : Label 3 n ≃ Edge n × Edge n × Edge n where
  toFun a := ((a (0,false),a (0,true)),(a (1,false),a (1,true)),(a (2,false),a (2,true)))
  invFun e s := let p := ![e.1,e.2.1,e.2.2] s.1; if s.2 then p.2 else p.1
  left_inv a := by funext ⟨i,t⟩; fin_cases i <;> cases t <;> rfl
  right_inv _ := rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (b : Basis (Fin n) ℝ E)

private lemma third {s : Set (Fin n → ℝ)}
    (hs : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), (fun i => x (σ i)) ∈ s ↔ x ∈ s)
    (hn : 1 < n) (hu : 1 ≤ u) (hun : u < n) :
    moment b u s 3 = apply₃ (sixth (mean u s)) (edges b u) (edges b u) (edges b u) / 8 := by
  rw [moment_expansion b hn hu hun hs,← graph_expansion (symmetric_mean hs),
    ← Equiv.sum_comp (triple n).symm,Fintype.sum_prod_type,show (2:ℝ)^3 = 8 by norm_num]
  simp only [apply₃,mul_sum]
  refine congrArg (· / (8:ℝ)) (sum_congr rfl fun e _ => ?_)
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun f _ => sum_congr rfl fun g _ => ?_
  have hm : monomial ((triple n).symm (e,f,g)) =
      fun x => (x e.1*x e.2) * (x f.1*x f.2) * (x g.1*x g.2) := by
    funext x
    rw [monomial,Fin.prod_univ_three]
    rfl
  rw [hm,weight,Fin.prod_univ_three]
  change Z b u e.1 e.2 * Z b u f.1 f.2 * Z b u g.1 g.2 * sixth (mean u s) e f g = _
  simp only [edges,mul_assoc]

theorem B_eq (hn : 1 < n) (hu : 1 ≤ u) (hun : u < n) (q : ℝ) :
    B b u q = apply₃ (cubic n u q) (edges b u) (edges b u) (edges b u) / 8 := by
  rw [B,third b single_perm hn hu hun,third b positive_perm hn hu hun]
  simp only [apply₃,cubic,mul_sub,sum_sub_distrib,← mul_div_assoc,← sum_div]
  rw [div_right_comm,← sub_div]
  simp only [mul_sum,mul_left_comm q]

private lemma flip12 (a b c : Vector n) :
    apply₃ (cubic n u q) a b c = apply₃ (cubic n u q) b a c := by
  have h (M : Law n) (e f g : Edge n) : sixth M e f g = sixth M f e g := by
    unfold sixth; congr 1; funext; ring
  simp only [apply₃,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun f _ => sum_congr rfl fun e _ => sum_congr rfl fun g _ => by
    rw [cubic,cubic,h _ e f g,h _ e f g]; ring

private lemma flip23 (a b c : Vector n) :
    apply₃ (cubic n u q) a b c = apply₃ (cubic n u q) a c b := by
  have h (M : Law n) (e f g : Edge n) : sixth M e f g = sixth M e g f := by
    unfold sixth; congr 1; funext; ring
  unfold apply₃
  refine sum_congr rfl fun e _ => congrArg (a e * ·) ?_
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun g _ => sum_congr rfl fun f _ => by
    rw [cubic,cubic,h _ e f g,h _ e f g]; ring

private lemma expand (a b : Vector n) :
    apply₃ (cubic n u q) (a+b) (a+b) (a+b) / 8 =
      apply₃ (cubic n u q) a a a/8 + 3*(apply₃ (cubic n u q) a a b/8) +
      3*(apply₃ (cubic n u q) a b b/8) + apply₃ (cubic n u q) b b b/8 := by
  have e : apply₃ (cubic n u q) (a+b) (a+b) (a+b) =
      apply₃ (cubic n u q) a a a + apply₃ (cubic n u q) a a b +
      apply₃ (cubic n u q) a b a + apply₃ (cubic n u q) a b b +
      apply₃ (cubic n u q) b a a + apply₃ (cubic n u q) b a b +
      apply₃ (cubic n u q) b b a + apply₃ (cubic n u q) b b b := by
    simp only [apply₃,Pi.add_apply,mul_add,add_mul,sum_add_distrib]
    ring
  rw [e,flip12 b a a,flip23 a b a,flip23 b b a,flip12 b a b]
  ring

/-- Four scalar squared-norm checks. The first slot stays in E for all
mixed terms, so only the all-star term uses its L eigenvalue. -/
structure Bounds (l : Fin 4 ↪ Fin n) (T : Tensor n) (θ : Fin 4 → ℝ) : Prop where
  nonneg : ∀ k, 0 ≤ θ k
  EEE : thetaSq l T .E .E .E ≤ θ 0 ^ 2
  EEL : thetaSq l T .E .E .L ≤ θ 1 ^ 2
  ELL : thetaSq l T .E .L .L ≤ θ 2 ^ 2
  LLL : thetaSq l T .L .L .L ≤ θ 3 ^ 2

def cost (θ : Fin 4 → ℝ) (x y : ℝ) :=
  θ 0*x^3 + 3*(θ 1*x^2*y) + 3*(θ 2*x*y^2) + θ 3*y^3

/-- Alternative cubic contraction from the finite-chart argument. -/
theorem cubic_bound (hn : 4 ≤ n) (hb : ∀ i, ‖b i‖ = 1) (hp : u = parameter b)
    (hu : 1 ≤ u) (hun : u < n) (he : 0 < epsilon b u)
    {l : Fin 4 ↪ Fin n} {θ : Fin 4 → ℝ} (h : Bounds l (cubic n u q) θ) :
    |B b u q| ≤ cost θ (√(1-chi b u^2)) (chi b u) := by
  obtain ⟨ha,hb'⟩ := decompose b hn hb hp he
  have inv := cubic_invariant n u q
  have h₂ : (2:ℝ) < n := by exact_mod_cast (show 2 < n by omega)
  have h₀ := tensor_bound l h₂ inv ha ha ha h.EEE (h.nonneg 0)
  have h₁ := tensor_bound l h₂ inv ha ha hb' h.EEL (h.nonneg 1)
  have h₂' := tensor_bound l h₂ inv ha hb' hb' h.ELL (h.nonneg 2)
  have h₃ := tensor_bound l h₂ inv hb' hb' hb' h.LLL (h.nonneg 3)
  have e := expand (u := u) (q := q) (edges b u-star (edges b u)) (star (edges b u))
  rw [sub_add_cancel] at e
  rw [B_eq b (by omega) hu hun,e,cost,abs_le]
  constructor <;> linarith only [(abs_le.mp h₀).1,(abs_le.mp h₀).2,(abs_le.mp h₁).1,
    (abs_le.mp h₁).2,(abs_le.mp h₂').1,(abs_le.mp h₂').2,(abs_le.mp h₃).1,(abs_le.mp h₃).2]

end SphericalCovering.ChartGaussian.Direct.Fallback
