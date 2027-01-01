module

public import FaceRoundPad

@[expose] public section
noncomputable section
namespace PachSelection.GramLift.Rounding
open Finset
variable {ι : Type} [Fintype ι] {p : ι → ℝ} {m q : ℕ} {X : ι → ι → ℝ} {E : Expect ι}

lemma Law.constant (h : Law m p E) (c : ℝ) : E (fun _ => c) = c := by
  apply le_antisymm (h.upper _ c fun _ _ => le_rfl)
  have hh := h.upper (-(fun _ => c)) (-c) (fun _ _ => le_rfl)
  rwa [map_neg,neg_le_neg_iff] at hh

lemma Law.linear (h : Law m p E) (L : (ι → ℝ) →ₗ[ℝ] ℝ) : E L = L p := by
  classical
  have he (x : ι → ℝ) : L x = ∑ i, L (oneAt i)*x i := by
    have hs : (∑ i, x i • oneAt i) = x := by
      funext j; simp [Finset.sum_apply,oneAt,smul_eq_mul,mul_ite]
    refine (congrArg L hs.symm).trans ?_
    rw [map_sum]
    exact sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]
  refine Eq.trans (congrArg E (funext he)) ?_
  rw [map_total E univ (fun i z => L (oneAt i)*z i),he p]
  exact sum_congr rfl fun i _ => by rw [map_factor,h.mean]

lemma second (E : Expect ι) (p : ι → ℝ) (X : ι → ι → ℝ) :
    E (fun z => bilinear X z z) = bilinear X p p-loss X p E := by
  have hf (v : ι → ℝ) : bilinear X v v = ∑ i, ∑ j, X i j*(v i*v j) := by
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp only [hf,loss]
  rw [map_total E univ (fun i z => ∑ j, X i j*(z i*z j)),← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [map_total E univ (fun j z => X i j*(z i*z j)),← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by rw [map_factor,defect]; ring

lemma Law.expected (h : Law m p E) (X : ι → ι → ℝ) (L : (ι → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) :
    E (quadratic X L c) = quadratic X L c p-loss X p E := by
  have he : quadratic X L c = ((fun _ => c)+(L : (ι → ℝ) → ℝ))+(fun x => bilinear X x x) := rfl
  rw [he,map_add,map_add,h.constant,h.linear,second E p,Pi.add_apply,Pi.add_apply]; ring

theorem quadratic_round {b P : ℝ} (hp : Feasible m p) (hm : m ≤ q) (hq : 2 ≤ q) (hb : 0 ≤ b)
    (hs : ∀ i j, X i j = X j i) (hd : ∀ i, X i i = 0)
    (hX : ∀ I : Finset ι, I.card ≤ q → (∀ i ∈ I, ∀ j ∈ I, 0 ≤ X i j) → mass X I ≤ b*I.card)
    (L : (ι → ℝ) →ₗ[ℝ] ℝ) (c : ℝ)
    (hP : ∀ z, Feasible m z → (∀ k, z k = 0 ∨ z k = 1) → quadratic X L c z ≤ P) :
    quadratic X L c p ≤ P+12*b := by
  classical
  obtain ⟨y,hy,hmax⟩ := quadratic_max hp X L c
  apply (hmax _ hp).trans
  rcases eq_empty_or_nonempty (fractional y) with he|he
  · exact (hP y hy fun i => hy.boundary (by simp [he])).trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨r,hr,hr',ht⟩ := hy.fractional_mass he
  have hc := negative_at_max hs hy hmax
  have hn (i) (hi : i ∈ fractional y) (j) (hj : j ∈ fractional y) := hc.nonneg hs hd hi hj
  have hh := block_test (fractional y) hn hX
  obtain ⟨E,hE⟩ := dependent_round ht
  have hl := hE.twelve ht hr (hr'.trans hm) hq hb hh (fun i j => hs i.val j.val) (fun i => hd i.val)
    (fun i j => hn _ i.property _ j.property) hc.restrict
  obtain ⟨L',c',heq⟩ := restrict_quadratic hs L c y
  have ha := hE.upper (quadratic (blockOf X (fractional y)) L' c') P (fun z hz => by
    rw [← heq]
    have hf := hy.replace_outcome ht hz
    exact hP _ hf.1 hf.2.1)
  rw [hE.expected,← heq,replace_self] at ha
  linarith only [ha,hl]

end PachSelection.GramLift.Rounding
