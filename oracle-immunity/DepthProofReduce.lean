module
public import DepthProofFiber

@[expose] public section
noncomputable section
namespace Oracle.PH.Depth
open Finset
open scoped Classical
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Collapse one layer without changing any of the upper fan-ins or the root. -/
theorem layer {r w d : ℕ} {p : ι → Cell κ → ℝ} {a : ℝ} {b : Bool} {f : TestFn (ι × κ)}
    (hp : ∀ i c, 0 ≤ p i c) (hn : ∀ i, ∑ c, p i c = 1)
    (hsw : Switchable p r a) (ha : 0 ≤ a) (har : r*a ≤ 1/8)
    (hf : Thin w r (d+1) b f) :
    mass (wt p) (fun x => ¬ Thin w r d b (fun z => f (expose x z))) ≤
      (w:ℝ)^(d+1) * δ (r+1) := by
  have hwt := pos p hp
  induction d generalizing b f with
  | zero =>
    obtain ⟨n,hlen,g,hg,he⟩ := hf
    let P (i : Fin n) (x : Rest ι κ) := ¬ Cert r (!(!b)) (fun z => g i (expose x z))
    refine (mass_union hwt univ P ?_ (fun i _ => switching hp hn hsw ha har (hg i) r)).trans ?_
    · intro x hx
      by_contra! hu
      apply hx
      change Cert r b _
      intro z hz
      obtain ⟨i,hi⟩ := (he _).mp hz
      have h : Cert r b (fun y => g i (expose x y)) := by simpa [P] using hu i (mem_univ _)
      obtain ⟨s,hs,hh⟩ := h z hi
      exact ⟨s,hs,fun y hy => (he _).mpr ⟨i,hh y hy⟩⟩
    · simp only [card_univ,Fintype.card_fin,zero_add,pow_one]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) (δpos _).le
  | succ d ih =>
    obtain ⟨n,hlen,g,hg,he⟩ := hf
    let P (i : Fin n) (x : Rest ι κ) := ¬ Thin w r d (!b) (fun z => g i (expose x z))
    refine (mass_union hwt univ P ?_ (fun i _ => ih (hg i))).trans ?_
    · intro x hx
      by_contra! hu
      exact hx ⟨n,hlen,fun i z => g i (expose x z),fun i => by simpa [P] using hu i (mem_univ _),
        fun z => he _⟩
    · rw [card_univ,Fintype.card_fin,pow_succ' _ (d+1),mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) (mul_nonneg (by positivity) (δpos _).le)

theorem projected_layer {r w d : ℕ} {τ : ℝ} {t : ι → κ → ℝ} {b : Bool}
    {f : TestFn (ι × κ)} (h : Small τ) (ht : ∀ i, Sparse τ (t i)) (hr : r*τ ≤ 1/4)
    (hf : Thin w r (d+1) b f) :
    mass (wt (fun i => kernel τ (t i))) (fun x => ¬ Thin w r d b (fun z => f (expose x z))) ≤
      (w:ℝ)^(d+1) * δ (r+1) := by
  apply layer (fun i => kernel_pos h (ht i)) (fun _ => kernel_norm ..)
    (kernel_switchable h ht (by linarith : r*τ ≤ 1/2)) (by positivity) _ hf
  nlinarith only [mul_le_mul_of_nonneg_right hr h.lo.le,h.hi]

#print axioms projected_layer
end Oracle.PH.Depth
end
