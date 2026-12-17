import ProjectedCounting.Walsh

/-! Evaluate binary quadratic character sums by restricting to a single affine
slice at each step. The finite sets represent affine solution spaces extensionally. -/
namespace ProjectedCounting
open scoped Classical
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module Bit V]

theorem twice (x : V) : x+x = 0 := by
  calc
    _ = ((1:Bit)+1) • x := by rw [add_smul, one_smul]
    _ = _ := by rw [CharTwo.add_self_eq_zero, zero_smul]

def Flat (s : Finset V) : Prop := ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x + (y+z) ∈ s

omit [Module Bit V] in
theorem flat_univ [Fintype V] : Flat (Finset.univ : Finset V) := by
  intro x _ y _ z _; exact Finset.mem_univ _

omit [Module Bit V] in
private theorem affine_delta (g : V → Bit) (hg : DegreeLE 1 g) (v x y : V) :
    g (x+v) - g x = g (y+v) - g y := hg v x y

private theorem flat_zero (s : Finset V) (hs : Flat s) (g : V → Bit) (hg : DegreeLE 1 g) :
    Flat (s.filter fun x => g x = 0) := by
  intro x hx y hy z hz
  obtain ⟨hx, ax⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy, ay⟩ := Finset.mem_filter.mp hy
  obtain ⟨hz, az⟩ := Finset.mem_filter.mp hz
  refine Finset.mem_filter.mpr ⟨hs x hx y hy z hz, ?_⟩
  simpa [ax, ay, az, ← add_assoc y y z, twice y] using affine_delta g hg (y+z) x y

private theorem half (s : Finset V) (hs : Flat s) (g : V → Bit) (hg : DegreeLE 1 g)
    (hn : ∃ x ∈ s, g x ≠ 0) : 2 * (s.filter fun x => g x = 0).card ≤ s.card := by
  obtain ⟨u,hu,hnu⟩ := hn
  by_cases ha : ∃ x ∈ s, g x = 0
  · obtain ⟨v,hv,hz⟩ := ha
    have hi : (s.filter fun x => g x = 0).card ≤ (s.filter fun x => ¬g x = 0).card := by
      apply Finset.card_le_card_of_injOn (fun x => x + (v+u))
      · intro x hx
        obtain ⟨hx,hm⟩ := Finset.mem_filter.mp hx
        refine Finset.mem_filter.mpr ⟨hs x hx v hv u hu, ?_⟩
        have e := affine_delta g hg (v+u) x v
        simp only [hm, hz, ← add_assoc v v u, twice, zero_add, sub_zero] at e
        exact e ▸ hnu
      · exact fun _ _ _ _ he => add_right_cancel he
    have := Finset.card_filter_add_card_filter_not (s := s) (fun x => g x = 0)
    omega
  · push Not at ha
    rw [Finset.filter_eq_empty_iff.mpr ha, Finset.card_empty, mul_zero]
    exact Nat.zero_le _

def Pivot (f : V → Bit) (s : Finset V) (h : V) : Prop :=
  (∀ x ∈ s, x+h ∈ s) ∧ ∃ x ∈ s, delta f h x ≠ 0

private theorem cancel_slice (f : V → Bit) (s : Finset V) (h : V) (hp : Pivot f s h) :
    (∑ x ∈ s with delta f h x = 0, sign (f x)) = ∑ x ∈ s, sign (f x) := by
  let p := fun x => delta f h x = 0
  have inv (x : V) : x+h+h = x := by rw [add_assoc, twice, add_zero]
  have hz : (∑ x ∈ s with ¬p x, sign (f x)) = 0 := by
    apply Finset.sum_involution (fun x _ => x+h)
    · intro x hx
      have hn : f (x+h) ≠ f x := sub_ne_zero.mp (Finset.mem_filter.mp hx).2
      rcases bit_cases (f x) with ax|ax <;> rcases bit_cases (f (x+h)) with bx|bx <;>
        simp_all only [sign_zero, sign_one, ne_eq, neg_add_cancel, add_neg_cancel, not_true_eq_false]
    · intro x hx _ he
      exact (Finset.mem_filter.mp hx).2 (by simp [p, delta, he])
    · intro x hx
      obtain ⟨hx,hn⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨hp.1 x hx, ?_⟩
      simpa only [p, delta, inv, sub_eq_zero, eq_comm] using hn
    · exact fun x _ => inv x
  simpa only [hz, add_zero] using Finset.sum_filter_add_sum_filter_not s p (fun x => sign (f x))

/-- In the absence of a pivot the sign is constant (or the flat is empty). -/
def constantSum (f : V → Bit) (s : Finset V) : ℚ :=
  if ∃ x ∈ s, f x = 0 then s.card else -(s.card : ℚ)

omit [Module Bit V] [AddCommGroup V] in
private theorem constant_correct (f : V → Bit) (s : Finset V)
    (hc : ∀ x ∈ s, ∀ y ∈ s, f x = f y) : constantSum f s = ∑ x ∈ s, sign (f x) := by
  unfold constantSum
  split
  next h =>
    obtain ⟨x,hx,he⟩ := h
    have h1 : ∀ y ∈ s, sign (f y) = 1 := fun y hy => by rw [hc y hy x hx, he, sign_zero]
    rw [Finset.sum_congr rfl h1]; simp
  next h =>
    push Not at h
    have h1 : ∀ y ∈ s, sign (f y) = -1 := fun y hy => by simp [sign, h y hy]
    rw [Finset.sum_congr rfl h1]; simp

/-- One recursive call per dimension, no branching into two lower-dimensional sums. -/
def eliminate (f : V → Bit) : ℕ → Finset V → ℚ
  | 0, s => constantSum f s
  | n+1, s => if hp : ∃ h, Pivot f s h then
      eliminate f n (s.filter fun x => delta f hp.choose x = 0) else constantSum f s

theorem eliminate_correct (f : V → Bit) (hf : DegreeLE 2 f) (n : ℕ) (s : Finset V)
    (hs : Flat s) (hn : s.card ≤ 2^n) : eliminate f n s = ∑ x ∈ s, sign (f x) := by
  induction n generalizing s with
  | zero =>
    rw [eliminate]
    rw [pow_zero] at hn
    exact constant_correct f s (fun x hx y hy => congrArg f (Finset.card_le_one.mp hn x hx y hy))
  | succ n ih =>
    rw [eliminate]
    split
    next hp =>
      have he := hp.choose_spec
      have hh := half s hs _ (hf hp.choose) he.2
      rw [pow_succ] at hn
      exact (ih _ (flat_zero s hs _ (hf hp.choose)) (by omega)).trans (cancel_slice f s _ he)
    next hp =>
      apply constant_correct
      intro x hx y hy
      by_contra hne
      apply hp
      refine ⟨y+x, fun z hz => hs z hz y hy x hx, y, hy, ?_⟩
      simpa [delta, ← add_assoc y y x, twice, sub_ne_zero] using hne

variable [Fintype V]

def gauss (f : V → Bit) (s : Finset V) := eliminate f (Module.finrank Bit V) s

theorem gauss_correct (f : V → Bit) (hf : DegreeLE 2 f) (s : Finset V) (hs : Flat s) :
    gauss f s = ∑ x ∈ s, sign (f x) := by
  apply eliminate_correct f hf _ s hs
  have hc := Finset.card_le_univ s
  rwa [Module.card_eq_pow_finrank (K := Bit), ZMod.card] at hc

end
end ProjectedCounting
