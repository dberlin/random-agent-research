module

public import PromiseSuffixDyadic
public import LegalAlphabet
public import SliceGap

@[expose] public section
noncomputable section
namespace PartialComposition.Suffix
open Finset Unbounded Real
open scoped Classical
variable {ι : Type} [Fintype ι] {J : ι → Type} [∀ i, Fintype (J i)]
  {g : (i : ι) → Promise (Cube (J i))} {f : Promise (Cube ι)} {φ : Cube ι → ℝ}
  {k : ℕ → ℕ} {C : ℝ}

def suffixCharge : ℝ := 120000 * 3^8 * (π*(4*3^36))

/-- The cumulative witness ceiling in actual composition degree. The
outer function may be partial. G need not include empty dyadic bins. -/
theorem cumulative (test : Test f φ) (both : ∀ i, Nonconstant (g i))
    (b : ι → ℕ) (G : Finset ℕ) (cp : 0 < C)
    (cheap : ∀ i, dyad (b i) ≤ C * udeg (ordinary (J i)) (g i) (1/3))
    (req : ∀ j ∈ G, Requires φ (univ.filter fun i => j ≤ b i) (k j)) :
    ∑ j ∈ G, dyad j * k j ≤ suffixCharge * C * degree (blocks J) (composition f g) * sqrt G.card := by
  obtain ⟨p,h⟩ := optimal (blocks J) (composition f g)
  let v := fun i => dyad (b i)
  have vp (i) : 0 < v i := dyad_pos _
  obtain ⟨T,P,clock,tensor,unit,high⟩ := signed_tensor test vp both h
  let L := C * (π*(4*3^36))
  have lp : 0 ≤ L := by unfold L; positivity
  have cap (i) : |T i * v i / 2| ≤ L := by
    have tp := (clock i).1
    have pos := vp i
    rw [abs_of_pos (by positivity : 0 < T i * v i / 2)]
    apply le_trans (show T i * v i / 2 ≤ T i * v i by nlinarith only [mul_pos tp pos])
    apply (mul_le_mul_of_nonneg_left (cheap i) tp.le).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (clock i).2 cp.le
  obtain ⟨F,cert⟩ := complex_tensor tensor φ lp cap
  have law (j) (hj : j ∈ G) : Requires φ (univ.filter fun i => dyad j ≤ v i) (k j) := by
    simp only [v,dyad_le]
    exact req _ hj
  apply (dyadic_budget cert unit (by positivity) high vp G law).trans_eq
  unfold L suffixCharge
  push_cast
  ring

/-- For total blocks the price comparison is automatic, with no rounded
price hypothesis and no symmetry or totality hypothesis on the outer. -/
theorem total_cumulative (test : Test f φ) (both : ∀ i, Nonconstant (g i))
    (total : ∀ i x, ∃ w, g i x = some w)
    (G : Finset ℕ) (req : ∀ j ∈ G,
      Requires φ (univ.filter fun i => j ≤ Nat.log 2 (bdeg (g i))) (k j)) :
    ∑ j ∈ G, dyad j * k j ≤ suffixCharge * degree (blocks J) (composition f g) * sqrt G.card := by
  have cp : 0 < (1:ℝ) := zero_lt_one
  have cheap (i) : dyad (Nat.log 2 (bdeg (g i))) ≤ 1 * (udeg (ordinary (J i)) (g i) (1/3):ℝ) := by
    rw [one_mul,dyad]
    exact_mod_cast (Nat.pow_log_le_self 2 (bdeg_pos (both i)).ne').trans (LegalProduct.total_bound (total i))
  simpa only [mul_one] using cumulative test both _ G cp cheap req

end PartialComposition.Suffix
