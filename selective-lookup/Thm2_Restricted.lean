module

public import Thm2_Prices
public import Lemma4
public import Lemma3Consequences

/-! Nonuniform descriptions: a certificate is needed only at a successful
transcript, with the scale's allowances for the rows and the hub labels. -/
@[expose] public section
namespace SelectiveLookup.Thm2.Prices
open Finset Filter CubeBound Thin Real
open scoped Classical NNReal
noncomputable section
variable {b B k : ℕ} (C : Circuit b B 4)

private theorem exact_cube (F : Finset (Fin B × Fin b)) (X : Addr b B) (Hub : ℕ → Finset ℕ)
    (P : Finset (Finset (Addr b B) × (Addr b B → Bool)))
    (hPmem : ∀ (Y : Word b → Bool), ∀ x ∈ cubeOf F X,
      (fiber C Hub (cubeOf F X) Y x,
        fun x' => decide (x' ∈ fiber C Hub (cubeOf F X) Y x) && C.eval (Y, x')) ∈ P)
    (hc : (freeRows F).card = k) (hk : 0 < k) (hs : (k : ℝ) ≤ lemma3Lambda * 2^b)
    (hh : hubTotal C Hub ≤ k) (hpool : ∀ a, ∑ i ∈ freeRows F, rowLaw F X i a ≤ 64 * k / 2^b)
    (hP : (P.card : ℝ) ≤ exp (lemma3Lambda * 2^b)) : cubeCorr C F X ≤ exp (-(k : ℝ)) := by
  have hne := Finset.card_pos.mp (show 0 < (freeRows F).card by omega)
  have : Nonempty {i // i ∈ freeRows F} := hne.to_subtype
  have hproj := cubeProj_mem F X
  obtain ⟨owner, howner⟩ : ∃ owner : (Word b → Bool) → ({i // i ∈ freeRows F} → Word b) →
      {p // p ∈ P}, ∀ g x, (owner g x).1 = (fiber C Hub (cubeOf F X) g (cubeProj F X x),
        fun x' => decide (x' ∈ fiber C Hub (cubeOf F X) g (cubeProj F X x)) && C.eval (g, x')) :=
    ⟨fun g x => ⟨_, hPmem g _ (hproj x)⟩, fun g x => rfl⟩
  have hself (g : Word b → Bool) (x : {i // i ∈ freeRows F} → Word b) :
      cubeProj F X x ∈ fiber C Hub (cubeOf F X) g (cubeProj F X x) :=
    self_mem_fiber C Hub _ g (hproj x)
  have hfst (g : Word b → Bool) (x : {i // i ∈ freeRows F} → Word b) :
      (owner g x).1.1 = fiber C Hub (cubeOf F X) g (cubeProj F X x) := by rw [howner]
  have hdet (g : Word b → Bool) (x x' : {i // i ∈ freeRows F} → Word b)
      (h : fiber C Hub (cubeOf F X) g (cubeProj F X x) =
        fiber C Hub (cubeOf F X) g (cubeProj F X x')) : owner g x = owner g x' :=
    Subtype.ext (by rw [howner, howner, h])
  have hev : ∀ g x, C.eval (g, cubeProj F X x) = (owner g x).1.2 (cubeProj F X x) := by
    intro g x
    rw [howner]
    simp only [hself g x, decide_true, Bool.true_and]
  have hmem : ∀ g x, owner g x ∈ univ.image (owner g) := fun g x =>
    mem_image_of_mem _ (mem_univ x)
  have hpart : ∀ g (j : {p // p ∈ P}), j ∈ univ.image (owner g) →
      ∀ x, x ∈ {x | cubeProj F X x ∈ j.1.1} ↔ owner g x = j := by
    intro g j hj x
    obtain ⟨x0, -, rfl⟩ := mem_image.1 hj
    change cubeProj F X x ∈ (owner g x0).1.1 ↔ _
    rw [hfst g x0]
    constructor
    · intro h
      exact hdet g x x0 (fiber_class C Hub _ g h)
    · intro h
      rw [← hfst g x0, ← h, hfst g x]
      exact hself g x
  have hK : ∀ g, (univ.image (owner g)).card ≤ 2 ^ hubTotal C Hub := fun g =>
    card_image_fiber_le C Hub (cubeOf F X) g (fun x => cubeProj F X x) (owner g) (hdet g)
  have hcI : Fintype.card {i // i ∈ freeRows F} = (freeRows F).card := Fintype.card_coe _
  have hp (a) : ∑ i : {i // i ∈ freeRows F}, rowLaw F X i.1 a ≤ 64 * k / 2^b :=
    (sum_coe_sort (freeRows F) (fun i => rowLaw F X i a)).trans_le (hpool a)
  have hl := lemma3Lambda_pos
  have key := lemma3 (fun i : {i // i ∈ freeRows F} => rowLaw F X i.1)
    (fun i a => rowLaw_nonneg F X i.1 a) (fun i => rowLaw_sum F X i.1)
    (by positivity : (0 : ℝ) ≤ 64 * k / 2^b) hp
    (fun j : {p // p ∈ P} => {x : {i // i ∈ freeRows F} → Word b | cubeProj F X x ∈ j.1.1})
    (fun (j : {p // p ∈ P}) (x : {i // i ∈ freeRows F} → Word b) => j.1.2 (cubeProj F X x))
    (fun g => univ.image (owner g)) owner hmem hpart hK
    (by positivity : 0 ≤ lemma3Lambda * 2^b) (by rw [Fintype.card_coe]; exact hP)
  rw [hcI, hc] at key
  rw [cubeCorr_eq_rowCorr]
  simp only [hev]
  exact key.trans (lemma3Bound_small hk (by positivity) hs hh (by positivity) le_rfl
    (by positivity) le_rfl)

variable (p : PinIx C → ℝ≥0) (d : ℕ → ℝ≥0)

/-- Only after the restriction has succeeded, and only for at most `k` hubs.
The allowance for the output uses `M^k+1`, not the actual free bit count. -/
def Restricted (q r k : ℕ) (t : ℝ) : Prop :=
  ∀ H : Finset ℕ, H ⊆ range (C.width 1) → H.card ≤ k →
    let v := clipped C p d H t
    ∀ X, Successful C v r k X →
    let leaf := (priceStrategy (wireKills C) v).leaf X
    let R := rows r k leaf
    Paths C H leaf X R (C.outputCost + log q + log (((2:ℝ)^b)^k + 1) + k * log 2 +
      ∑ e ∈ liveWires C leaf R, cost C p d H e)

set_option maxHeartbeats 1200000 in
theorem restricted_corr {r q : ℕ} {t : ℝ} (ht : 0 < t) (valid : Restricted C p d q r k t)
    {H : Finset ℕ} (sub : H ⊆ range (C.width 1)) (hh : H.card ≤ k)
    (hk : 0 < k) (hs : (k : ℝ) ≤ lemma3Lambda * 2^b)
    (budget : C.outputCost + log q + log (((2:ℝ)^b)^k + 1) + k * log 2 +
      k * (b : ℝ) / t ≤ lemma3Lambda * 2^b) :
    let v := clipped C p d H t
    C.corr ≤ ((univ.filter fun X => ¬ Successful C v r k X).card : ℝ) /
      Fintype.card (Addr b B) + exp (-(k : ℝ)) := by
  let v := clipped C p d H t
  let S := priceStrategy (wireKills C) v
  let bad := univ.filter fun X => ¬ Successful C v r k X
  have hgood (X) (hx : X ∉ bad) : cubeCorr C (Thin.free S r k X) X ≤ exp (-(k : ℝ)) := by
    have h : Successful C v r k X := by simpa [bad] using hx
    obtain ⟨P,hP,hm⟩ := valid H sub hh X h
    apply exact_cube C _ X (HubOf H) P hm h.1 hk hs ((hubTotal_le C H).trans hh) h.2.1
    refine hP.trans (exp_le_exp.mpr (le_trans ?_ budget))
    apply add_le_add le_rfl
    refine (live_cost C p d H ht (S.leaf X) (rows r k (S.leaf X))
      (fun i j hij => load_leaf_lt (wireKills C) v X i j hij)).trans ?_
    apply div_le_div_of_nonneg_right _ ht.le
    have hcard := Depth4.card_free_le (Thin.free S r k X)
    rw [h.1] at hcard
    exact_mod_cast hcard
  have hc := corr_le_bad_add C (fun _ : Unit => Thin.free S r k)
    (fun _ => Thin.consistent S r k) ((univ : Finset Unit) ×ˢ bad)
    (exp_pos (-(k : ℝ))).le (fun _ X h => hgood X (by simpa using h))
  simpa only [card_product, card_univ, Fintype.card_unit, one_mul, Nat.cast_one] using hc

#print axioms restricted_corr
end
end SelectiveLookup.Thm2.Prices
