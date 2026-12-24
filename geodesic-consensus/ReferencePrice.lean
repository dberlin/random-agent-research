module

public import Reference
public import SplitMixture

@[expose] public section
namespace GeodesicConsensus.Reference
open Finset Equiv
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Conditional on the actual start, all compatible relabellings have equal weight. -/
def given (S s : Word I) (σ : Perm I) : ℝ :=
  if S ∘ σ = s then ((atVertex S s).card : ℝ)⁻¹ else 0

def conditional (S : Word I) (g : Perm I → ℝ) (s : Word I) := ∑ σ, given S s σ * g σ

lemma conditional_eq (S s : Word I) (g : Perm I → ℝ) :
    conditional S g s = (∑ σ ∈ atVertex S s, g σ) / (atVertex S s).card := by
  simp only [conditional,given,ite_mul,zero_mul,← sum_filter,← mul_sum,atVertex]
  rw [div_eq_mul_inv,mul_comm]

lemma given_mass (S : Word I) (τ : Perm I) : ∑ σ, given S (S ∘ τ) σ = 1 := by
  have ne : (atVertex S (S ∘ τ)).Nonempty := ⟨τ,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have p : ((atVertex S (S ∘ τ)).card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr ne).ne'
  simpa [conditional,p] using conditional_eq S (S ∘ τ) (fun _ => 1)

/-- Summing the conditional means over starts with their actual multiplicities
    restores the original experiment. Empty fibres contribute zero. -/
lemma recover (S : Word I) (g : Perm I → ℝ) :
    orbitSum (conditional S g) S = ∑ σ, g σ := by
  rw [orbitSum,← sum_fiberwise' univ (fun σ : Perm I => S ∘ σ) (conditional S g),
    ← sum_fiberwise univ (fun σ : Perm I => S ∘ σ) g]
  refine sum_congr rfl fun s _ => ?_
  change (∑ _σ ∈ atVertex S s, conditional S g s) = ∑ σ ∈ atVertex S s, g σ
  rw [sum_const,nsmul_eq_mul,conditional_eq]
  by_cases h : atVertex S s = ∅
  · simp [h]
  · have p : ((atVertex S s).card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr (nonempty_iff_ne_empty.mpr h)).ne'
    rw [mul_comm,div_mul_cancel₀ _ p]

/-- The red set is chosen from the observed vertex, not the hidden start. -/
structure Turn (S : Word I) where
  Y : Word I
  b : Bool
  red : (y : Word I) → Finset (Sites y b)
  left : 0 < ones (splitWord S Y b)
  right : ones (splitWord S Y b) < Fintype.card (Sites Y b)

variable {S : Word I}

namespace Turn

def k (t : Turn S) := ones (splitWord S t.Y t.b)
def q (t : Turn S) := Fintype.card (Sites t.Y t.b)
def h (t : Turn S) := min t.k (t.q - t.k)
def scale (t : Turn S) := Real.sqrt t.h

omit [DecidableEq I] in
lemma scale_pos (t : Turn S) : 0 < t.scale :=
  Real.sqrt_pos.mpr (Nat.cast_pos.mpr (lt_min t.left (Nat.sub_pos_of_lt t.right)))

def price (t : Turn S) (σ : Perm I) : ℝ :=
  Split.variation (t.red (t.Y ∘ σ)) t.k (splitWord (S ∘ σ) (t.Y ∘ σ) t.b)

def charge (t : Turn S) := conditional S t.price

/-- The boundary atom with the factor from the absolute first moment. -/
def atom (t : Turn S) (y : Word I) : ℝ :=
  let K := (t.red y).card
  let l := t.k * K / t.q
  2 * ((K : ℝ) - l) * ((t.k : ℝ) - l) *
    (K.choose l * ((t.q-K).choose (t.k-l) : ℝ)) /
    (t.k * ((t.q : ℝ) - t.k)) / t.q.choose t.k

lemma size (t : Turn S) {y : Word I} {σ : Perm I} (hs : σ ∈ atVertex t.Y y) :
    Fintype.card (Sites y t.b) = t.q := by
  have eq := (mem_filter.mp hs).2
  apply Fintype.card_congr
  exact σ.subtypeEquiv fun i => by
    change y i = t.b ↔ (t.Y ∘ σ) i = t.b
    rw [eq]

lemma fibre (t : Turn S) (y : Word I) (g : ℝ → ℝ) :
    ∑ σ ∈ atVertex t.Y y, g (t.price σ) = (atVertex t.Y y).card *
      layerMean t.k (fun x => g (Split.variation (t.red y) t.k x)) := by
  refine Eq.trans ?_ (uniform_split S t.Y y t.b (fun x => g (Split.variation (t.red y) t.k x)))
  refine sum_congr rfl fun σ hs => ?_
  unfold price
  rw [(mem_filter.mp hs).2]

end Turn

/-- Exact finite mean, now averaged over physical starts rather than over
    a hypothetical uniform split of a fixed candidate population. -/
theorem mean_price (t : Turn S) : layerMean (ones S) t.charge = layerMean (ones t.Y) t.atom := by
  have pos : (0 : ℝ) < Fintype.card (Perm I) := by positivity
  apply mul_left_cancel₀ pos.ne'
  rw [← orbit_identity t.charge (rfl : ones S = _),← orbit_identity t.atom (rfl : ones t.Y = _),
    Turn.charge,recover,orbitSum,← sum_fiberwise univ (fun σ : Perm I => t.Y ∘ σ) t.price,
    ← sum_fiberwise' univ (fun σ : Perm I => t.Y ∘ σ) t.atom]
  refine sum_congr rfl fun y _ => ?_
  change (∑ σ ∈ atVertex t.Y y, t.price σ) = ∑ _σ ∈ atVertex t.Y y, t.atom y
  rcases (atVertex t.Y y).eq_empty_or_nonempty with empty|⟨σ,hs⟩
  · simp [empty]
  have sz := t.size hs
  have hp : 0 < Fintype.card (Sites y t.b) := by rw [sz]; exact t.left.trans t.right
  have eq := Split.mean_variation (t.red y) t.k hp
  simp only [sz] at eq
  have fibre : (∑ σ ∈ atVertex t.Y y, t.price σ) =
      (atVertex t.Y y).card * layerMean t.k (Split.variation (t.red y) t.k) := t.fibre y id
  rw [sum_const,nsmul_eq_mul,fibre]
  exact congrArg (fun z : ℝ => (atVertex t.Y y).card * z) eq

theorem exp_price (t : Turn S) : (∑ σ, Real.exp ((t.scale * t.price σ)^2 / 4)) ≤
    (Fintype.card (Perm I) : ℝ) * 2 := by
  let g := fun x : ℝ => Real.exp ((t.scale*x)^2 / 4)
  have bound (y : Word I) : (∑ σ ∈ atVertex t.Y y, g (t.price σ)) ≤ ∑ _σ ∈ atVertex t.Y y, (2:ℝ) := by
    rcases (atVertex t.Y y).eq_empty_or_nonempty with empty|⟨σ,hs⟩
    · simp [empty]
    have sz := t.size hs
    have lt : t.k < Fintype.card (Sites y t.b) := by rw [sz]; exact t.right
    have e := Split.exp_variation (t.red y) (show 0 < t.k from t.left) lt
    simp only [sz] at e
    rw [t.fibre,sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    simpa only [g,Turn.scale,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),Turn.h] using e
  have b := sum_le_sum (s := univ) fun y _ => bound y
  unfold atVertex at b
  rw [sum_fiberwise,sum_fiberwise] at b
  simpa only [sum_const,card_univ,nsmul_eq_mul] using b

/-- The actual start layer, with any finite list of turns (including repeats
    and the empty list). No conditional uniformity premise is needed. -/
theorem exp_bill {J : Type} [Fintype J] (t : J → Turn S) (R : Word I → ℝ)
    (cost : ∀ s ∈ layer I (ones S), 0 ≤ R s ∧ R s ≤ ∑ j, (t j).charge s) :
    layerMean (ones S) (fun s => Real.exp (R s ^ 2 / (4 * (∑ j, (t j).scale⁻¹)^2))) ≤ 2 := by
  let N : ℝ := Fintype.card (Perm I)
  have pos : 0 < N := by unfold N; positivity
  let μ := fun _ : Perm I => N⁻¹
  let p := fun (_ : J) (τ : Perm I) => given S (S ∘ τ)
  let v := fun j σ => (t j).scale * (t j).price σ
  have total : ∑ σ, μ σ = 1 := by
    rw [show (∑ σ, μ σ) = N*N⁻¹ by simp [μ,N],mul_inv_cancel₀ pos.ne']
  have moment (j : J) : (∑ τ, μ τ * ∑ σ, p j τ σ * Real.exp (v j σ ^ 2 / 4)) ≤ 2 := by
    unfold μ
    rw [← mul_sum,inv_mul_le_iff₀ pos]
    exact (recover S (fun σ => Real.exp (v j σ ^ 2 / 4))).le.trans (exp_price (t j))
  have paid (τ : Perm I) : 0 ≤ R (S ∘ τ) ∧ R (S ∘ τ) ≤ ∑ j, (t j).scale⁻¹ * ∑ σ, p j τ σ * v j σ := by
    have h := cost (S ∘ τ) (mem_layer.mpr (Equiv.sum_comp τ (fun i => (S i).toNat)))
    refine ⟨h.1,h.2.trans_eq (sum_congr rfl fun j _ => ?_)⟩
    rw [mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    unfold v p
    rw [mul_left_comm (t j).scale⁻¹,inv_mul_cancel_left₀ (t j).scale_pos.ne']
  have agg := Split.aggregate (X := fun _ => Perm I) (fun _ => univ) μ p v
    (fun j => (t j).scale⁻¹) (fun τ => R (S ∘ τ)) (fun _ => (inv_pos.mpr pos).le) total
    (fun j => inv_pos.mpr (t j).scale_pos) (by intros; unfold p given; split <;> positivity)
    (fun _ τ => given_mass S τ) moment paid
  let g := fun s => Real.exp (R s ^ 2 / (4 * (∑ j, (t j).scale⁻¹)^2))
  unfold μ at agg
  rw [← mul_sum] at agg
  change N⁻¹ * orbitSum g S ≤ 2 at agg
  rw [orbit_identity g (rfl : ones S = _),inv_mul_cancel_left₀ pos.ne'] at agg
  exact agg

end
end GeodesicConsensus.Reference
