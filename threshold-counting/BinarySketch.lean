module

public import BinaryPowers
public import MonoSketchClock
public import SketchCoordinates

@[expose] public section
namespace ThresholdCounting.BinaryPowers
open Counted Finset Sketch MonoSketch

variable {n d : ℕ} (c : Cube) (P : List (Monomial (Fin n))) (θ : ℚ)

/-- The unbounded digits are consumed once, before prefix search. -/
def preprocess : List (Monomial (Fin n)) → Counted (List (Monomial (Fin n)))
  | [] => ⟨[], 1⟩
  | m :: ms => do
    tick 2
    let p ← scan c m.powers
    let tail ← preprocess ms
    pure (⟨m.coeff, p⟩ :: tail)

lemma preprocess_val : (preprocess c P).val = P.map (normalize c) := by
  induction P with
  | nil => rfl
  | cons m ms ih => simp only [preprocess, bind_val, pure_val, scan_val, ih, List.map_cons, normalize]

def digits (P : List (Monomial (Fin n))) := (P.map fun m => 1 + size m.powers).sum

lemma preprocess_cost : (preprocess c P).cost ≤ 1 + 32 * digits P ^ 2 := by
  induction P with
  | nil => simp [digits, preprocess]
  | cons m ms ih =>
    have h := scan_cost c m.powers
    have he : digits (m :: ms) = 1 + size m.powers + digits ms := rfl
    simp only [preprocess, bind_cost, pure_cost, tick_cost, he]
    nlinarith

private lemma sum_get {α β : Type} [AddCommMonoid β] (l : List α) (f : α → β) :
    (∑ i : Fin l.length, f (l.get i)) = (l.map f).sum := by
  rw [← List.sum_ofFn]
  change (List.ofFn (f ∘ l.get)).sum = _
  rw [← List.map_ofFn, List.ofFn_get]

lemma sign_preserved : signOf c (preprocess c P).val θ = signOf c P θ := by
  funext x
  have e : Sketch.score c (preprocess c P).val x = Sketch.score c P x := by
    rw [preprocess_val]
    unfold Sketch.score
    rw [sum_get (P.map (normalize c)) (fun m => m.value c x), sum_get P (fun m => m.value c x)]
    simp only [List.map_map, Function.comp_def, BinaryPowers.value]
  rw [signOf, signOf, e]

lemma size_le_prepared (τ : ℚ) : msize (preprocess c P).val θ τ ≤ msize P θ τ := by
  let cells := fun m : Monomial (Fin n) => 1 + m.powerSize + scalarBits m.coeff
  have h (l : List (Monomial (Fin n))) : mA0 l = (l.map cells).sum := sum_get l cells
  have hm : mA0 (preprocess c P).val ≤ mA0 P := by
    rw [preprocess_val, h, h, List.map_map]
    exact List.sum_map_mono _ _ _ fun m _ =>
      Nat.add_le_add_right (Nat.add_le_add_left (powerSize_le c m) _) _
  unfold msize mL
  omega

lemma support_prepared (hd : ∀ m ∈ P, (m.support c).card ≤ d) :
    ∀ m ∈ (preprocess c P).val, (m.support c).card ≤ d := by
  rw [preprocess_val]
  intro m hm
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
  rw [support]; exact hd q hq

variable (hd : ∀ m ∈ P, (m.support c).card ≤ d) {τ : ℚ} (hτ : 0 < τ)

def poweredSketch (hd : ∀ m ∈ P, (m.support c).card ≤ d) (hτ : 0 < τ) : Counted (List (Row n)) :=
  let g := preprocess c P
  let out := cmsketch c g.val θ (support_prepared c P hd) hτ
  ⟨out.val, g.cost + out.cost⟩

/-- The promise mentions the original comparison only. The decoder is a
function of exactly `B.length` answers, including when this number is zero. -/
theorem poweredSketch_spec (X Y : Finset (Fin n → Bool)) (δ : ℝ) (r : ℕ)
    (promise : Promise c P θ τ X Y δ r) :
    let out := poweredSketch c P θ hd hτ
    let B := out.val
    let f := signOf c P θ
    Reduced B ∧ (∀ z, Ker B z ↔ ∀ x, f (sh x z) = f x) ∧
    (∀ x, Coordinates.decoder B f (Coordinates.answers B x) = f x) ∧
    (∀ (M : Type) [Fintype M] (Q : M → Fin n → Bool),
      (∀ x y, (∀ m, dotZ (Q m) x = dotZ (Q m) y) → f x = f y) →
      B.length ≤ Fintype.card M ∧ 2 ^ B.length ≤
        (univ.image fun x : Fin n → Bool => fun m => dotZ (Q m) x).card) ∧
    (∀ (m : ℕ) (A : Matrix (Fin m) (Fin n) (ZMod 2)),
      (∀ x y : Fin n → Bool, A.mulVec (fun i => if x i then 1 else 0) =
        A.mulVec (fun i => if y i then 1 else 0) → f x = f y) → B.length ≤ A.rank) ∧
    out.cost ≤ 1 + 32 * digits P ^ 2 + msize P θ τ ^ mSketchExpo d := by
  have p : Promise c (preprocess c P).val θ τ X Y δ r := by
    refine ⟨promise.density, promise.representations, ?_, promise.tolerance⟩
    rw [sign_preserved]; exact promise.rank
  obtain ⟨⟨hred,hker,-,-,hmin,hrank⟩,hv,hc⟩ := monomial_parity_sketch_bit_cost c
    (preprocess c P).val θ (support_prepared c P hd) hτ X Y δ r p
  replace hc := hc.trans (Nat.pow_le_pow_left (size_le_prepared c P θ τ) _)
  simp only [sign_preserved] at hker hmin hrank
  dsimp only [poweredSketch]
  rw [hv]
  exact ⟨hred,hker,Coordinates.decoder_answers _ _ hred (fun z => (hker z).mp),
    hmin,hrank,Nat.add_le_add (preprocess_cost c P) hc⟩

#print axioms sign_preserved
#print axioms poweredSketch_spec
end ThresholdCounting.BinaryPowers
