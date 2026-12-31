module
public import BinaryBasisRead

@[expose] public section
namespace ThresholdCounting.BinaryPowers.Basis
open Counted Finset Sketch MonoSketch Mixed.LabelTape

private theorem parse_price {X m : ℕ} (big : 2 ≤ X) (len : m ≤ X) :
    1 + 32*m^2 ≤ X^8 := by
  have : Fact (2 ≤ X) := ⟨big⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw X 1 m 1 0 := ⟨by simpa using len⟩
  exact Pw.bound1 X _ big (by decide)

private theorem with_parser {X m A cost : ℕ} (big : 2 ≤ X) (len : m ≤ X) (pos : 1 ≤ A)
    (h : cost ≤ 1 + 32*m^2 + X^A) : cost ≤ X^(8+A) :=
  h.trans ((Nat.add_le_add_right (parse_price big len) _).trans
    (Mixed.pow_add_pow_le big (by decide) pos))

variable {n d : ℕ} (c : Cube) (P : List (Monomial (Fin n))) (θ : ℚ)
    (hd : ∀ m ∈ P, (m.support c).card ≤ d) {τ : ℚ} (ht : 0 < τ)

/-- The printed records are pivot addresses and actual length-n parity labels.
The density, rank and witnessing sets are not inputs. -/
def output : Counted (List Record) := publish (poweredSketch c P θ hd ht)

/-- Theorem 4 on the original binary exponents. Search and literal publication
are paid once. Each later decode uses the original comparison and the measured
answer bits from the published labels, with a separate precision-free charge. -/
theorem printed (X Y : Finset (Fin n → Bool)) (δ : ℝ) (r : ℕ)
    (h : Promise c P θ τ X Y δ r) :
    let z := output c P θ hd ht
    let f := signOf c P θ
    z.cost ≤ msize P θ τ ^ (8 + mSketchExpo d + 16) ∧
    z.val.length ≤ n ∧
    (∀ row ∈ z.val, row.1 < n ∧ row.2.length = n) ∧
    (∀ x : Fin n → Bool, (answer c P θ hd z.val (replies z.val x)).val =
      decide (θ ≤ Sketch.score c P x)) ∧
    (∀ bits, (answer c P θ hd z.val bits).cost ≤ mL P θ ^ 112) ∧
    (∀ (M : Type) [Fintype M] (Q : M → Fin n → Bool),
      (∀ x y, (∀ m, dotZ (Q m) x = dotZ (Q m) y) → f x = f y) →
      z.val.length ≤ Fintype.card M ∧ 2 ^ z.val.length ≤
        (univ.image fun x : Fin n → Bool => fun m => dotZ (Q m) x).card) ∧
    (∀ (m : ℕ) (A : Matrix (Fin m) (Fin n) (ZMod 2)),
      (∀ x y : Fin n → Bool, A.mulVec (fun i => if x i then 1 else 0) =
        A.mulVec (fun i => if y i then 1 else 0) → f x = f y) → z.val.length ≤ A.rank) := by
  intro z f
  let run := poweredSketch c P θ hd ht
  obtain ⟨red,ker,_,minim,rank,fee⟩ := poweredSketch_spec c P θ hd ht X Y δ r h
  have tape : z.val = run.val.map encode := publish_val _
  have len : z.val.length = run.val.length := by rw [tape,List.length_map]
  have short := len.trans_le red.length_le
  have big := msize_two P θ τ
  have digitsBound : digits P ≤ msize P θ τ := (digits_le P).trans (by unfold msize mL; omega)
  have pos : 1 ≤ mSketchExpo d := Nat.mul_pos (by decide : 0 < 981020) Nat.one_le_two_pow
  have cost := with_parser big digitsBound pos fee
  refine ⟨publish_cost run big (mn_le P θ τ) red (pos.trans (Nat.le_add_left _ 8)) cost,
    short,?_,?_,fun bits => answer_cost c P θ hd _ bits short,?_,?_⟩
  · intro row mem
    rw [tape] at mem
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp mem
    exact ⟨p.1.isLt,List.length_ofFn⟩
  · intro x
    rw [tape]
    exact answer_val c P θ hd _ red (fun v => (ker v).mp) x
  · rw [len]
    exact minim
  · rw [len]
    exact rank

end ThresholdCounting.BinaryPowers.Basis
