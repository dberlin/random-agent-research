module
public import TableBasisRead

@[expose] public section
namespace ThresholdCounting.Close45.Basis
open Counted Finset Sketch Mixed.LabelTape

variable {n d : ℕ} {J : Type} [Fintype J]
    (T : J → RationalTable (fun _ : Fin n => Bool) d) (θ : ℚ) (jo : ProductPanel.Order J)
    {τ : ℚ} (ht : 0 < τ)

def output : Counted (List Record) := publish (crsketch T θ jo τ ht)

/-- The literal table input of Theorem 1 uses the same basis tape as the
binary exponent input. Neither the rank witness nor a mean oracle is supplied. -/
theorem printed (X Y : Finset (Fin n → Bool)) (δ : ℝ) (r : ℕ)
    (h : RPromise T θ τ X Y δ r) :
    let z := output T θ jo ht
    let f := rsignOf T θ
    z.cost ≤ rsize T θ jo τ ^ (rSketchExpo d + 16) ∧
    z.val.length ≤ n ∧
    (∀ row ∈ z.val, row.1 < n ∧ row.2.length = n) ∧
    (∀ x : Fin n → Bool, (answer T θ jo z.val (replies z.val x)).val = decide (θ ≤ rscore T x)) ∧
    (∀ bits, (answer T θ jo z.val bits).cost ≤ rL T θ jo ^ 40) ∧
    (∀ (M : Type) [Fintype M] (Q : M → Fin n → Bool),
      (∀ x y, (∀ m, dotZ (Q m) x = dotZ (Q m) y) → f x = f y) →
      z.val.length ≤ Fintype.card M ∧ 2 ^ z.val.length ≤
        (univ.image fun x : Fin n → Bool => fun m => dotZ (Q m) x).card) ∧
    (∀ (m : ℕ) (A : Matrix (Fin m) (Fin n) (ZMod 2)),
      (∀ x y : Fin n → Bool, A.mulVec (fun i => if x i then 1 else 0) =
        A.mulVec (fun i => if y i then 1 else 0) → f x = f y) → z.val.length ≤ A.rank) := by
  intro z f
  obtain ⟨⟨red,_,_,pin,minim,rank⟩,val,cost⟩ := parity_sketch_bit_cost T θ jo ht X Y δ r h
  have tape : z.val = (rsketch T θ jo τ ht).map encode := by
    rw [← val]
    exact publish_val _
  have len : z.val.length = (rsketch T θ jo τ ht).length := by rw [tape,List.length_map]
  have short := len.trans_le red.length_le
  have pos : 1 ≤ rSketchExpo d := Nat.mul_pos (by decide : 0 < 981020) Nat.one_le_two_pow
  have reduced : Reduced (crsketch T θ jo τ ht).val := by rw [val]; exact red
  refine ⟨publish_cost _ (rsize_two T θ jo τ) (rn_le T θ jo τ) reduced pos cost,
    short,?_,?_,fun bits => answer_cost T θ jo _ bits short,?_,?_⟩
  · intro row mem
    rw [tape] at mem
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp mem
    exact ⟨p.1.isLt,List.length_ofFn⟩
  · intro x
    rw [tape]
    exact answer_val T θ jo _ pin x
  · rw [len]
    exact minim
  · rw [len]
    exact rank

end ThresholdCounting.Close45.Basis
