module

public import MultiAnchorAlt

@[expose] public section
noncomputable section
namespace Anchor.Multi
open Classical Matrix Finset MvPolynomial

variable {I W J F R K : Type*} {n : I → ℕ} [Fintype I] [CommRing R] [CommRing K] [Field F] {t : ℕ}

def flatten (pos : J → Row n × W) (z : Coord n W → R) : Matrix J J R :=
  Matrix.of fun i j => alt z (pos i).1 (pos j).1 (pos i).2 (pos j).2

def minor (pos : J → Row n × W) (T : Tensor n W F) := flatten pos (project (RingHom.id F) T)

theorem minor_entry (pos : J → Row n × W) (T : Tensor n W F) (i j : J) :
    minor pos T i j = ∑ p, weight (pos i).1 (pos j).1 p * T p (pos i).2 (pos j).2 :=
  alt_full (fun p => T p (pos i).2 (pos j).2) _ _

theorem map_weight (φ : R →+* K) (x y : Row n) (p : Cell n) :
    φ (weight x y p) = weight x y p := by
  simp only [weight,kernel,pick,map_prod,map_sub,map_mul,apply_ite φ,map_one,map_zero]

theorem map_flatten (φ : R →+* K) (pos : J → Row n × W) (z : Coord n W → R) (i j : J) :
    φ (flatten pos z i j) = flatten pos (φ ∘ z) i j := by
  simp only [flatten,of_apply,alt,map_sum,map_mul,map_weight,Function.comp_apply]

variable [Fintype J] [DecidableEq J]

theorem map_flatten_det (φ : R →+* K) (pos : J → Row n × W) (z : Coord n W → R) :
    φ (flatten pos z).det = (flatten pos (φ ∘ z)).det := by
  simp only [Matrix.det_apply',map_sum,map_mul,map_prod,map_intCast,map_flatten]

/-- The determinant uses only specified coordinates, with two private
letters per pair and a private-index-dependent choice of minor. -/
theorem border_obstruction {T : Tensor n W F} (h : BorderAt T t) (pos : J → Row n × W)
    (inv : ∃ D, minor pos T * D = 1) : Fintype.card J ≤ 2 ^ Fintype.card I * t := by
  obtain ⟨D,e⟩ := inv
  have ne : (minor pos T).det ≠ 0 := by
    have v := congrArg Matrix.det e
    rw [det_mul,det_one] at v
    exact left_ne_zero_of_mul (v.trans_ne one_ne_zero)
  let φ := algebraMap F (AlgebraicClosure F)
  let M := flatten pos (fun x => (X x : MvPolynomial (Coord n W) (AlgebraicClosure F)))
  have ev (z : Coord n W → AlgebraicClosure F) : eval z M.det = (flatten pos z).det := by
    unfold M
    rw [map_flatten_det]
    simp [Function.comp_def]
  by_contra! bad
  apply (show φ (minor pos T).det ≠ 0 by simpa only [map_zero] using φ.injective.ne ne)
  unfold minor
  rw [map_flatten_det]
  change (flatten pos (project φ T)).det = 0
  rw [← ev]
  apply h
  intro w
  rw [ev]
  by_contra nz
  let L : Matrix J (Fin t × (I → Bool)) (AlgebraicClosure F) :=
    of fun i l => left (w l.1) (pos i).1 (pos i).2 l.2
  let B : Matrix (Fin t × (I → Bool)) J (AlgebraicClosure F) :=
    of fun l j => right (w l.1) (pos j).1 (pos j).2 l.2
  have prod : flatten pos (words w) = L * B := by ext i j; exact alt_words w _ _ _ _
  rw [prod] at nz
  have le := (rank_mul_le_left L B).trans (rank_le_card_width L)
  rw [rank_of_det_ne_zero nz,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,Fintype.card_bool,
    Nat.mul_comm] at le
  exact not_lt_of_ge le bad

end Anchor.Multi
end
