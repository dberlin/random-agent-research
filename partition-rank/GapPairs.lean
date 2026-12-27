module

public import GapPhase

@[expose] public section
noncomputable section
namespace PureWords.Gap
open Classical Finset Matrix

variable {K : Type*} [Field K] {I D : Type} [Fintype D] [DecidableEq D]
    {p : ℕ} [NeZero p] (ψ : AddChar (ZMod p) K)

def bit {G : Type} [DecidableEq G] (x y : G) : K := if x = y then 1 else 0

def paired {G : Type} (a b : I → G) (i j : I) := (a i = a j ↔ b i = b j)

theorem phase_sum (hp : ψ.IsPrimitive) (x y : D → ZMod p) :
    (∑ l, ψ (l ⬝ᵥ (x-y))) = (Fintype.card (D → ZMod p) : K) * bit x y := by
  rw [ortho ψ hp]; simp [bit,sub_eq_zero,mul_ite]

theorem paired_rect {ψ : AddChar (ZMod 2) K} (hp : ψ.IsPrimitive) (nz : (2:K) ≠ 0)
    (a b : I → D → ZMod 2) :
    Rect (paired a b) (fun i j => (1:K) - bit (a i) (a j) - bit (b i) (b j))
      (5 * Fintype.card (D → ZMod 2)) := by
  let G := D → ZMod 2
  let n := (Fintype.card G:K)
  have hn : n ≠ 0 := by simpa [G,n,ZMod.card] using pow_ne_zero (Fintype.card D) nz
  let P (l : G) (i j : I) := (1-ψ (l ⬝ᵥ (a i-a j))) * (1-ψ (l ⬝ᵥ (b i-b j)))
  have term (l : G) : Rect (paired a b) (P l) 4 := by
    let r (i : I) := (l ⬝ᵥ a i,l ⬝ᵥ b i)
    let v (x : ZMod 2 × ZMod 2) (j : I) := (1-ψ (x.1-l ⬝ᵥ a j)) * (1-ψ (x.2-l ⬝ᵥ b j))
    have eq (i j : I) : v (r i) j = P l i j := by simp [v,r,P]
    refine ((Rect.rows r v (P := paired a b) ?_).mono (by norm_num [ZMod.card])).cong eq
    intro i j h
    rw [eq] at h
    exact iff_of_false (fun e => by simp [P,e] at h) (fun e => by simp [P,e] at h)
  have main := (Rect.sum univ P (fun _ => 4) (fun l _ => term l)).scale n⁻¹
  let u (i : I) := a i + b i
  have corr := Rect.rows u (fun x j => bit (K := K) x (u j)) (P := paired a b) (by
    intro i j h
    have e : u i = u j := by by_contra ne; simp [bit,ne] at h
    unfold u at e
    constructor <;> intro z <;> rw [z] at e
    · exact add_left_cancel e
    · exact add_right_cancel e)
  refine ((main.add (corr.scale (-1))).mono ?_).cong ?_
  · simp only [sum_const,card_univ,nsmul_eq_mul,G]; linarith
  intro i j
  have eq (l : G) : P l i j = 1-ψ (l ⬝ᵥ (a i-a j))-ψ (l ⬝ᵥ (b i-b j)) + ψ (l ⬝ᵥ (u i-u j)) := by
    rw [show u i - u j = (a i - a j) + (b i - b j) by unfold u; abel,
      dotProduct_add,AddChar.map_add_eq_mul]
    unfold P; ring
  simp only [eq,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,
    G,phase_sum ψ hp]
  change n⁻¹ * (n - n * bit (a i) (a j) - n * bit (b i) (b j) + n * bit (u i) (u j)) +
    -1 * bit (u i) (u j) = _
  field_simp; ring

end PureWords.Gap
end
