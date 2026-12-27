module

public import GapPhase
public import GapDescent
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace PureWords.Gap
open Classical Matrix Finset Module

variable {K : Type*} [Field K] {p : ℕ} [NeZero p] {D I : Type} [Fintype D]
    [DecidableEq D] (ψ : AddChar (ZMod p) K) (m : ℕ)

def Z (x : D → ZMod p) : Matrix (Space D p m) (Space D p m) K :=
  diagonal fun u => ψ (x ⬝ᵥ u.1)

def X (K : Type*) [Field K] (y : D → ZMod p) : Matrix (Space D p m) (Space D p m) K :=
  of fun u v => if shift y u = v then 1 else 0

theorem weyl (x y : D → ZMod p) :
    X m K y * Z ψ m x = ψ (x ⬝ᵥ y) • (Z ψ m x * X m K y) := by
  ext u v
  rw [Matrix.smul_apply,smul_eq_mul]
  unfold Z
  rw [diagonal_mul,mul_diagonal]
  by_cases h : shift y u = v
  · subst v; simp [X,shift,AddChar.map_add_eq_mul,mul_comm]
  · simp [X,h]

theorem weyl_inv (hp : ψ.IsPrimitive) (x y : D → ZMod p) (h : x ⬝ᵥ y ≠ 0) :
    ∃ M : Matrix (Space D p m) (Space D p m) K,
      (Z ψ m x * X m K y - X m K y * Z ψ m x) * M = 1 := by
  have xinv : X m K y * X m K (-y) = 1 := by
    ext u v
    rw [Matrix.mul_apply,sum_eq_single (shift y u)]
    · simp [X,shift,Matrix.one_apply]
    · intro z _ ne; simp [X,Ne.symm ne]
    · simp
  have zinv : Z ψ m x * Z ψ m (-x) = 1 := by
    unfold Z
    rw [diagonal_mul_diagonal]
    simp only [neg_dotProduct,← AddChar.map_add_eq_mul,add_neg_cancel,AddChar.map_zero_eq_one,
      diagonal_one]
  have ne : 1 - ψ (x ⬝ᵥ y) ≠ 0 := sub_ne_zero.mpr (Ne.symm (mt (hp.zmod_char_eq_one_iff _ _).mp h))
  refine ⟨(1 - ψ (x ⬝ᵥ y))⁻¹ • (X m K (-y) * Z ψ m (-x)),?_⟩
  rw [weyl,← one_smul K (Z ψ m x * X m K y),smul_smul,mul_one,← sub_smul,
    smul_mul_assoc,mul_smul_comm,smul_smul,mul_inv_cancel₀ ne,one_smul,
    ← mul_assoc,mul_assoc (Z ψ m x),xinv,mul_one,zinv]

private theorem rectangle (hp : ψ.IsPrimitive) (hn : (p:K) ≠ 0)
    (a b : I → D → ZMod p) (s t : I → K)
    (orth : ∀ i j, s i ≠ 0 → t j ≠ 0 → a i ⬝ᵥ b j = 0) :
    ∃ (A B : Fin (Fintype.card (Space D p m)) → I → K)
      (C E : Fin (Fintype.card (Space D p m)) → Space D p m → K),
      ∀ i j u v, s i * t j * (Z ψ m (a i) * X m K (b j)) u v =
        ∑ l, A l i * B l j * C l u * E l v := by
  obtain ⟨w,α,β,hα,hβ⟩ := joint ψ hp hn m a b {i | s i ≠ 0}
  refine ⟨fun l i => s i * α l i,fun l j => t j * β l j,w,
    fun l v => w.repr (Pi.single v 1) l,?_⟩
  intro i j u v
  by_cases hz : s i = 0
  · simp [hz]
  by_cases ht : t j = 0
  · simp [ht]
  have e := congrFun (w.sum_repr (Pi.single v (1 : K))) (shift (b j) u)
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply] at e
  unfold Z X
  rw [diagonal_mul,of_apply,← e,mul_sum,mul_sum]
  apply sum_congr rfl; intro l _
  rw [hβ l j (fun k hk => orth k j hk ht)]
  have he := hα l i hz u
  linear_combination (s i * t j * w.repr (Pi.single v 1) l * β l j) * he

/-- Eigenbases may vary between rectangles and between disjoint boxes. -/
theorem weyl_cut (hp : ψ.IsPrimitive) (hn : (p:K) ≠ 0)
    (a b : I → D → ZMod p) (f : I → I → K) {c : ℝ}
    (h : ∀ P Q : Set I, Disjoint P Q → ∃ g,
      Rect (fun i j => a i ⬝ᵥ b j = 0) g c ∧ ∀ i ∈ P, ∀ j ∈ Q, g i j = f i j) :
    CutBound (filtered (Z ψ m ∘ a) (X m K ∘ b) f) (⌊c⌋₊ * Fintype.card (Space D p m)) := by
  intro P Q hd
  obtain ⟨g,⟨s,x,y,le,eq,hp'⟩,he⟩ := h P Q hd
  choose A B C E H using fun l => rectangle ψ m hp hn a b (x l) (y l) (hp' l)
  let n := Fintype.card (Space D p m)
  have cut : CutBound (filtered (Z ψ m ∘ a) (X m K ∘ b) g) (s*n) := by
    intro _ _ _
    let r := (Fintype.equivFinOfCardEq (show Fintype.card (Fin s × Fin n) = s*n by
      rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin])).symm
    refine ⟨fun l => A (r l).1 (r l).2,fun l => B (r l).1 (r l).2,
      fun l => C (r l).1 (r l).2,fun l => E (r l).1 (r l).2,?_⟩
    intro i _ j _ u v
    refine Eq.trans ?_ (Equiv.sum_comp r (fun l => A l.1 l.2 i * B l.1 l.2 j * C l.1 l.2 u * E l.1 l.2 v)).symm
    simp only [filtered,Function.comp_apply,eq,sum_mul,H,Fintype.sum_prod_type,n]
  obtain ⟨A',B',C',D',h'⟩ := cut.mono (Nat.mul_le_mul_right n (Nat.le_floor le)) P Q hd
  refine ⟨A',B',C',D',?_⟩
  intro i hi j hj u v
  unfold filtered; rw [← he i hi j hj]; exact h' i hi j hj u v

end PureWords.Gap
end
