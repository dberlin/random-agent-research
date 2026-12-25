module
public import JointRatio
@[expose] public section
noncomputable section
namespace SliceCore.Block.JointKernel.EvenGap
open Classical Module Submodule

variable {F V Z I : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup Z] [Module F Z] [FiniteDimensional F Z] [Fintype I]

/-- The transfer comparison, with the price and its equality case retained. -/
def Compare (K : I → Submodule F V) (L : I → Submodule F Z) (e : ℕ) :=
  ∀ N i U B, Best K N i U → Best L N i B →
    (∀ C, Best L N i C → finrank F C ≤ finrank F B) →
    finrank F U ≤ finrank F B + e ∧
      (finrank F U = finrank F B + e → finrank F B = 0 ∨ finrank F U = finrank F V)

/-- Integrate over any rational interval. Refining the mesh by more than the
output dimension allows exact integer rounding, even at a breakpoint. -/
theorem interval (K : I → Submodule F V) (L : I → Submodule F Z) (e : ℕ)
    (cmp : ∀ N i U B, Best K N i U → Best L N i B →
      (∀ C, Best L N i C → finrank F C ≤ finrank F B) → finrank F U ≤ finrank F B + e)
    {N l r : ℕ} (lr : l ≤ r)
    {U W : Submodule F V} {B C : Submodule F Z}
    (hw : Best K N r W) (hb : Best L N l B) :
    N * mass K U + N * mass L C + l * finrank F B + r * finrank F W + l * e ≤
    N * mass L B + N * mass K W + l * finrank F U + r * finrank F C + r * e := by
  let d := finrank F Z + 1
  choose A ha _ using max_best K (d*N)
  choose D hd tie using max_best L (d*N)
  have step (i : ℕ) (hi : d*l ≤ i) :
      d*N * mass K U + d*N * mass L (D i) + d*l * finrank F B + i * finrank F (A i) +
        d*l * e + finrank F (D i) ≤
      d*N * mass L B + d*N * mass K (A i) + d*l * finrank F U + i * finrank F (D i) + i * e +
        finrank F Z := by
    induction i, hi using Nat.le_induction with
    | base =>
      have h := ha (d*l) U
      have g := Nat.mul_le_mul_left d (hb (D (d*l)))
      rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc,
        ← Nat.mul_assoc] at g
      have := (D (d*l)).finrank_le
      omega
    | succ i _ ih =>
      have p := ha (i+1) (A i)
      have q := hd i (D (i+1))
      have := cmp _ _ _ _ (ha i) (hd i) (tie i)
      simp only [Nat.succ_mul] at p ⊢
      omega
  have h := step (d*r) (Nat.mul_le_mul_left d lr)
  have a := Nat.mul_le_mul_left d (hw (A (d*r)))
  have b := hd (d*r) C
  apply Nat.le_of_lt_succ
  apply (Nat.mul_lt_mul_left (show 0 < d from Nat.succ_pos _)).mp
  simp only [Nat.mul_add, Nat.mul_succ, ← Nat.mul_assoc] at a ⊢
  have : finrank F Z < d := Nat.lt_succ_self _
  omega

theorem full_best (K : I → Submodule F V) (N : ℕ) : Best K N 0 ⊤ := by
  intro A
  simp only [Nat.zero_mul, Nat.add_zero]
  exact Nat.mul_le_mul_left _ (Finset.sum_le_sum fun _ _ => finrank_mono (inf_le_inf_left _ le_top))

theorem empty_best (K : I → Submodule F V) (N : ℕ) : Best K N (N * Fintype.card I) ⊥ := by
  intro A
  rw [finrank_bot, Nat.mul_zero, Nat.add_zero, Nat.mul_assoc]
  exact (Nat.mul_le_mul_left N (mass_bound K A)).trans (Nat.le_add_left _ _)

theorem balance (K : I → Submodule F V) (L : I → Submodule F Z) (e : ℕ)
    (cmp : Compare K L e) (eq : mass K ⊤ = mass L ⊤ + Fintype.card I * e)
    {N i : ℕ} (hi : i ≤ N * Fintype.card I) {U : Submodule F V} {B : Submodule F Z}
    (hu : Best K N i U) (hb : Best L N i B) :
    N * mass K U + i * finrank F B + i * e =
      N * mass L B + i * finrank F U + N * Fintype.card I * e := by
  have weak := fun N i U B h g t => (cmp N i U B h g t).1
  have l := interval K L e weak (U := ⊤) (C := B) (Nat.zero_le i) hu (full_best L N)
  have r := interval K L e weak (U := U) (C := ⊥) hi (empty_best K N) hb
  rw [eq, Nat.mul_add, ← Nat.mul_assoc] at l
  have z : mass K ⊥ = 0 := by simp [mass]
  have w : mass L ⊥ = 0 := by simp [mass]
  rw [z,w,finrank_bot,finrank_bot] at r
  simp only [Nat.zero_mul, Nat.mul_zero] at l r
  omega

/-- A one-unit perturbation breaks dimension ties without changing the
unperturbed optimum. -/
theorem unshift (K : I → Submodule F V) {d m : ℕ} (big : finrank F V < d)
    {U : Submodule F V} (hu : Best K (d * 2) (d * m + 1) U) : Best K 2 m U := by
  intro A
  have h := hu A
  rw [Nat.succ_mul, Nat.succ_mul] at h
  apply Nat.le_of_lt_succ
  apply (Nat.mul_lt_mul_left (Nat.zero_le _ |>.trans_lt big)).mp
  rw [Nat.mul_succ]
  simp only [Nat.mul_add, ← Nat.mul_assoc]
  have := A.finrank_le
  omega

/-- Equality for a system with no intermediate tight pair forces a common
kernel of dimension `e` and a zero image optimum at the middle slope. -/
theorem middle (K : I → Submodule F V) (L : I → Submodule F Z) (e : ℕ)
    (cmp : Compare K L e) (eq : mass K ⊤ = mass L ⊤ + Fintype.card I * e)
    (half : 2 * mass K ⊤ = Fintype.card I * finrank F V + Fintype.card I * e)
    (pos : e < finrank F V) (ne : 0 < Fintype.card I) :
    Best K 2 (Fintype.card I) ⊤ ∧ Best L 2 (Fintype.card I) ⊥ ∧
      ∃ U : Submodule F V, finrank F U = e ∧ ∀ j, U ≤ K j := by
  let d := finrank F V + finrank F Z + 1
  let m := Fintype.card I
  have md : 0 < d*m := Nat.mul_pos (Nat.succ_pos _) ne
  obtain ⟨U,hu,_⟩ := max_best K (d*2) (d*m+1)
  obtain ⟨B,hb,tie⟩ := max_best L (d*2) (d*m+1)
  have a := unshift K (show finrank F V < d by unfold d; omega) hu
  have b := unshift L (show finrank F Z < d by unfold d; omega) hb
  have p := balance K L e cmp eq (show d*m+1 ≤ d*2*m by rw [Nat.mul_right_comm]; omega) hu hb
  have q := balance K L e cmp eq (show m ≤ 2*m by omega) a b
  have t := congrArg (d * ·) q
  simp only [Nat.mul_add, ← Nat.mul_assoc] at t
  simp only [Nat.succ_mul] at p
  have tight : finrank F U = finrank F B + e := by omega
  have zero : finrank F B = 0 := by
    rcases (cmp _ _ _ _ hu hb tie).2 tight with z|top
    · exact z
    have full : U = ⊤ := eq_top_of_finrank_eq top
    have w := hb ⊥
    have z : mass L ⊥ = 0 := by simp [mass]
    rw [z,finrank_bot,Nat.mul_zero,Nat.mul_zero,Nat.succ_mul] at w
    have score : 2 * mass L B = m * finrank F B := by
      rw [top, full, Nat.mul_assoc 2] at q
      unfold m at *
      omega
    have g := congrArg (d * ·) score
    rw [← Nat.mul_assoc, ← Nat.mul_assoc] at g
    omega
  have bot : B = ⊥ := Submodule.finrank_eq_zero.mp zero
  subst B
  have z : mass L ⊥ = 0 := by simp [mass]
  have ue : finrank F U = e := by omega
  rw [z, zero, ue, Nat.mul_zero, Nat.mul_zero, Nat.mul_assoc 2] at q
  have high : mass K U = m*e := by unfold m at *; omega
  refine ⟨?_,b,U,ue,?_⟩
  · intro A
    have h := a A
    rw [high,ue] at h
    rw [finrank_top]
    unfold m at *
    omega
  · intro j
    by_contra hn
    have lt : K j ⊓ U < U := lt_of_le_not_ge inf_le_right (fun h => hn (h.trans inf_le_left))
    have lost := Finset.sum_lt_sum (s := Finset.univ)
      (f := fun i => finrank F (K i ⊓ U : Submodule F V)) (g := fun _ => finrank F U)
      (fun _ _ => finrank_mono inf_le_right) ⟨j,Finset.mem_univ _,finrank_lt_finrank_of_lt lt⟩
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, ue] at lost
    exact (Nat.ne_of_lt lost) high

#check middle
#print axioms middle
end SliceCore.Block.JointKernel.EvenGap
