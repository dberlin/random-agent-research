module

public import GapRect

@[expose] public section
noncomputable section
namespace PureWords.Gap
open Classical Matrix Finset

variable {F K : Type*} [Field F] [Field K] [Algebra F K]
    {I W : Type} {e : ℕ} (b : Module.Basis (Fin e) F K)

def descend (M : Matrix W W K) : Matrix (W × Fin e) (W × Fin e) F :=
  of fun u v => Algebra.leftMulMatrix b (M u.1 v.1) u.2 v.2

variable [Fintype W]

theorem descend_mul (M N : Matrix W W K) : descend b (M * N) = descend b M * descend b N := by
  ext ⟨u,x⟩ ⟨v,y⟩
  simp only [descend,of_apply,Matrix.mul_apply,Fintype.sum_prod_type,map_sum,map_mul,
    Matrix.sum_apply]

variable [DecidableEq W]

omit [Fintype W] in
theorem descend_one : descend b (1 : Matrix W W K) = 1 := by
  ext ⟨u,x⟩ ⟨v,y⟩
  by_cases h : u = v <;> simp [descend,Matrix.one_apply,h]

omit [Fintype W] [DecidableEq W] in
theorem descend_smul (x : F) (M : Matrix W W K) :
    descend b (algebraMap F K x • M) = x • descend b M := by
  ext u v
  simp only [descend,of_apply,Matrix.smul_apply,smul_eq_mul,← Algebra.smul_def x,
    map_smul]

omit [Fintype W] [DecidableEq W] in
theorem descend_sub (M N : Matrix W W K) :
    descend b (M - N) = descend b M - descend b N := by
  ext; simp [descend]

private theorem scalar_expand (a d c z : K) (u v : Fin e) :
    Algebra.leftMulMatrix b (a * d * c * z) u v =
      ∑ i, ∑ j, ∑ l, b.repr a i * b.repr d j * Algebra.leftMulMatrix b c u l *
        Algebra.leftMulMatrix b (b i * b j * z) l v := by
  have aux (x y : K) : x * y = ∑ i, (b.repr x i) • (b i * y) := by
    simp_rw [← smul_mul_assoc,← sum_mul,b.sum_repr]
  have ea : a * d * c * z = a * (d * (c * z)) := by ac_rfl
  rw [ea,aux a, map_sum,Matrix.sum_apply]
  apply sum_congr rfl; intro i _
  rw [map_smul,Matrix.smul_apply,smul_eq_mul,
    show b i * (d * (c * z)) = d * (b i * (c * z)) by ac_rfl,
    aux d,map_sum,Matrix.sum_apply,mul_sum]
  apply sum_congr rfl; intro j _
  rw [map_smul,Matrix.smul_apply,smul_eq_mul,
    show b j * (b i * (c * z)) = c * (b i * b j * z) by ac_rfl,
    map_mul,Matrix.mul_apply,mul_sum,mul_sum]
  apply sum_congr rfl; intro l _; ac_rfl

omit [Fintype W] [DecidableEq W] in
/-- A pure word costs at most e³, by expanding its two word factors and
factoring the remaining private matrix through the e coordinates of K. -/
theorem descend_cut {T : I → I → W → W → K} {t : ℕ} (h : CutBound T t) :
    CutBound (fun i j u v => descend b (of (T i j)) u v) (t * e^3) := by
  intro X Y hd
  obtain ⟨a,d,c,z,eq⟩ := h X Y hd
  let J := Fin t × Fin e × Fin e × Fin e
  have card : Fintype.card J = t * e^3 := by
    simp only [J,Fintype.card_prod,Fintype.card_fin]; ring
  let r := (Fintype.equivFinOfCardEq card).symm
  let A (l : J) (i : I) := b.repr (a l.1 i) l.2.1
  let B (l : J) (j : I) := b.repr (d l.1 j) l.2.2.1
  let C (l : J) (u : W × Fin e) := Algebra.leftMulMatrix b (c l.1 u.1) u.2 l.2.2.2
  let D (l : J) (v : W × Fin e) := Algebra.leftMulMatrix b
    (b l.2.1 * b l.2.2.1 * z l.1 v.1) l.2.2.2 v.2
  refine ⟨A ∘ r,B ∘ r,C ∘ r,D ∘ r,?_⟩
  intro i hi j hj u v
  refine Eq.trans ?_ (Equiv.sum_comp r (fun l => A l i * B l j * C l u * D l v)).symm
  simp only [descend,of_apply,eq i hi j hj,map_sum,Matrix.sum_apply,scalar_expand,
    J,A,B,C,D,Fintype.sum_prod_type]

/-- Transfer the exact filtered lower-bound obstruction by restricting scalars
on the operators themselves, without invoking additivity of tensor rank. -/
theorem descend_lower [Fintype I] [DecidableEq I] (A B : I → Matrix W W K) (f : I → I → F)
    {c : ℝ} (fac : Rect (fun _ _ => True) f c) (symm : ∀ i j, f i j = f j i)
    (comm : ∀ i j, i ≠ j → f i j ≠ 0 → Commute (A i) (B j))
    (inv : ∀ i, ∃ D : Matrix W W K, (A i * B i - B i * A i) * D = 1)
    (diag : ∀ i, f i i ≠ 0) {t : ℕ}
    (h : BorderAt (fun i j u v => descend b (algebraMap F K (f i j) • (A i * B j)) u v) t) :
    (Fintype.card W : ℝ) * e * Fintype.card I ≤ 2*t + 2*(Fintype.card W * (e : ℝ) * c) := by
  obtain ⟨s,x,y,le,eq,_⟩ := fac
  have hs : (Fintype.card W : ℝ) * e * Fintype.card I ≤
      2*t + 2*(Fintype.card W * (e : ℝ) * s) := by
    have bd : BorderAt (filtered (descend b ∘ A) (descend b ∘ B) f) t := by
      simp only [descend_smul,descend_mul,Matrix.smul_apply,smul_eq_mul] at h
      exact h
    have hc : ∀ i j, i ≠ j → f i j ≠ 0 → Commute (descend b (A i)) (descend b (B j)) := by
      intro i j ne nz
      rw [commute_iff_eq,← descend_mul,← descend_mul,(comm i j ne nz).eq]
    have hv (i : I) : ∃ D : Matrix (W × Fin e) (W × Fin e) F,
        (f i i • (descend b (A i) * descend b (B i) - descend b (B i) * descend b (A i))) * D = 1 := by
      obtain ⟨D,hD⟩ := inv i
      refine ⟨(f i i)⁻¹ • descend b D,?_⟩
      rw [smul_mul_assoc,mul_smul_comm,smul_smul,mul_inv_cancel₀ (diag i),one_smul,
        ← descend_mul,← descend_mul,← descend_sub,← descend_mul,hD,descend_one]
    have k := filtered_lower _ _ f x y eq symm hc hv bd
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at k
    exact_mod_cast k
  exact hs.trans (by gcongr)

end PureWords.Gap
end
