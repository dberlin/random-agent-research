module

public import CornerLocate

@[expose] public section
noncomputable section
namespace SliceCore.Corner.Locate.Box
open Classical Finset Module MvPolynomial Block Block.Joint

variable {K W P U X Y Z : Type} [Field K] [AddCommGroup W] [Module K W] {n b r : ℕ}

private theorem flattened_of_finite [Fintype X] [Fintype Y] [Fintype Z]
    {test : W →ₗ[K] MvPolynomial P K} {C : U → Fin n → W}
    (free : Fin n → Z) (A : Fin n → X → K) (D : (P → K) → Matrix X Y K) (F : U → Z → Y → K)
    (hd : Fintype.card Z * b ≤ n) (hr : ∀ p, (D p).rank ≤ r)
    (eq : ∀ t i p, eval p (test (C t i)) = ∑ y, (∑ x, A i x * D p x y) * F t (free i) y) :
    Flattened test C b r := by
  let x := Fintype.equivFin X
  let y := Fintype.equivFin Y
  let z := Fintype.equivFin Z
  refine ⟨_,_,_,z ∘ free,fun i => A i ∘ x.symm,fun t l => F t (z.symm l) ∘ y.symm,
    fun p => (D p).submatrix x.symm y.symm,hd,fun p =>
      ((D p).rank_submatrix_le _ _).trans (hr p),fun t i p => ?_⟩
  rw [eq,← y.symm.sum_comp]
  apply sum_congr rfl
  intro j _
  rw [← x.symm.sum_comp]
  simp only [Function.comp_apply,z.symm_apply_apply,Matrix.submatrix_apply]

variable {m t : ℕ} {V J D E : Type} [Fintype V] {I : Finset (Fin m)} (B : Box I V)
  {G : System (univ : Finset (Fin m)) V K t}

abbrev Fixed (I A : Finset (Fin m)) (V : Type) := {a : ↥I // a.val ∉ A} → V
abbrev Free (I A : Finset (Fin m)) (V : Type) := {a : ↥I // a.val ∈ A} → V

def join (I A : Finset (Fin m)) : Fixed I A V × Free I A V ≃ Row I V :=
  (Equiv.prodComm _ _).trans
    (Equiv.piEquivPiSubtypeProd (fun a : ↥I => a.val ∈ A) (fun _ => V)).symm

/-- The cut of the test pulled back along projection and restriction. This
is a condition solely on low tests, independent of the localized lifts. -/
def testCut (Q : (↥B.low → K) →ₗ[K] W) (test : W →ₗ[K] MvPolynomial P K)
    (A : Finset (Fin m)) (p : P → K) : Matrix (Fixed I A V) (Free I A V) K :=
  Matrix.of fun x y => eval p (test (B.project Q (Pi.single (join I A (x,y)) 1)))

def Splits (I A : Finset (Fin m)) : Prop :=
  (∃ a ∈ I, a ∉ A) ∧ (∃ a ∈ I, a ∈ A)

theorem nonsplit (Q : (↥B.low → K) →ₗ[K] W) (test : W →ₗ[K] MvPolynomial P K)
    (A : Finset (Fin m)) (h : ¬Splits I A) (p : P → K) : (B.testCut Q test A p).rank ≤ 1 := by
  by_cases ha : ∃ a ∈ I, a ∉ A
  · have : IsEmpty {a : ↥I // a.val ∈ A} :=
      ⟨fun a => h ⟨ha,a.val.val,a.val.property,a.property⟩⟩
    exact (B.testCut Q test A p).rank_le_card_width.trans (Fintype.card_le_one_iff_subsingleton.mpr
      inferInstance)
  · have : IsEmpty {a : ↥I // a.val ∉ A} := ⟨fun a => ha ⟨a.val.val,a.val.property,a.property⟩⟩
    exact (B.testCut Q test A p).rank_le_card_height.trans (Fintype.card_le_one_iff_subsingleton.mpr
      inferInstance)

private theorem expand_cut (Q : (↥B.low → K) →ₗ[K] W) (test : W →ₗ[K] MvPolynomial P K)
    (A : Finset (Fin m)) (p : P → K) (v : Row I V → K) :
    eval p (test (B.project Q v)) =
      ∑ y, ∑ x, v (join I A (x,y)) * B.testCut Q test A p x y := by
  let l : Dual K (Row I V → K) := (aeval p).toLinearMap.comp (test.comp (B.project Q))
  change l v = _
  rw [LinearMap.pi_apply_eq_sum_univ,← (join I A).sum_comp,Fintype.sum_prod_type_right]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  rw [smul_eq_mul]
  congr 2
  exact congrArg l (funext fun j => by simp [Pi.single_apply,eq_comm])

/-- Every nonlocal generator fixes some high axis. Delete just that axis
from the free tuple; the unused extra coordinates do not increase its budget. -/
theorem remote_flattened (Q : (↥B.low → K) →ₗ[K] W) (test : W →ₗ[K] MvPolynomial P K)
    (e : Fin n ≃ Rect B.side) (j : Remote G I) (a : V) (u : U → Table (Fin m) V K)
    (dep : ∀ t, On (G.D j) (u t)) (size : ∀ i, b ≤ B.side i)
    (rank : ∀ p, (B.testCut Q test (G.D j) p).rank ≤ r) :
    Flattened test (fun t i => B.remote G Q j (u t) (e i)) b r := by
  obtain ⟨h,hh⟩ := not_forall.mp j.property
  obtain ⟨hi,hd⟩ := not_imp.mp hh
  let k : {i // i ∉ I} := ⟨h,hi⟩
  let Z := (i : {i : {i // i ∉ I} // i ≠ k}) → Fin (B.side i)
  let s := Equiv.piSplitAt k (fun i => Fin (B.side i))
  let free (i : Fin n) : Z := (s (e i)).2
  let fill (z : Z) : Rect B.side := s.symm (B.c k,z)
  have le : Fintype.card Z * b ≤ n := by
    have card := Fintype.card_congr (e.trans s)
    rw [Fintype.card_fin,Fintype.card_prod,Fintype.card_fin] at card
    rw [mul_comm]
    exact (Nat.mul_le_mul_right _ (size k)).trans_eq card.symm
  let A := G.D j
  let left (i : Fin n) (x : Fixed I A V) := G.g j (B.point (e i)
    (fun l => if hl : l.val ∉ A then x ⟨l,hl⟩ else a))
  let right (t : U) (z : Z) (y : Free I A V) := u t (B.point (fill z)
    (fun l => if hl : l.val ∈ A then y ⟨l,hl⟩ else a))
  apply flattened_of_finite free left (B.testCut Q test A) right le rank
  intro t i p
  unfold remote
  rw [expand_cut B Q test A]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun x _ => ?_
  have gl : G.g j (B.point (e i) (join I A (x,y))) = left i x := by
    apply fixed_on G j
    intro l hl
    have hn : l ∉ A := (mem_sdiff.mp hl).2
    by_cases low : l ∈ I <;> simp [point,combine,stitch,join,low,hn]
  have ur : u t (B.point (e i) (join I A (x,y))) = right t (free i) y := by
    apply dep t
    intro l hl
    change l ∈ A at hl
    by_cases low : l ∈ I
    · simp [point,combine,stitch,join,low,hl]
    have ne : (⟨l,low⟩ : {i // i ∉ I}) ≠ k := by
      intro he
      have eq : l = h := congrArg Subtype.val he
      exact hd (eq ▸ hl)
    have eq : fill (free i) ⟨l,low⟩ = e i ⟨l,low⟩ :=
      congrFun (congrArg Prod.snd (s.apply_symm_apply (B.c k,free i))) ⟨_,ne⟩
    simp [point,combine,stitch,low,place,eq]
  rw [Pi.mul_apply,gl,ur]
  ac_rfl

/-- The high-corner height inequality directly from the physical separator
and the rank and density of low tests. `order` lists split generators first;
nonsplit generators have unit price even for arbitrary projections. -/
theorem height [Infinite K] [FiniteDimensional K W] [Fintype D] [Fintype J] [LinearOrder J]
    {e : (Fin m → V) ≃ J} {f : Table (Fin m) V K} {Q : (↥B.low → K) →ₗ[K] W} {l : Dual K W}
    {h g R : ℕ} (T : D → Table (Fin m) V K) (pres : Presents T G.space) (best : MaxOff B.c (B.rows T))
    (outside : ∃ a, a ∉ I) (kill : KillsProper G f) (supp : ∀ x, f x ≠ 0 → x ∈ pivots G e)
    (early : B.Earlier e) (nz : ∃ x : ↥B.low, f (B.point B.c x.val) ≠ 0)
    (fac : B.Factors f Q l) (a : V) (size : ∀ i, b ≤ B.side i)
    (order : Fin h ⊕ Fin g ≃ Remote G I)
    (ns : ∀ i, ¬Splits I (G.D (order (.inr i))))
    (test : W →ₗ[K] MvPolynomial P K) (S : E → W)
    (sp : Submodule.span K (Set.range S) = B.localSpace G a Q)
    (dense : ∀ w ∉ B.localSpace G a Q, DenseExtra test S w)
    (rank : ∀ i p, (B.testCut Q test (G.D (order (.inl i))) p).rank ≤ R) :
    b ≤ h * R + g := by
  obtain ⟨q,hq,good⟩ := B.locate T pres best outside kill supp early nz fac a
  let U := {v : Var B.side → K // eval v q ≠ 0}
  choose w u extra dep loc using fun v : U => good v.val v.property
  let e' := (Fintype.equivFin (Rect B.side)).symm
  have hn := Fintype.card_pos_iff.mpr (show Nonempty (Rect B.side) from ⟨B.c⟩)
  let C (k : Fin h ⊕ Fin g) (v : U) (i) := B.remote G Q (order k) (u v (order k)) (e' i)
  refine height_open hn e' q hq test S w (fun v => dense _ (extra v)) C ?_ b R ?_
  · intro v i
    rw [sp]
    have hv := loc v (e' i)
    rw [← order.sum_comp] at hv
    exact hv
  · intro k
    apply B.remote_flattened Q test e' (order k) a (fun v => u v (order k))
      (fun v => dep v _) size
    cases k with
    | inl i => exact rank i
    | inr i => exact B.nonsplit Q test _ (ns i)

#check remote_flattened
#print axioms remote_flattened
#check height
#print axioms height
end SliceCore.Corner.Locate.Box
