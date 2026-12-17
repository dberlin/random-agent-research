module
public import DepthProofParams
public import DepthProofStep

@[expose] public section
noncomputable section
namespace Oracle.PH.Depth
open Finset
open scoped Classical

/-- An extra intermediate layer appends a digit on the right of each path. -/
structure Stack (n : ℕ) where
  I : Type
  fin : Fintype I
  dec : DecidableEq I
  rank : I ≃ Fin n
  eval : Bool → TestFn I

attribute [instance] Stack.fin Stack.dec

def stack (m : ℕ) : (k : ℕ) → Stack (topWidth m * midWidth m ^ k)
  | 0 =>
    { I := Fin (topWidth m)
      fin := inferInstance
      dec := inferInstance
      rank := finCongr (by simp)
      eval := hit }
  | k+1 =>
    let S := stack m k
    { I := S.I × Fin (midWidth m)
      fin := inferInstance
      dec := inferInstance
      rank := ((S.rank.prodCongr (Equiv.refl _)).trans finProdFinEquiv).trans
        (finCongr (by rw [pow_succ,mul_assoc]))
      eval := fun side x => S.eval side (zeros x) }

variable {m k w r : ℕ} {τ ε : ℝ}

theorem iterate (h : Parameters m k w r τ ε) (side : Bool)
    (d j : ℕ) (hd : d+j = k) {Ω : Type} [Fintype Ω] {L : Law Ω} (g : Good L τ m j)
    (f : ((stack m d).I → Ω) → TestFn (stack m d).I)
    (hf : ∀ u, Thin w r d (!side) (f u)) :
    score L f ((stack m d).eval side) ≤ 1/2 + (d+3:ℝ)*ε := by
  induction d generalizing j Ω with
  | zero =>
    have he : j = k := by omega
    subst j
    change score L f (hit side) ≤ _
    rw [Nat.cast_zero,zero_add]
    exact root_bound h.small g (ι := Fin (topWidth m)) (Fintype.card_fin _) f hf h.eps h.tau h.root h.width
  | succ d ih =>
    have gg := h.step j (by omega) g
    have H := step_bound h.small g h.hw h.sparse f hf ((stack m d).eval side)
      (1/2 + (d+3:ℝ)*ε) (fun F hF => ih (j+1) (by omega) gg F hF)
    exact H.trans (by push_cast; linarith only [h.lesser (d+1) (by omega)])

def bottomLaw (m : ℕ) (hm : 1 ≤ m) : Law (Fin m → Bool) where
  p := mask m
  nonneg := mask_pos
  total := mask_sum hm
  bias := fun _ => δ m

theorem bottom_good (h : Parameters m k w r τ ε) : Good (bottomLaw m h.hm) τ m 0 := by
  have hu := (pow_le_of_le_one h.small.lo.le h.small.le (by decide : 5 ≠ 0))
  have hd : δ m ≤ τ := by linarith [h.rare,δpos m]
  constructor
  · exact ⟨fun _ => (δpos m).le,fun _ => Or.inl hd⟩
  · simp only [Law.mean,bottomLaw,← sum_mul,mask_sum h.hm,one_mul,spike]
  · simp only [Law.second,bottomLaw,← sum_mul,mask_sum h.hm,one_mul]
    nlinarith [δpos m,h.small.lo]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def allOnes (x : ι × Fin m → Bool) (i : ι) : Bool := if ∀ j, x (i,j) = true then true else false

def insertMask (y : ι → Fin m → Bool) (x : ι → Bool) : ι × Fin m → Bool :=
  fun i => draw (y i.1) (x i.1) i.2

theorem initial_split (hm : 1 ≤ m) (f : TestFn (ι × Fin m)) (T : TestFn ι) :
    fair (fun x => ind (f x = T (allOnes x))) =
      score (bottomLaw m hm) (fun y x => f (insertMask y x)) T := by
  rw [fair_rows,disintegrate _ (fun _ => mask m) (fun _ _ => coin (δ m)) (fun _ => draw)
    (fun _ => split_row hm)]
  unfold score bottomLaw
  apply sum_congr rfl
  intro y _
  by_cases hy : ∃ i, y i = fun _ => true
  · obtain ⟨i,hi⟩ := hy
    have hz : wt (fun _ : ι => mask m) y = 0 := prod_eq_zero (mem_univ i) (by simp [hi,mask])
    rw [hz,zero_mul,zero_mul]
  have he (x : ι → Bool) : allOnes (insertMask y x) = x := by
    funext i
    have hn : ¬∀ j, y i j = true := fun h => hy ⟨i,funext h⟩
    cases hx : x i <;> simp [allOnes,insertMask,draw,hn,hx]
  congr 1
  unfold performance
  apply sum_congr rfl
  intro x _
  change _ * ind (f (insertMask y x) = T (allOnes (insertMask y x))) = _
  rw [he]; rfl

theorem uniform_bound (h : Parameters m k w r τ ε) (side : Bool)
    (f : TestFn ((stack m k).I × Fin m)) (hf : Thin w r k (!side) f) :
    fair (fun x => ind (f x = (stack m k).eval side (allOnes x))) ≤ 1/2 + (k+3:ℝ)*ε := by
  rw [initial_split h.hm]
  apply iterate h side k 0 rfl (bottom_good h)
  intro y
  apply Thin.project (σ := insertMask y) _ hf
  intro i
  exact Or.inr ⟨i.1,fun _ _ he => by simp only [insertMask,he]⟩

#print axioms uniform_bound
end Oracle.PH.Depth
end
