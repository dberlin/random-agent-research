module

public import PrimaryStepCopy

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList.PrimaryBuild
open Classical Finset

variable {I F K : Type} {X Z : I → Type} {A J : Finset I} {d : I} {r t : ℕ}
  [Field F] [∀ i, Nonempty (Z i)]
  {a : ∀ i, Z i → X i} {w v : Fin r → (∀ i, Z i) → F}

def weight (letter : Fin (t*r+1) ↪ X d) (p : Fin (t*r+1)) (k : Fin t) (i : Fin r) (z : X d) : F :=
  if z = letter (p.succAbove (finProdFinEquiv (k,i))) then 1 else 0

omit [∀ i, Nonempty (Z i)] in
theorem weight_omit (letter : Fin (t*r+1) ↪ X d) (p : Fin (t*r+1)) (k : Fin t) (i : Fin r) :
    weight (F := F) letter p k i (letter p) = 0 := by
  exact ite_eq_right fun h => Fin.succAbove_ne _ _ (letter.injective h.symm)

def batch (a : ∀ i, Z i → X i) (J : Finset I) (w : Fin r → (∀ i, Z i) → F)
    (b : Fin r → X d → F) (x : ∀ i, X i) := ∑ i, copy a J (w i) x * b i (x d)

theorem dep_batch (a : ∀ i, Z i → X i) (dw : ∀ i, Dep J (w i)) (b : Fin r → X d → F) :
    Dep (insert d J) (batch a J w b) := by
  intro x y e
  refine sum_congr rfl fun i _ => ?_
  rw [dep_copy a (dw i) x y (fun j hj => e j (mem_insert_of_mem hj)),e d (mem_insert_self _ _)]

omit [∀ i, Nonempty (Z i)] in
theorem dep_pair (hJ : J ⊆ A) (dw : ∀ i, Dep J (w i)) (dv : ∀ i, Dep (A \ J) (v i))
    (i j : Fin r) : Dep A (fun z => w i z * v j z) := by
  intro x y e
  exact congrArg₂ (· * ·) (dw i x y (fun k hk => e k (hJ hk)))
    (dv j x y (fun k hk => e k (mem_sdiff.mp hk).1))

variable [Fintype I] [Fintype K] {c : K → Cut I} {g : K → (∀ i, X i) → F}

/-- The multiplier on the old complement reads one contraction; the auxiliary
kernel corrects every coefficient of this batch, including mixed-sector zeros. -/
theorem gen_batch (hd : d ∉ A) (hJ : J ⊆ A)
    {ψ : ((∀ i, Z i) → F) →ₗ[F] F} {normal : (∀ i, Z i) → F}
    (dn : Dep A normal) (hn : ψ normal = 1)
    (dw : ∀ i, Dep J (w i)) (dv : ∀ i, Dep (A \ J) (v i))
    (pair : ∀ i j, ψ (fun z => w i z * v j z) = if i = j then 1 else 0)
    (kernel : ∀ f, Dep A f → ψ f = 0 → ∀ l : X d → F,
      Gen c g (fun x => copy a A f x * l (x d)))
    (b : Fin r → X d → F)
    (slot : ∀ u : (∀ i, X i) → F, Dep (univ \ insert d J) u →
      Gen c g (fun x => batch a J w b x * u x)) (j : Fin r) :
    Gen c g (fun x => copy a A normal x * b j (x d)) := by
  let u := copy a (A \ J) (v j)
  have du : Dep (univ \ insert d J) u := by
    intro x y same
    apply dep_copy a (dv j)
    intro i hi
    obtain ⟨hi,ne⟩ := mem_sdiff.mp hi
    exact same i (mem_sdiff.mpr ⟨mem_univ _,fun m => (mem_insert.mp m).elim
      (fun e => hd (e ▸ hi)) ne⟩)
  let R (i : Fin r) (z : ∀ i, Z i) := (if i = j then normal z else 0) - w i z * v j z
  have corr (i : Fin r) : Gen c g (fun x => copy a A (R i) x * b i (x d)) := by
    apply kernel
    · intro x y e
      unfold R
      rw [dn x y e]
      exact congrArg ((if i = j then normal y else 0) - ·) (dep_pair hJ dw dv i j x y e)
    · by_cases h : i = j
      · subst i
        have eq : R j = normal - (fun z => w j z * v j z) := by ext; simp [R]
        rw [eq,map_sub,hn,pair,ite_eq_left rfl,sub_self]
      · have eq : R i = -(fun z => w i z * v j z) := by ext; simp [R,h]
        rw [eq,map_neg,pair,ite_eq_right h,neg_zero]
  have get := (slot u du).add (Gen.sum (v := fun i x => copy a A (R i) x * b i (x d)) corr)
  suffices eq : (fun x => batch a J w b x * u x) +
      (∑ i, fun x => copy a A (R i) x * b i (x d)) = (fun x => copy a A normal x * b j (x d)) by
    rwa [eq] at get
  funext x
  rw [Pi.add_apply,Finset.sum_apply,batch,sum_mul,← sum_add_distrib]
  calc
    _ = ∑ i, if i = j then copy a A normal x * b i (x d) else 0 := by
      refine sum_congr rfl fun i _ => ?_
      rw [mul_right_comm,show u = copy a (A \ J) (v j) from rfl,copy_mul hJ,← add_mul]
      by_cases hit : ∀ k ∈ A, x k ∈ Set.range (a k)
      · simp only [copy,ite_eq_left hit,R,add_sub_cancel,ite_mul,zero_mul]
      · simp only [copy,ite_eq_right hit,add_zero,zero_mul,ite_self]
    _ = _ := by simp

end SliceCore.Block.Joint.TwoList.PrimaryBuild
