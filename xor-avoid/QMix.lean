module
public import QShared
@[expose] public section
namespace MissingWord.Quantum.Block
open Matrix Function Finset
open scoped Classical
noncomputable section
variable {X I T A : Type} [Fintype I] [Fintype T] [Fintype A] {c n m : ℕ}

def unitVec (j : Wire n) : Vec n := fun i => if i=j then 1 else 0

def mixEntry (m : ℕ) (i j : T × Wire n) : ℝ :=
  if i.1=j.1 then reflect m (unitVec j.2) i.2 else 0

def mixer (T : Type) (n m : ℕ) : Amp (T × Wire n) (T × Wire n) :=
  Matrix.of fun i j => (mixEntry m i j : ℂ)

theorem mix_iso (h : m≤n) : Isometry (mixer T n m) := by
  apply iso_of_columns; rintro ⟨t,i⟩ ⟨u,j⟩
  rw [Fintype.sum_prod_type,sum_eq_single t]
  · by_cases q : t=u
    · subst u
      have e := reflected_dot h i (unitVec i) (reflect m (unitVec j))
      rw [all,reflected] at e
      have b : ∑ x,unitVec i x*unitVec j x = if i=j then (1:ℝ) else 0 := by
        simp [unitVec,eq_comm]
      rw [b] at e
      simpa [mixer,mixEntry,apply_ite Complex.ofReal] using congrArg Complex.ofReal e
    · simp [mixer,mixEntry,q]
  · intro r _ g; simp [mixer,mixEntry,g]
  · simp

theorem mix_sum (v : T × Wire n → ℝ) (i : T × Wire n) :
    ∑ j,mixEntry m i j*v j = reflect m (fun x => v (i.1,x)) i.2 := by
  rw [Fintype.sum_prod_type,sum_eq_single i.1]
  · have e := reflected_dot (le_refl m) i.2 (fun x => v (i.1,x)) (unitVec i.2)
    rw [show ∑ x ∈ cell m i.2,reflect m (fun x => v (i.1,x)) x * unitVec i.2 x =
        reflect m (fun x => v (i.1,x)) i.2 by simp [unitVec,mul_ite,inside]] at e
    rw [e,← sum_subset (subset_univ (cell m i.2)) (f:=fun x => mixEntry m i (i.1,x)*v (i.1,x))]
    · apply sum_congr rfl; intro x hx
      simp only [mixEntry,ite_true,reflect,mean,same hx,unitVec]
      simp [sum_ite_eq',hx,inside,mul_comm,eq_comm]
    · intro x _ hx
      have g : i.2 ≠ x := by intro p; subst x; exact hx (inside ..)
      simp [mixEntry,reflect,mean,unitVec,hx,g]
  · intro r _ g; simp [mixEntry,Ne.symm g]
  · simp

def low (h : m≤n) (i : T × Wire n) := (splitAt h i.2).1
def rest (h : m≤n) (i : T × Wire n) := (i.1,(splitAt h i.2).2)

def bundle (T : Type) (h : m≤n) : T × Wire n ↪ Wire m × T × Wire (n-m) :=
  ⟨fun i => (low h i,rest h i),by
    intro i j g; have l := congrArg Prod.fst g; have r := congrArg Prod.snd g
    have s := congrArg Prod.fst r
    have t := congrArg Prod.snd r
    exact Prod.ext s ((splitAt h).injective (Prod.ext l t))⟩

omit [Fintype T] in
theorem local_mix (h : m≤n) {i j : T × Wire n} (q : rest h i ≠ rest h j) : mixEntry m i j=0 := by
  have b : i.2 ≠ j.2 ∨ i.1 ≠ j.1 := by
    by_contra! r; exact q (congrArg (rest h) (Prod.ext r.2 r.1))
  by_cases a : i.1=j.1
  · have e : j.2 ∉ cell m i.2 := by
      intro g; apply q; apply Prod.ext
      · exact a
      funext r; change (splitAt h i.2).2 r = (splitAt h j.2).2 r
      rw [high,high]; exact ((mem_filter.mp g).2 _ (by simp)).symm
    simp [mixEntry,a,reflect,mean,unitVec,e,b.resolve_right (not_not.mpr a)]
  · simp [mixEntry,a]

omit [Fintype A] in
theorem term_index (a : I → A) (v : I → ℝ) (i : A) (j : I) :
    terms a id v i j = if a j=i then (v j:ℂ) else 0 := by
  simp only [terms,Matrix.sum_apply,id_eq]; rw [sum_eq_single j]
  · simp [single_apply]
  · intro k _ g; simp [g]
  · simp

theorem mix_terms (h : m≤n) (v : T × Wire n → ℝ) :
    terms (rest h) id v * (mixer T n m)ᴴ =
      terms (rest h) id (fun i => reflect m (fun x => v (i.1,x)) i.2) := by
  ext i j; rw [Matrix.mul_apply,term_index,← mix_sum]
  by_cases q : rest h j = i
  · rw [ite_eq_left q,Complex.ofReal_sum]; apply sum_congr rfl; intro k _
    rw [term_index,conjTranspose_apply]; by_cases g : rest h j=rest h k
    · simp [mixer,← q,← g,mul_comm]
    · simp [mixer,local_mix h g]
  · rw [ite_eq_right q]; apply sum_eq_zero; intro k _
    rw [term_index,conjTranspose_apply]; by_cases g : rest h j=rest h k
    · rw [← g,ite_eq_right q,zero_mul]
    · simp [mixer,local_mix h g]

theorem Shared.mix {v : Stream X (T × Wire n)} (r : Shared c v) (h : m≤n) :
    Shared (c+m+m) (fun x y (i : T × Wire n) => reflect m (fun z => v x y (i.1,z)) i.2) := by
  let a := fun _ _ : X => rest (T:=T) h
  let b := fun _ _ : X => low (T:=T) h
  let w := fun (x y : X) (i : T × Wire n) => reflect m (fun z => v x y (i.1,z)) i.2
  have t : Paths (c+m) a (fun _ _ => id) v := by
    refine Paths.drop (a:=a) (b:=fun _ _ => id) (v:=v)
      (fun _ => Embedding.refl _) (fun _ => keep (low h)) ?_
    exact Paths.move (a:=a) (b:=fun _ _ => id) (f:=b)
      (Paths.map r (fun _ => bundle T h) (fun _ => Embedding.refl _))
  have q : Paths (c+m) a (fun _ _ => id) w := by
    unfold Paths at *; unfold a at t
    have e := t.right (fun _ => mixer T n m) (fun _ => mix_iso h)
    simp only [mix_terms h] at e; exact e
  refine Paths.drop (a:=fun _ _ => id) (b:=fun _ _ => id) (v:=w)
    (fun _ => bundle T h) (fun _ => Embedding.refl _) ?_
  exact Paths.returnWord (a:=a) (b:=fun _ _ => id) (v:=w) (f:=b)
    (q.map (fun _ => Embedding.refl _) (fun _ => keep (low h)))

#print axioms mix_iso
#print axioms Shared.mix
end
end MissingWord.Quantum.Block
