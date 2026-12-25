module

public import PrimaryStepBatch
public import PrimaryStepDetect

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList.Primary
open Classical Finset PrimaryBuild

variable {I P F : Type} {X Y Z : I → Type} {A J : Finset I} {d : I} {n l t r : ℕ}
  {c : Fin n → Cut I} {b : Fin l → Cut I}

abbrev Slots (n l t : ℕ) := Fin n ⊕ Fin l ⊕ Unit ⊕ Fin t

theorem slot_card : Fintype.card (Slots n l t) = n + l + 1 + t := by
  simp [Slots,add_assoc]

def batchCut (hJ : J ⊆ A) (fresh : ∃ i, i ∉ insert d A) : Cut I :=
  ⟨insert d J,insert_nonempty _ _,by
    obtain ⟨i,hi⟩ := fresh
    exact ⟨i,fun h => hi (insert_subset_insert d hJ h)⟩⟩

def stepList (c : Fin n → Cut I) (b : Fin l → Cut I) (t : ℕ)
    (ne : A.Nonempty) (hd : d ∉ A) (hJ : J ⊆ A) (fresh : ∃ i, i ∉ insert d A) :
    Slots n l t → Cut I :=
  Sum.elim c (Sum.elim b (Sum.elim (fun _ => ⟨A,ne,d,hd⟩)
    (fun _ => batchCut hJ fresh)))

/-- The old and auxiliary lists, a single full-prefix link, and `t` copies of J ∪ {d}. -/
def stepCuts (c : Fin n → Cut I) (b : Fin l → Cut I) (t : ℕ)
    (ne : A.Nonempty) (hd : d ∉ A) (hJ : J ⊆ A) (fresh : ∃ i, i ∉ insert d A) :
    Fin (n + l + 1 + t) → Cut I := number (stepList c b t ne hd hJ fresh) slot_card

theorem stepCuts_early (ec : ∀ k, (c k).fixed ⊆ A) (eb : ∀ k, (b k).fixed ⊆ A)
    (t : ℕ) (ne : A.Nonempty) (hd : d ∉ A) (hJ : J ⊆ A) (fresh : ∃ i, i ∉ insert d A) :
    ∀ k, (stepCuts c b t ne hd hJ fresh k).fixed ⊆ insert d A := by
  refine number_early (c := stepList c b t ne hd hJ fresh) slot_card ?_
  rintro (k | k | _ | _)
  · exact (ec k).trans (subset_insert _ _)
  · exact (eb k).trans (subset_insert _ _)
  · exact subset_insert _ _
  · exact insert_subset_insert d hJ

variable [Fintype I] [Field F] [∀ i, Nonempty (Y i)] [∀ i, Nonempty (Z i)]
  [∀ i, Nonempty (X i)] {p : P → ∀ i, Y i}

/-- Arbitrary axiswise embeddings on the active prefix suffice. No coordinate
constraints are imposed on a label outside the enlarged prefix. -/
theorem step (old : Primary A F c p) (aux : Auxiliary Z A J F b r)
    (ec : ∀ k, (c k).fixed ⊆ A) (eb : ∀ k, (b k).fixed ⊆ A)
    (ne : A.Nonempty) (hd : d ∉ A) (hJ : J ⊆ A) (fresh : ∃ i, i ∉ insert d A)
    (hr : 0 < r) (emb : ∀ i ∈ A, (Y i ⊕ Z i) ↪ X i) (letter : Fin (t*r+1) ↪ X d)
    {q : P × Fin (t*r+1) → ∀ i, X i}
    (prefix_eq : ∀ s i (hi : i ∈ A), q s i = emb i hi (.inl (p s.1 i)))
    (letter_eq : ∀ s, q s d = letter s.2) :
    Primary (insert d A) F (stepCuts c b t ne hd hJ fresh) q := by
  let e (i : I) (y : Y i) := if hi : i ∈ A then emb i hi (.inl y) else Classical.arbitrary (X i)
  let a (i : I) (z : Z i) := if hi : i ∈ A then emb i hi (.inr z) else Classical.arbitrary (X i)
  have ie : ∀ i ∈ A, Function.Injective (e i) := by
    intro i hi y y' eq
    simpa [e,hi,(emb i hi).injective.eq_iff] using eq
  have ia : ∀ i ∈ A, Function.Injective (a i) := by
    intro i hi y y' eq
    simpa [a,hi,(emb i hi).injective.eq_iff] using eq
  have sep : ∀ i ∈ A, ∀ y w, e i y ≠ a i w := by
    intro i hi y w
    simp [e,a,hi,(emb i hi).injective.eq_iff]
  have same : ∀ i, i ∉ A → ∀ y w, e i y = a i w := by
    intro i hi y w
    simp [e,a,hi]
  have row_eq (s) : point (insert d A) F (q s) = fun x =>
      copy e A (point A F (p s.1)) x * (if x d = letter s.2 then 1 else 0) := by
    have eq : ∀ i ∈ A, q s i = e i (p s.1 i) := by
      intro i hi
      simp only [e,dite_eq_left hi,prefix_eq s i hi]
    rw [point_copy ie eq,letter_eq]
  obtain ⟨h,ψ,w,v,dh,kh,ker,dw,dv,pair⟩ := aux
  let j₀ : Fin r := ⟨0,hr⟩
  let normal (z : ∀ i, Z i) := w j₀ z * v j₀ z
  have dn : Dep A normal := dep_pair hJ dw dv j₀ j₀
  have hn : ψ normal = 1 := (pair j₀ j₀).trans (ite_eq_left rfl)
  let C := stepList c b t ne hd hJ fresh
  refine primary_number (c := C) slot_card ?_
  rintro ⟨s,p₀⟩
  obtain ⟨g,φ,dg,other,kg,nz⟩ := old s
  let row := point A F (p s)
  have dr : Dep A row := dep_point A (p s)
  let B (k : Fin t) := batch a J w (weight letter p₀ k)
  let G : Slots n l t → (∀ i, X i) → F := Sum.elim (copied e c g) (Sum.elim (copied a b h)
    (Sum.elim (fun _ => link e a A row normal) B))
  refine ⟨G,detect e a (letter p₀) φ ψ row,?_,?_,?_,?_⟩
  · rintro (k | k | _ | k)
    · exact dep_copy e (dg k)
    · exact dep_copy a (dh k)
    · intro x y hxy
      exact congrArg₂ (· - ·) (dep_copy e dr x y hxy) (dep_copy a dn x y hxy)
    · exact dep_batch a dw (weight letter p₀ k)
  · rintro ⟨s',p'⟩ neq
    rw [row_eq]
    by_cases hs : s' = s
    · subst s'
      have different : p' ≠ p₀ := fun eq => neq (by rw [eq])
      obtain ⟨m,hm⟩ := Fin.exists_succAbove_eq different
      obtain ⟨⟨k,j⟩,hkj⟩ := finProdFinEquiv.surjective m
      subst m p'
      let l : X d → F := weight letter p₀ k j
      have kernel (f) (df : Dep A f) (zero : ψ f = 0) (u : X d → F) :
          Gen C G (fun x => copy a A f x * u (x d)) := by
        have gen : Gen b h f := ker f df zero
        exact ((gen.lift hd eb a u).left _ _).right _ _
      have slot (u : (∀ i, X i) → F) (du : Dep (univ \ insert d J) u) :
          Gen C G (fun x => B k x * u x) :=
        Gen.single (c := C) (g := G) (.inr (.inr (.inr k))) du
      have transfer := gen_batch hd hJ dn hn dw dv pair kernel (weight letter p₀ k) slot j
      have dl : Dep (univ \ A) (fun x : ∀ i, X i => l (x d)) :=
        fun _ _ he => congrArg l (he d (mem_sdiff.mpr ⟨mem_univ _,hd⟩))
      have bridge : Gen C G (fun x => link e a A row normal x * l (x d)) :=
        Gen.single (c := C) (g := G) (.inr (.inr (.inl ()))) dl
      have eq : (fun x => link e a A row normal x * l (x d)) +
          (fun x => copy a A normal x * l (x d)) = (fun x => copy e A row x * l (x d)) := by
        funext x; simp only [Pi.add_apply,link,sub_mul,sub_add_cancel]
      change Gen C G (fun x => copy e A row x * l (x d))
      rw [← eq]
      exact bridge.add transfer
    · have gen : Gen c g (point A F (p s')) := other s' hs
      exact (gen.lift hd ec e (fun z => if z = letter p' then 1 else 0)).left _ _
  · have zero (k : Fin t) (x : ∀ i, X i) (hz : x d = letter p₀) : B k x = 0 := by
      unfold B batch
      exact sum_eq_zero fun i _ => by rw [hz,weight_omit,mul_zero]
    exact kill_all hd ie ia sep same ne (letter p₀) dr dn hn ec eb dg dh kg kh zero
      (C := ⟨A,ne,d,hd⟩) (D := batchCut hJ fresh) rfl
  · rw [row_eq]
    exact detects hd ie sep ne (letter p₀) dr nz ψ

#check stepCuts_early
#print axioms stepCuts_early
#check step
#print axioms step
end SliceCore.Block.Joint.TwoList.Primary
