module

public import PrimaryStepInduction

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList.Primary
open Classical Finset PrimaryBuild

variable {I P F : Type} {X Y Z : I → Type} {A J : Finset I} {a b d : I} {n l t r : ℕ}

def baseList (ab : a ≠ b) (t : ℕ) : Fin t ⊕ Fin t → Cut I :=
  Sum.elim (fun _ => single a b ab) (fun _ => single b a ab.symm)

def baseCuts (ab : a ≠ b) (t : ℕ) : Fin ((t-1) + (t-1)) → Cut I :=
  number (baseList ab (t-1)) (by simp)

theorem baseCuts_early (ab : a ≠ b) (t : ℕ) :
    ∀ k, (baseCuts ab t k).fixed ⊆ ({a,b} : Finset I) := by
  refine number_early (c := baseList ab (t-1)) (by simp) ?_
  rintro (k | k) <;> simp [baseList,single]

variable [Fintype I]

/-- The two singleton families can omit the two excluded letters entirely. -/
theorem base [Field F] (ab : a ≠ b) (ea : Fin t ↪ X a) (eb : Fin t ↪ X b)
    {p : Fin t × Fin t → ∀ i, X i} (ha : ∀ s, p s a = ea s.1) (hb : ∀ s, p s b = eb s.2) :
    Primary {a,b} F (baseCuts ab t) p := by
  cases t with
  | zero => exact fun s => Fin.elim0 s.1
  | succ t =>
    refine primary_number (c := baseList ab t) (by simp) ?_
    intro s
    let ga (i : Fin t) (x : ∀ i, X i) : F := if x a = ea (s.1.succAbove i) then 1 else 0
    let gb (i : Fin t) (x : ∀ i, X i) : F := if x b = eb (s.2.succAbove i) then 1 else 0
    let g := Sum.elim ga gb
    refine ⟨g,LinearMap.proj (p s),?_,?_,?_,?_⟩
    · rintro (k|k)
      · exact slice_fixed ab (fun z => if z = ea (s.1.succAbove k) then 1 else 0)
      · exact slice_fixed ab.symm (fun z => if z = eb (s.2.succAbove k) then 1 else 0)
    · intro z ne
      by_cases h : z.1 = s.1
      · have diff : z.2 ≠ s.2 := fun h' => ne (Prod.ext h h')
        obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq diff
        let u (x : ∀ i, X i) : F := if x a = p z a then 1 else 0
        have du : Dep (single b a ab.symm).rest u := by
          intro x y eq
          simp only [u,eq a (by simp [Cut.rest,single,ab])]
        have eq : point {a,b} F (p z) = fun x => g (.inr k) x * u x := by
          funext x
          simp only [point,forall_mem_insert,mem_singleton,forall_eq,g,Sum.elim_inr,gb,hk,hb,u,
            mul_ite,mul_one,mul_zero,ite_and]
        rw [eq]
        exact Gen.single (c := baseList ab t) (g := g) (f := u) (.inr k) du
      · obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq h
        let u (x : ∀ i, X i) : F := if x b = p z b then 1 else 0
        have du : Dep (single a b ab).rest u := by
          intro x y eq
          simp only [u,eq b (by simp [Cut.rest,single,ab.symm])]
        have eq : point {a,b} F (p z) = fun x => g (.inl k) x * u x := by
          funext x
          simp only [point,forall_mem_insert,mem_singleton,forall_eq,g,Sum.elim_inl,ga,hk,ha,u,
            ite_mul,one_mul,zero_mul,ite_and]
        rw [eq]
        exact Gen.single (c := baseList ab t) (g := g) (f := u) (.inl k) du
    · intro u _
      change ∑ k, g k (p s) * u k (p s) = 0
      refine sum_eq_zero ?_
      rintro (k|k) _
      · have h := (Fin.succAbove_ne s.1 k).symm
        simp [g,ga,ha,ea.injective.eq_iff,h]
      · have h := (Fin.succAbove_ne s.2 k).symm
        simp [g,gb,hb,eb.injective.eq_iff,h]
    · change point {a,b} F (p s) (p s) ≠ 0
      simp [point]

variable [∀ i, Nonempty (X i)]

/-- Choose both distinguished coordinate subsets before introducing the field. -/
theorem base_of_card [∀ i, Fintype (X i)] (ab : a ≠ b)
    (ha : t ≤ Fintype.card (X a)) (hb : t ≤ Fintype.card (X b)) :
    ∃ (cuts : Fin ((t-1) + (t-1)) → Cut I) (p : Fin t × Fin t → ∀ i, X i),
      (∀ k, (cuts k).fixed ⊆ ({a,b} : Finset I)) ∧ ∀ F : Type, ∀ [Field F], Primary {a,b} F cuts p := by
  obtain ⟨ea⟩ := Function.Embedding.nonempty_of_card_le (α := Fin t) (β := X a) (by simpa using ha)
  obtain ⟨eb⟩ := Function.Embedding.nonempty_of_card_le (α := Fin t) (β := X b) (by simpa using hb)
  let p (s : Fin t × Fin t) := Function.update (Function.update
    (fun i => Classical.arbitrary (X i)) a (ea s.1)) b (eb s.2)
  refine ⟨baseCuts ab t,p,baseCuts_early ab t,fun F _ => base ab ea eb ?_ ?_⟩
  · intro s; simp [p,ab]
  · intro s; simp [p]

variable [∀ i, Nonempty (Y i)] [∀ i, Nonempty (Z i)]
  {c : Fin n → Cut I} {u : Fin l → Cut I} {p : P → ∀ i, Y i}

/-- A common list and common labels in any prescribed embeddings. -/
theorem step_uniform (old : ∀ F : Type, ∀ [Field F], Primary A F c p)
    (aux : ∀ F : Type, ∀ [Field F], Auxiliary Z A J F u r)
    (ec : ∀ k, (c k).fixed ⊆ A) (eu : ∀ k, (u k).fixed ⊆ A)
    (ne : A.Nonempty) (hd : d ∉ A) (hJ : J ⊆ A) (fresh : ∃ i, i ∉ insert d A)
    (hr : 0 < r) (emb : ∀ i ∈ A, (Y i ⊕ Z i) ↪ X i) (letter : Fin (t*r+1) ↪ X d) :
    ∃ (cuts : Fin (n+l+1+t) → Cut I) (q : P × Fin (t*r+1) → ∀ i, X i),
      (∀ k, (cuts k).fixed ⊆ insert d A) ∧
      (∀ s i (hi : i ∈ A), q s i = emb i hi (.inl (p s.1 i))) ∧
      (∀ s, q s d = letter s.2) ∧ ∀ F : Type, ∀ [Field F], Primary (insert d A) F cuts q := by
  let q (s : P × Fin (t*r+1)) := Function.update
    (fun i => if hi : i ∈ A then emb i hi (.inl (p s.1 i)) else Classical.arbitrary (X i)) d (letter s.2)
  have hq (s) (i) (hi : i ∈ A) : q s i = emb i hi (.inl (p s.1 i)) := by
    have h : i ≠ d := fun he => hd (he ▸ hi)
    simp [q,h,hi]
  have hl (s) : q s d = letter s.2 := by simp [q]
  exact ⟨stepCuts c u t ne hd hJ fresh,q,stepCuts_early ec eu t ne hd hJ fresh,hq,hl,
    fun F _ => step (old F) (aux F) ec eu ne hd hJ fresh hr emb letter hq hl⟩

/-- Cardinal version for recursion; no length inequalities on dummy alphabets. -/
theorem step_of_card [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (Z i)]
    (old : ∀ F : Type, ∀ [Field F], Primary A F c p)
    (aux : ∀ F : Type, ∀ [Field F], Auxiliary Z A J F u r)
    (ec : ∀ k, (c k).fixed ⊆ A) (eu : ∀ k, (u k).fixed ⊆ A)
    (ne : A.Nonempty) (hd : d ∉ A) (hJ : J ⊆ A) (fresh : ∃ i, i ∉ insert d A)
    (hr : 0 < r) (space : ∀ i ∈ A, Fintype.card (Y i) + Fintype.card (Z i) ≤ Fintype.card (X i))
    (letters : t*r+1 ≤ Fintype.card (X d)) :
    ∃ (cuts : Fin (n+l+1+t) → Cut I) (q : P × Fin (t*r+1) → ∀ i, X i),
      (∀ k, (cuts k).fixed ⊆ insert d A) ∧ ∀ F : Type, ∀ [Field F], Primary (insert d A) F cuts q := by
  have room (i) (hi : i ∈ A) : Nonempty ((Y i ⊕ Z i) ↪ X i) :=
    Function.Embedding.nonempty_of_card_le (by simpa using space i hi)
  let emb (i) (hi : i ∈ A) := Classical.choice (room i hi)
  obtain ⟨letter⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (t*r+1)) (β := X d)
    (by simpa using letters)
  obtain ⟨cuts,q,early,_,_,sys⟩ := step_uniform old aux ec eu ne hd hJ fresh hr emb letter
  exact ⟨cuts,q,early,sys⟩

#check base
#print axioms base
#check base_of_card
#print axioms base_of_card
#check step_uniform
#print axioms step_uniform
#check step_of_card
#print axioms step_of_card
end SliceCore.Block.Joint.TwoList.Primary
