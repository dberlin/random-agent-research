module

public import SlackProtectPrice
public import SlackProtectAbsorb

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular.Slack
open Classical
variable {I E : Type} [Field E] {X : I → Type} {q e : ℕ} {U V Z : (∀ i, X i) → E}
    {S D : ∀ i, Finset (X i)} [Fintype I] [Nonempty I] [∀ i, Fintype (X i)]

/-- Price only the source realization. Traces on every smaller box are included
because the retained box is determined after the deletions. -/
def Moves (q e : ℕ) (U V : (∀ i, X i) → E) (S : ∀ i, Finset (X i)) : Prop :=
  ∀ (R : Set (Pattern I)) (hr : R.Nonempty) (l : ℕ), l < q → l ≤ rank hr U + e →
    ∀ p : Fin l → Pattern I, (∀ j, p j ∈ R) → ∀ D ≤ S, ∀ f t,
      Rigid U p f D t → Rigid V p f D t

theorem Moves.minimum (h : Moves q e U V S) {R : Set (Pattern I)} (hr : R.Nonempty) :
    min q (rank hr V) ≤ min q (rank hr U) := by
  refine le_min (min_le_left _ _) ?_
  rcases lt_or_ge (rank hr U) q with lt | ge
  · obtain ⟨p,ok,a,dep,eq⟩ := ranked hr U
    cases isEmpty_or_nonempty (∀ i, X i) with
    | inl empty => exact (min_le_right _ _).trans (rank_le hr ⟨p,ok,a,dep,fun x => (empty.false x).elim⟩)
    | inr nonempty =>
      obtain ⟨x₀⟩ := nonempty
      let f (j) (i : I) (v : X i) := a j {i} (Function.update x₀ i v)
      have rigid : Rigid U p f S a := by
        refine ⟨a,dep,eq,?_,fun _ _ _ _ _ => rfl⟩
        intro j i hi x
        apply dep j _ hi
        intro k hk
        obtain rfl := Finset.mem_singleton.mp hk
        simp
      obtain ⟨b,db,rep,_⟩ := h R hr _ lt (Nat.le_add_right _ _) p ok S le_rfl f a rigid
      exact (min_le_right _ _).trans (rank_le hr ⟨p,ok,b,db,rep⟩)
  · exact (min_le_left _ _).trans ge

def Same (q e : ℕ) (U V : (∀ i, X i) → E) (S : ∀ i, Finset (X i)) :=
  Moves q e U V S ∧ Moves q e V U S

theorem Same.ranks (h : Same q e U V S) {R : Set (Pattern I)} (hr : R.Nonempty) :
    min q (rank hr V) = min q (rank hr U) := le_antisymm (h.1.minimum hr) (h.2.minimum hr)

private theorem compose (a : Same q e U V S) (b : Moves q e V Z D) (sub : D ≤ S) :
    Moves q e U Z D := by
  intro R hr l hl near p ok B hB f t rigid
  have := a.ranks hr
  exact b R hr l hl (by omega) p ok B hB f t
    (a.1 R hr l hl near p ok B (hB.trans sub) f t rigid)

theorem Same.trans (a : Same q e U V S) (b : Same q e V Z D) (sub : D ≤ S) :
    Same q e U Z D := by
  refine ⟨compose a b.1 sub, ?_⟩
  apply compose (U := Z) (V := V) (D := D) ⟨b.2,b.1⟩ _ le_rfl
  exact fun R hr l hl near p ok B hB => a.2 R hr l hl near p ok B (hB.trans sub)

/-- The transfer step, applied in either direction. The row system comes from
the supplied factors at the *source*, whereas the annihilator is computed on U. -/
theorem move (hn : 3 ≤ Fintype.card I - 1) (s : I) (a c d : X s → E)
    (kill : ∀ l < q, ∀ G : RowSystem X E s l, G.Qualifies e → ∀ H : (∀ i, X i) → E,
      (∀ x v, H (Function.update x s v) = H x) → H ∉ G.space → ∀ y : X s → E,
      (∀ v, (fun x => U (Function.update x s v)) - y v • H ∈ G.space) → a ⬝ᵥ y = 0)
    (off : ∀ v ∈ S s, d v = 0)
    (back : ∀ x, V x = U x - c (x s) * ∑ v, a v * U (Function.update x s v))
    (diff : ∀ x, Z x = V x + d (x s) * ∑ v, a v * U (Function.update x s v)) :
    Moves q e V Z S := by
  intro R hr l hl near p ok D sub f t rigid
  obtain ⟨u,dep,eq,fixed,pins⟩ := rigid
  choose B hb using fun j => ((p j).unique s).exists
  let A : Supplied R V l := ⟨p,ok,u,dep,eq⟩
  let G := suppliedRows A B hb
  let rows (v : X s) (x) := U (Function.update x s v)
  let H := ∑ v, a v • rows v
  have rep (v) : rows v - c v • H ∈ G.space := by
    refine (G.mem _).mpr ⟨fun j x => u j (B j) (Function.update x s v), ?_, ?_⟩
    · intro j x y same
      apply dep j _ (hb j).1
      intro i hi
      by_cases is : i = s
      · subst i; simp
      simp only [Function.update_of_ne is]
      exact same i (Finset.mem_erase.mpr ⟨is,hi⟩)
    · funext x
      have ht := back (Function.update x s v)
      simp only [Function.update_self, Function.update_idem] at ht
      simp only [H,rows,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,← ht,eq]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.prod_erase_mul _ _ (hb j).1]
      have eg := G.dep j (Function.update x s v) x fun i hi =>
        Function.update_of_ne (by rintro rfl; exact hi (G.contains j)) _ _
      exact congrArg (· * u j (B j) (Function.update x s v)) eg
  obtain ⟨r,rd,zero,delta⟩ := G.absorb hn (supplied_qualifies A B hb hr e near) a rows
    (by simp [rows]) (kill l hl) c rep
  let w (j : Fin l) (C : Finset I) (x : ∀ i, X i) :=
    if C = B j then u j C x + d (x s) * r j x else u j C x
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · intro j C hc x y h
    by_cases he : C = B j
    · subst C
      have re := rd j x y fun i hi => h i (Finset.mem_erase.mp hi).2
      simp only [w,ite_true,dep j _ hc x y h,h s (hb j).2,re]
    · simp only [w,ite_eq_right he,dep j C hc x y h]
  · intro x
    have atx := congrFun delta x
    simp only [rows,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply] at atx
    rw [diff,eq,atx,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.prod_erase_mul _ _ (hb j).1, ← Finset.prod_erase_mul (p j).parts
      (fun C => w j C x) (hb j).1]
    have same : (∏ C ∈ (p j).parts.erase (B j), w j C x) = G.gen j x := by
      apply Finset.prod_congr rfl
      intro C hc
      simp only [w,ite_eq_right (Finset.mem_erase.mp hc).1,A]
    rw [same]
    change G.gen j x * u j (B j) x + _ = _
    simp only [w,ite_true,mul_add,mul_left_comm (d (x s))]
  · intro j i hi x
    by_cases he : {i} = B j
    · have si : s = i := Finset.mem_singleton.mp (he.symm ▸ (hb j).2 : s ∈ ({i} : Finset I))
      have empty : (B j).erase s = ∅ := by rw [← he,si,Finset.erase_singleton]
      simp [w,zero j empty,fixed j i hi]
    · simp only [w,ite_eq_right he,fixed j i hi]
  · intro j C hc x hx
    rw [← pins j C hc x hx]
    by_cases h : C = B j
    · subst C; simp [w,off _ (sub s (hx s (hb j).2))]
    · simp [w,h]

#check Same.ranks
#print axioms Same.ranks
#check move
#print axioms move
end SliceCore.Block.Rectangular.Slack
