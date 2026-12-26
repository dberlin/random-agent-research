module
public import Defs
public import FO4
public import TransferGraph
public import YESTransfer

/-!
# Exact Isomorphism and Nonisomorphism Transfer

This file proves that two colored matrix graphs `G₀` and `G₁` on the same schema `S`
are colored-isomorphic (`ColoredIso G₀ G₁`) if and only if their uncolored subcubic
transfer graphs `transferGraph G₀ L P hL hP` and `transferGraph G₁ L P hL hP` are
isomorphic as uncolored simple graphs (`≃g`).

Main exported items:
1. `ColoredIso G₀ G₁`: color-preserving graph isomorphism between `G₀` and `G₁`.
2. `coloredIso_to_transferIso`: forward lift via `liftPerm`.
3. `fo4_eval_iso`: preservation of `FO4` formulas under graph isomorphisms `≃g`.
4. `transferIso_to_coloredIso`: converse projection by restricting an uncolored
   isomorphism to canonical representatives `rep L P`.
5. `transferIso_iff_coloredIso` and `nonIso_transfer`: equivalence and nonisomorphism
   transfer corollary.
-/

@[expose] public section

namespace WlTransfer

/-! ### Colored Graph Isomorphism -/

/-- Color-preserving graph isomorphism between two colored matrix graphs on schema `S`. -/
structure ColoredIso {S : ColoredMatrixSchema} (G₀ G₁ : ColoredMatrixGraph S) where
  toEquiv : OrigVertex S ≃ OrigVertex S
  map_color : ∀ v, (toEquiv v).color = v.color
  map_adj : ∀ u v, G₀.toSimpleGraph.Adj u v ↔ G₁.toSimpleGraph.Adj (toEquiv u) (toEquiv v)

/-! ### Forward Lift -/

/-- Forward lift: any colored isomorphism `φ : ColoredIso G₀ G₁` lifts via `liftPerm`
to an uncolored simple-graph isomorphism between the transfer graphs. -/
def coloredIso_to_transferIso {S : ColoredMatrixSchema}
    {G₀ G₁ : ColoredMatrixGraph S}
    (L P : ℕ) (hL : Odd L ∧ (L = 3 ∨ 23 ≤ L)) (hP : 3 ≤ P)
    (φ : ColoredIso G₀ G₁) :
    (transferGraph G₀ L P hL hP) ≃g (transferGraph G₁ L P hL hP) where
  toEquiv := liftPerm φ.toEquiv φ.map_color
  map_rel_iff' := by
    intro x y
    exact (liftPerm_adj_iff G₀ G₁ hL hP φ.toEquiv φ.map_color
      (fun vx vy _ _ => φ.map_adj vx vy)).symm

/-! ### `FO4` Preservation Under Graph Isomorphism -/

/-- Any simple-graph isomorphism `Φ : G₀ ≃g G₁` preserves the truth value of every
`FO4` formula. -/
theorem fo4_eval_iso {V₀ V₁ : Type*} {G₀ : SimpleGraph V₀} {G₁ : SimpleGraph V₁}
    (Φ : G₀ ≃g G₁) (φ : FO4) (env : Fin 4 → V₀) :
    φ.eval G₀ env ↔ φ.eval G₁ (Φ ∘ env) := by
  induction φ generalizing env with
  | eq i j =>
      simp only [FO4.eval_eq, Function.comp_apply]
      exact Φ.injective.eq_iff.symm
  | adj i j =>
      simp only [FO4.eval_adj, Function.comp_apply]
      exact Φ.map_adj_iff.symm
  | not φ ih =>
      exact not_congr (ih env)
  | and φ ψ ihφ ihψ =>
      exact and_congr (ihφ env) (ihψ env)
  | ex i φ ih =>
      simp only [FO4.eval_ex]
      constructor
      · rintro ⟨v, hv⟩
        refine ⟨Φ v, ?_⟩
        have hupd : Φ ∘ Function.update env i v = Function.update (Φ ∘ env) i (Φ v) := by
          funext k
          by_cases h : k = i
          · subst h; simp
          · simp [h]
        rw [← hupd]
        exact (ih _).mp hv
      · rintro ⟨w, hw⟩
        refine ⟨Φ.symm w, ?_⟩
        have hupd : Φ ∘ Function.update env i (Φ.symm w) = Function.update (Φ ∘ env) i w := by
          funext k
          by_cases h : k = i
          · subst h; simp
          · simp [h]
        rw [← hupd] at hw
        exact (ih _).mpr hw

/-! ### Converse Projection -/

lemma transferIso_maps_rep {S : ColoredMatrixSchema}
    {G₀ G₁ : ColoredMatrixGraph S}
    (L P : ℕ) (hL : Odd L ∧ (L = 3 ∨ 23 ≤ L)) (hP : 3 ≤ P)
    (Φ : (transferGraph G₀ L P hL hP) ≃g (transferGraph G₁ L P hL hP))
    (x : OrigVertex S) :
    ∃ x' : OrigVertex S, Φ (rep L P x) = rep L P x' ∧ x'.color = x.color := by
  cases x with
  | bit i u =>
      have h0 : (isBitRepFO i 0).eval (transferGraph G₀ L P hL hP)
          (fun _ => rep L P (.bit i u)) :=
        (eval_isBitRepFO G₀ L P hL hP i 0 _).mpr ⟨u, rfl⟩
      have h1 := (fo4_eval_iso Φ (isBitRepFO i 0) (fun _ => rep L P (.bit i u))).mp h0
      obtain ⟨u', hu'⟩ := (eval_isBitRepFO G₁ L P hL hP i 0 _).mp h1
      exact ⟨.bit i u', hu', rfl⟩
  | triple j v =>
      have h0 : (isTripleRepFO L j 0).eval (transferGraph G₀ L P hL hP)
          (fun _ => rep L P (.triple j v)) :=
        (eval_isTripleRepFO G₀ L P hL hP j 0 _).mpr ⟨v, rfl⟩
      have h1 := (fo4_eval_iso Φ (isTripleRepFO L j 0) (fun _ => rep L P (.triple j v))).mp h0
      obtain ⟨v', hv'⟩ := (eval_isTripleRepFO G₁ L P hL hP j 0 _).mp h1
      exact ⟨.triple j v', hv', rfl⟩

lemma transferIso_preserves_bit_triple_adj {S : ColoredMatrixSchema}
    {G₀ G₁ : ColoredMatrixGraph S}
    (L P : ℕ) (hL : Odd L ∧ (L = 3 ∨ 23 ≤ L)) (hP : 3 ≤ P)
    (Φ : (transferGraph G₀ L P hL hP) ≃g (transferGraph G₁ L P hL hP))
    (i : S.BitClass) (u u' : Fin (S.bitSize i))
    (j : S.TripleClass) (v v' : Fin 4)
    (hu : Φ (rep L P (.bit i u)) = rep L P (.bit i u'))
    (hv : Φ (rep L P (.triple j v)) = rep L P (.triple j v')) :
    G₀.adj i u j v ↔ G₁.adj i u' j v' := by
  by_cases hj : j ∈ S.incTriples i
  · let env₀ : Fin 4 → TransferVertex S L P :=
      fun k => if k = 0 then rep L P (.bit i u) else rep L P (.triple j v)
    have hpres := fo4_eval_iso Φ (origAdjFO L i j hj 0 1) env₀
    rw [eval_origAdjFO G₀ L P hL hP, eval_origAdjFO G₁ L P hL hP] at hpres
    have h0 : (Φ ∘ env₀) 0 = TransferVertex.bitRep S L P i u' := by
      simpa [env₀, rep] using hu
    have h1 : (Φ ∘ env₀) 1 = .tripleCenter j v' := by
      have h10 : ¬ ((1 : Fin 4) = 0) := by decide
      simpa [env₀, h10, rep] using hv
    constructor
    · intro hadj0
      obtain ⟨u₁, v₁, hu₁, hv₁, hadj1⟩ := hpres.mp ⟨u, v, by simp [env₀, rep], by simp [env₀, rep], hadj0⟩
      have hu_eq : u' = u₁ := by
        rw [h0] at hu₁
        dsimp [TransferVertex.bitRep] at hu₁
        injection hu₁ with _ h2 _
      have hv_eq : v' = v₁ := by
        rw [h1] at hv₁
        injection hv₁ with _ h2
      rwa [hu_eq, hv_eq]
    · intro hadj1
      obtain ⟨u₁, v₁, hu₁, hv₁, hadj0⟩ := hpres.mpr ⟨u', v', h0, h1, hadj1⟩
      have hu_eq : u = u₁ := by
        simp only [env₀, ↓reduceIte, rep, TransferVertex.bitRep] at hu₁
        injection hu₁ with _ h2 _
      have hv_eq : v = v₁ := by
        have h10 : ¬ ((1 : Fin 4) = 0) := by decide
        simp only [env₀, h10, ↓reduceIte, rep] at hv₁
        injection hv₁ with _ h2
      rwa [hu_eq, hv_eq]
  · exact ⟨fun h => (hj (G₀.adj_only_inc i u j v h)).elim,
      fun h => (hj (G₁.adj_only_inc i u' j v' h)).elim⟩

/-- Converse projection: any uncolored simple-graph isomorphism between the transfer graphs
restricts on canonical representatives `rep L P` to a colored isomorphism `ColoredIso G₀ G₁`. -/
noncomputable def transferIso_to_coloredIso {S : ColoredMatrixSchema}
    {G₀ G₁ : ColoredMatrixGraph S}
    (L P : ℕ) (hL : Odd L ∧ (L = 3 ∨ 23 ≤ L)) (hP : 3 ≤ P)
    (Φ : (transferGraph G₀ L P hL hP) ≃g (transferGraph G₁ L P hL hP)) :
    ColoredIso G₀ G₁ := by
  have hmap := fun x => transferIso_maps_rep L P hL hP Φ x
  choose fFun hfRep hfCol using hmap
  have hfInj : Function.Injective fFun := by
    intro x y h
    apply rep_injective L P
    apply Φ.injective
    rw [hfRep x, hfRep y, h]
  have hfBij : Function.Bijective fFun :=
    Finite.injective_iff_bijective.mp hfInj
  let e : OrigVertex S ≃ OrigVertex S := Equiv.ofBijective fFun hfBij
  have heRep : ∀ x, Φ (rep L P x) = rep L P (e x) := hfRep
  have heCol : ∀ x, (e x).color = x.color := hfCol
  refine ⟨e, heCol, ?_⟩
  intro x y
  cases x with
  | bit i u =>
      cases hx : e (.bit i u) with
      | triple _ _ =>
          have hc := heCol (.bit i u)
          rw [hx] at hc
          simp [OrigVertex.color] at hc
      | bit i' u' =>
          have hi : i' = i := by
            have hc := heCol (.bit i u)
            rw [hx] at hc
            exact Sum.inl.inj hc
          subst i'
          cases y with
          | bit i₂ u₂ =>
              cases hy : e (.bit i₂ u₂) with
              | bit _ _ => simp
              | triple _ _ =>
                  have hc := heCol (.bit i₂ u₂)
                  rw [hy] at hc
                  simp [OrigVertex.color] at hc
          | triple j v =>
              cases hy : e (.triple j v) with
              | bit _ _ =>
                  have hc := heCol (.triple j v)
                  rw [hy] at hc
                  simp [OrigVertex.color] at hc
              | triple j' v' =>
                  have hj : j' = j := by
                    have hc := heCol (.triple j v)
                    rw [hy] at hc
                    exact Sum.inr.inj hc
                  subst j'
                  simp only [ColoredMatrixGraph.toSimpleGraph_adj_bit_triple]
                  exact transferIso_preserves_bit_triple_adj L P hL hP Φ i u u' j v v'
                    (by rw [heRep, hx]) (by rw [heRep, hy])
  | triple j v =>
      cases hx : e (.triple j v) with
      | bit _ _ =>
          have hc := heCol (.triple j v)
          rw [hx] at hc
          simp [OrigVertex.color] at hc
      | triple j' v' =>
          have hj : j' = j := by
            have hc := heCol (.triple j v)
            rw [hx] at hc
            exact Sum.inr.inj hc
          subst j'
          cases y with
          | triple j₂ v₂ =>
              cases hy : e (.triple j₂ v₂) with
              | triple _ _ => simp
              | bit _ _ =>
                  have hc := heCol (.triple j₂ v₂)
                  rw [hy] at hc
                  simp [OrigVertex.color] at hc
          | bit i u =>
              cases hy : e (.bit i u) with
              | triple _ _ =>
                  have hc := heCol (.bit i u)
                  rw [hy] at hc
                  simp [OrigVertex.color] at hc
              | bit i' u' =>
                  have hi : i' = i := by
                    have hc := heCol (.bit i u)
                    rw [hy] at hc
                    exact Sum.inl.inj hc
                  subst i'
                  simp only [ColoredMatrixGraph.toSimpleGraph_adj_triple_bit]
                  exact transferIso_preserves_bit_triple_adj L P hL hP Φ i u u' j v v'
                    (by rw [heRep, hy]) (by rw [heRep, hx])

/-! ### Exact Isomorphism Equivalence and Nonisomorphism Transfer -/

/-- Exact isomorphism transfer: the uncolored transfer graphs are isomorphic if and only if
the original colored matrix graphs are colored-isomorphic. -/
theorem transferIso_iff_coloredIso {S : ColoredMatrixSchema}
    (G₀ G₁ : ColoredMatrixGraph S)
    (L P : ℕ) (hL : Odd L ∧ (L = 3 ∨ 23 ≤ L)) (hP : 3 ≤ P) :
    Nonempty ((transferGraph G₀ L P hL hP) ≃g (transferGraph G₁ L P hL hP)) ↔
      Nonempty (ColoredIso G₀ G₁) :=
  ⟨fun ⟨Φ⟩ => ⟨transferIso_to_coloredIso L P hL hP Φ⟩,
   fun ⟨φ⟩ => ⟨coloredIso_to_transferIso L P hL hP φ⟩⟩

/-- Nonisomorphism transfer: if `G₀` and `G₁` have no colored isomorphism, then their
uncolored transfer graphs have no simple-graph isomorphism. -/
theorem nonIso_transfer {S : ColoredMatrixSchema}
    (G₀ G₁ : ColoredMatrixGraph S)
    (L P : ℕ) (hL : Odd L ∧ (L = 3 ∨ 23 ≤ L)) (hP : 3 ≤ P) :
    IsEmpty (ColoredIso G₀ G₁) →
      IsEmpty ((transferGraph G₀ L P hL hP) ≃g (transferGraph G₁ L P hL hP)) := by
  intro h
  refine ⟨fun Φ => h.false (transferIso_to_coloredIso L P hL hP Φ)⟩

end WlTransfer
