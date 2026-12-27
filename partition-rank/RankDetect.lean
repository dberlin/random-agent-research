module

public import RankCoins
public import RankMinors
public import RankMarks

@[expose] public section
noncomputable section
namespace PartitionRank.Detect
open Classical Finset Coins Matrix MvPolynomial

variable {X σ F K : Type*} [Field F] [Field K] {n t : ℕ}

def labels (u : Fin n → X) := univ.image u

theorem labels_card {u : Fin n → X} (hu : Function.Injective u) : (labels u).card = n := by
  rw [labels,card_image_of_injective _ hu,card_univ,Fintype.card_fin]

theorem survivors (u : Fin n → X) (b : Bool) (c : X → Bool) (h : t ≤ hits (labels u) b c) :
    ∃ v : Fin t → Fin n, Function.Injective v ∧ ∀ i, c (u (v i)) = b := by
  let s := univ.filter fun i => c (u i) = b
  have bound : t ≤ s.card := by
    apply le_trans h
    apply le_trans _ (card_image_le (f := u) (s := s))
    apply card_le_card
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,he⟩,rfl⟩
  let g : Fin t → s := fun i => (Fintype.equivFin s).symm ⟨i.val,by rw [Fintype.card_coe]; omega⟩
  have inj : Function.Injective g := by
    intro i j h
    have e := congrArg Fin.val ((Fintype.equivFin s).symm.injective h)
    exact Fin.ext e
  exact ⟨fun i => (g i).val,Subtype.val_injective.comp inj,fun i => (mem_filter.mp (g i).property).2⟩

def minor (M : X → X → F) (u v : Fin n → X) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j => M (u i) (v j)

theorem rows_inj {M : X → X → F} {u v : Fin n → X} (h : (minor M u v).det ≠ 0) :
    Function.Injective u := by
  intro i j eq
  by_contra ne
  apply h
  apply Matrix.det_zero_of_row_eq ne
  funext k
  simp [minor,eq]

theorem cols_inj {M : X → X → F} {u v : Fin n → X} (h : (minor M u v).det ≠ 0) :
    Function.Injective v := by
  apply rows_inj (M := fun x y => M y x) (v := u)
  change (minor M u v)ᵀ.det ≠ 0
  rwa [det_transpose]

def polyMinor (P : X → X → MvPolynomial σ F) (u v : Fin n → X) :=
  (Matrix.of fun i j => P (u i) (v j)).det

theorem evaluate (P : X → X → MvPolynomial σ F) (u v : Fin n → X)
    (φ : MvPolynomial σ F →+* K) :
    φ (polyMinor P u v) = (minor (fun x y => φ (P x y)) u v).det := by
  simp only [polyMinor,Matrix.det_apply',map_sum,map_mul,map_prod,map_intCast,minor,of_apply]

theorem degree (P : X → X → MvPolynomial σ F) (u v : Fin n → X) (D : ℕ)
    (hd : ∀ x y, (P x y).totalDegree ≤ D) : (polyMinor P u v).totalDegree ≤ n * D := by
  rw [polyMinor,Matrix.det_apply']
  apply totalDegree_finsetSum_le
  intro e _
  apply (totalDegree_mul _ _).trans
  have hs : ((↑(Equiv.Perm.sign e) : ℤ) : MvPolynomial σ F).totalDegree = 0 := by
    rw [← map_intCast (C : F →+* MvPolynomial σ F),totalDegree_C]
  rw [hs,zero_add]
  apply (totalDegree_finsetProd _ _).trans
  simpa using sum_le_sum (s := univ) (fun i _ => hd (u (e i)) (v i))

/-- A fair cut must keep at least `r+1` independent rows of a nonzero
second-stage minor unless it already failed the first-stage column test. -/
theorem incompatible {M : X → X → F} {u v : Fin n → X} (hm : (minor M u v).det ≠ 0)
    (c : X → Bool) (hv : ∀ i, c (v i) = true) {r : ℕ} (hr : 4*r < n)
    (cut : Rectangle M {x | c x = false} {x | c x = true} r) :
    4 * hits (labels u) false c < (labels u).card := by
  rw [labels_card (rows_inj hm)]
  by_contra! h
  obtain ⟨g,hg,hc⟩ := survivors u false c (show r+1 ≤ hits (labels u) false c by omega)
  have le := Minors.keep_rows _ hm g hg
  have e := cut.rank_le (u ∘ g) v hc hv
  have bad : Fintype.card (Fin (r+1)) ≤ r := le.trans e
  simp at bad

variable [Fintype X] [Fintype σ]

private theorem marked_union {J : Type*} [Fintype J] (D : ℕ)
    (P : J → MvPolynomial σ F) (hd : ∀ j, (P j).totalDegree ≤ D)
    (p : (X → Bool) → Prop) (δ : ℝ) (hn : 0 ≤ δ)
    (q : (X → Bool) → J → Prop)
    (cover : ∀ c, p c → ∃ (K : Type*) (_ : Field K) (φ : MvPolynomial σ F →+* K),
      (∃ j, φ (P j) ≠ 0) ∧ ∀ j, φ (P j) ≠ 0 → q c j)
    (bound : ∀ j, Rare (fun c => q c j) δ) :
    Rare p (((Fintype.card σ + D).choose D : ℝ) * δ) := by
  obtain ⟨s,hs,ch⟩ := Marks.candidates P D hd
  have hu := rare_exists (fun c (j : s) => q c j.val) δ (fun j => bound j.val)
  apply hu.mono
  · intro c hc
    obtain ⟨K,instK,φ,hφ,aux⟩ := cover c hc
    obtain ⟨j,hj,hne⟩ := ch K φ hφ
    exact ⟨⟨j,hj⟩,aux j hne⟩
  · apply mul_le_mul_of_nonneg_right _ hn
    rw [Fintype.card_coe]
    exact_mod_cast hs

def price (q d : ℕ) : ℝ := (q+d).choose d

/-- Condition on the columns of one marked minor only. The surviving-column
map is allowed to vary with precisely those coins. -/
private theorem after_columns (P : X → X → MvPolynomial σ F) (D r : ℕ)
    (hd : ∀ x y, (P x y).totalDegree ≤ D)
    (u v : Fin n → X) (hu : Function.Injective u) (hv : Function.Injective v)
    (dis : ∀ i j, u i ≠ v j) (ht : n = 4*t) (hr : 4*r < t)
    (p : (X → Bool) → Prop)
    (bad : ∀ c, p c → ∃ (K : Type*) (_ : Field K) (φ : MvPolynomial σ F →+* K),
      φ (polyMinor P u v) ≠ 0 ∧
      Rectangle (fun x y => φ (P x y)) {x | c x = false} {x | c x = true} r) :
    Rare p (Real.exp (-(n : ℝ)/16) +
      price (Fintype.card σ) (t*D) * Real.exp (-(t : ℝ)/16)) := by
  let q (c : X → Bool) := p c ∧ t ≤ hits (labels v) true c
  have second : Rare q (price (Fintype.card σ) (t*D) * Real.exp (-(t : ℝ)/16)) := by
    apply conditional (labels v)
    intro c
    by_cases h : t ≤ hits (labels v) true c
    · obtain ⟨w,hw,hc⟩ := survivors v true c h
      let B (g : Fin t → Fin n) := polyMinor P (u ∘ g) (v ∘ w)
      let miss (d : X → Bool) (g : Fin t → Fin n) :=
        Function.Injective g ∧ 4 * hits (labels (u ∘ g)) false d < (labels (u ∘ g)).card
      apply marked_union (t*D) B (fun g => degree P _ _ D hd) _ _
        (Real.exp_pos _).le miss
      · intro d hq
        obtain ⟨K,instK,φ,hφ,cut⟩ := bad _ hq.1
        rw [evaluate] at hφ
        refine ⟨K,instK,φ,?_,?_⟩
        · obtain ⟨g,hg⟩ := Minors.keep_columns _ hφ _ hw
          refine ⟨g,?_⟩
          unfold B
          rw [evaluate]
          exact hg
        · intro g hg
          unfold B at hg
          rw [evaluate] at hg
          have hinj := rows_inj hg
          have inj : Function.Injective g := fun _ _ he => hinj (congrArg u he)
          have col (i : Fin t) : outside (labels v) c d ((v ∘ w) i) = true := by
            have hmem : v (w i) ∈ labels v := mem_image.mpr ⟨_,mem_univ _,rfl⟩
            simp [outside,hmem,hc]
          have fail := incompatible hg _ col hr cut
          have e : hits (labels (u ∘ g)) false (outside (labels v) c d) =
              hits (labels (u ∘ g)) false d := by
            unfold hits
            congr 1
            apply filter_congr
            intro x hx
            obtain ⟨i,_,rfl⟩ := mem_image.mp hx
            have no : (u ∘ g) i ∉ labels v := by
              intro hh
              obtain ⟨j,_,hj⟩ := mem_image.mp hh
              exact dis (g i) j hj.symm
            simp only [outside,no,↓reduceIte]
          rw [e] at fail
          exact ⟨inj,fail⟩
      · intro g
        by_cases inj : Function.Injective g
        · have hfair := fair (labels (u ∘ g)) false
          have hs := labels_card (hu.comp inj)
          exact hfair.mono (fun _ h => h.2) (by rw [hs])
        · unfold Rare
          simp only [miss,inj,false_and,bit,↓reduceIte,sum_const_zero]
          positivity
    · have no (d : X → Bool) : ¬ q (outside (labels v) c d) := by
        intro hh
        apply h
        have e : hits (labels v) true (outside (labels v) c d) = hits (labels v) true c := by
          unfold hits
          congr 1
          exact filter_congr (fun x hx => by simp [outside,hx])
        rw [← e]
        exact hh.2
      unfold Rare price
      simp only [no,bit,↓reduceIte,sum_const_zero]
      positivity
  apply ((fair (labels v) true).union second).mono
  · intro c hc
    by_cases h : t ≤ hits (labels v) true c
    · exact Or.inr ⟨hc,h⟩
    · left
      rw [labels_card hv]
      omega
  · rw [labels_card hv]

universe w

/-- Failure is existential over a whole universe of fields. The choice of
the homomorphism can depend on the cut, including the probe parameters. -/
def Bad (P : X → X → MvPolynomial σ F) (n r : ℕ) (c : X → Bool) : Prop :=
  ∃ (K : Type w) (_ : Field K) (φ : MvPolynomial σ F →+* K),
    Rectangle (fun x y => φ (P x y)) {x | c x = false} {x | c x = true} r ∧
    ∃ U V : Set X, Disjoint U V ∧ ¬ Rectangle (fun x y => φ (P x y)) U V n

/-- The two first-nonzero-minor counts. The second list is constructed only
after exposing the columns of the chosen first minor. -/
theorem first_minors (P : X → X → MvPolynomial σ F) (D r : ℕ)
    (hd : ∀ x y, (P x y).totalDegree ≤ D)
    (ht : n+1 = 4*t) (hr : 4*r < t) :
    Rare (Bad.{w} P n r) (price (Fintype.card σ) ((n+1)*D) *
      (Real.exp (-((n+1 : ℕ) : ℝ)/16) +
        price (Fintype.card σ) (t*D) * Real.exp (-(t : ℝ)/16))) := by
  let J := {p : (Fin (n+1) → X) × (Fin (n+1) → X) //
    Function.Injective p.1 ∧ Function.Injective p.2 ∧ ∀ i j, p.1 i ≠ p.2 j}
  let R (j : J) := polyMinor P j.val.1 j.val.2
  let q (c : X → Bool) (j : J) := ∃ (K : Type w) (_ : Field K)
    (φ : MvPolynomial σ F →+* K), φ (R j) ≠ 0 ∧
      Rectangle (fun x y => φ (P x y)) {x | c x = false} {x | c x = true} r
  apply marked_union ((n+1)*D) R (fun j => degree P _ _ D hd) _ _ _ q
  · intro c hc
    obtain ⟨K,instK,φ,cut,U,V,dis,fail⟩ := hc
    obtain ⟨u,v,hu,hv,hdet⟩ := Minors.exists_minor _ _ _ _ fail
    let j : J := ⟨(u,v),rows_inj (M := fun x y => φ (P x y)) (u := u) (v := v) hdet,
      cols_inj (M := fun x y => φ (P x y)) (u := u) (v := v) hdet,
      fun i k he => Set.disjoint_left.mp dis (hu i) (by rw [show u i = v k from he]; exact hv k)⟩
    refine ⟨K,instK,φ,⟨j,?_⟩,fun l hl => ⟨K,instK,φ,hl,cut⟩⟩
    change φ (polyMinor P u v) ≠ 0
    rw [evaluate]
    exact hdet
  · intro j
    exact after_columns P D r hd j.val.1 j.val.2 j.property.1 j.property.2.1
      j.property.2.2 ht hr _ (fun _ h => h)
  · unfold price
    positivity

end PartitionRank.Detect
end
