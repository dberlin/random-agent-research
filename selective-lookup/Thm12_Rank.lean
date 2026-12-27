module

public import Thm6S_Forms

/-!
# Theorem 12: independent tuples and duals over `F₂`

Elementary linear algebra over `ZMod 2` in coordinates, for the polar-kernel
argument:

* `Thm12.spanF v`: the span of a finite family, as a `Finset`, of size at most
  `2^j` (`card_spanF_le`);
* `Thm12.Indep u`: linear independence of a `Fin j`-tuple, with the extension
  lemma `indep_cons`;
* `card_indep_ge`: a set `K` contains at least `∏_{i<j} (|K| - 2^i)`
  independent `j`-tuples;
* `exists_duals`: an independent tuple has a dual tuple for the dot product.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped Classical

noncomputable section

namespace Thm12

open Thm6S (Vec)

variable {d j : ℕ}

/-- The span of a family, as a finset. -/
def spanF (v : Fin j → Vec d) : Finset (Vec d) :=
  univ.image fun c : Fin j → ZMod 2 => ∑ i, c i • v i

theorem mem_spanF {v : Fin j → Vec d} {x : Vec d} :
    x ∈ spanF v ↔ ∃ c : Fin j → ZMod 2, ∑ i, c i • v i = x := by
  simp [spanF]

theorem card_spanF_le (v : Fin j → Vec d) : (spanF v).card ≤ 2 ^ j := by
  refine (card_image_le).trans (le_of_eq ?_)
  rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- Linear independence of a tuple, in coordinates. -/
def Indep (u : Fin j → Vec d) : Prop :=
  ∀ c : Fin j → ZMod 2, (∑ i, c i • u i) = 0 → c = 0

theorem indep_zero (u : Fin 0 → Vec d) : Indep u := by
  intro c _
  funext i
  exact i.elim0

/-- Extending an independent tuple by a vector outside its span. -/
theorem indep_cons {x : Vec d} {v : Fin j → Vec d} (hv : Indep v) (hx : x ∉ spanF v) :
    Indep (Fin.cons x v) := by
  intro c hc
  rw [Fin.sum_univ_succ] at hc
  simp only [Fin.cons_zero, Fin.cons_succ] at hc
  have hc0 : c 0 = 0 := by
    rcases Thm6S.zmod2_cases (c 0) with h0 | h1
    · exact h0
    · exfalso
      apply hx
      rw [mem_spanF]
      refine ⟨fun i => c i.succ, ?_⟩
      have : x = ∑ i : Fin j, c i.succ • v i := by
        have h2 : (1 : ZMod 2) • x + ∑ i : Fin j, c i.succ • v i = 0 := by
          rw [← h1]; exact hc
        rw [one_smul] at h2
        have h3 : x = -∑ i : Fin j, c i.succ • v i := by linear_combination (norm := module) h2
        rw [h3]
        have : ∀ z : Vec d, -z = z := by
          intro z
          funext a
          rcases Thm6S.zmod2_cases (z a) with h | h <;> simp [h]
        rw [this]
      exact this.symm
  have hrest : (fun i : Fin j => c i.succ) = 0 := by
    refine hv _ ?_
    rw [hc0, zero_smul, zero_add] at hc
    exact hc
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · exact hc0
  · exact congrFun hrest i

/-- The independent `j`-tuples with entries in `K`. -/
def indepIn (K : Finset (Vec d)) (j : ℕ) : Finset (Fin j → Vec d) :=
  univ.filter fun u => (∀ i, u i ∈ K) ∧ Indep u

theorem card_indep_ge (K : Finset (Vec d)) (j : ℕ) :
    ∏ i ∈ range j, (K.card - 2 ^ i) ≤ (indepIn K j).card := by
  induction j with
  | zero =>
    have : (indepIn K 0).card = 1 := by
      have : indepIn K 0 = univ := by
        unfold indepIn
        refine filter_true_of_mem fun u _ => ⟨fun i => i.elim0, indep_zero u⟩
      rw [this, card_univ]
      simp
    rw [this]
    simp
  | succ j ih =>
    have hmap : ∀ v ∈ indepIn K j, ((K \ spanF v).image fun x => Fin.cons x v) ⊆
        indepIn K (j + 1) := by
      intro v hv
      obtain ⟨-, hvK, hvI⟩ := mem_filter.mp hv
      intro u hu
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
      obtain ⟨hxK, hxs⟩ := mem_sdiff.mp hx
      refine mem_filter.mpr ⟨mem_univ _, fun i => ?_, indep_cons hvI hxs⟩
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hxK
      · simpa using hvK i
    have hdisj : ∀ v ∈ indepIn K j, ∀ v' ∈ indepIn K j, v ≠ v' →
        Disjoint ((K \ spanF v).image fun x => (Fin.cons x v : Fin (j + 1) → Vec d))
          ((K \ spanF v').image fun x => (Fin.cons x v' : Fin (j + 1) → Vec d)) := by
      intro v _ v' _ hne
      refine disjoint_left.mpr fun (u : Fin (j + 1) → Vec d) hu hu' => ?_
      obtain ⟨x, -, rfl⟩ := mem_image.mp hu
      obtain ⟨x', -, he⟩ := mem_image.mp hu'
      apply hne
      funext i
      have := congrFun he i.succ
      simpa using this.symm
    have hcard : ∀ v ∈ indepIn K j,
        K.card - 2 ^ j ≤
          ((K \ spanF v).image fun x => (Fin.cons x v : Fin (j + 1) → Vec d)).card := by
      intro v _
      rw [card_image_of_injective _ (fun x x' hxx => by
        have := congrFun hxx 0
        simpa using this)]
      have h1 : K.card - (spanF v).card ≤ (K \ spanF v).card := le_card_sdiff _ _
      have h2 := card_spanF_le v
      omega
    calc ∏ i ∈ range (j + 1), (K.card - 2 ^ i)
        = (∏ i ∈ range j, (K.card - 2 ^ i)) * (K.card - 2 ^ j) := by rw [prod_range_succ]
      _ ≤ (indepIn K j).card * (K.card - 2 ^ j) := Nat.mul_le_mul_right _ ih
      _ = ∑ _v ∈ indepIn K j, (K.card - 2 ^ j) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ v ∈ indepIn K j,
            ((K \ spanF v).image fun x => (Fin.cons x v : Fin (j + 1) → Vec d)).card :=
          sum_le_sum hcard
      _ = ((indepIn K j).biUnion fun v =>
            (K \ spanF v).image fun x => (Fin.cons x v : Fin (j + 1) → Vec d)).card :=
          (card_biUnion hdisj).symm
      _ ≤ (indepIn K (j + 1)).card :=
          card_le_card (biUnion_subset.mpr hmap)

/-! ### Duals -/

theorem dot_eq_zero_of_all {z : Vec d} (h : ∀ x : Vec d, x ⬝ᵥ z = 0) : z = 0 := by
  funext k
  have := h (Pi.single k 1)
  rwa [single_dotProduct, one_mul] at this

/-- An independent tuple has a dual tuple. -/
theorem exists_duals {u : Fin j → Vec d} (hu : Indep u) :
    ∃ x : Fin j → Vec d, ∀ i k : Fin j, (x k) ⬝ᵥ (u i) = if i = k then 1 else 0 := by
  set Φ : Vec d →ₗ[ZMod 2] Vec j :=
    { toFun := fun z i => z ⬝ᵥ u i
      map_add' := fun z z' => by funext i; simp [add_dotProduct]
      map_smul' := fun a z => by funext i; simp [smul_dotProduct] } with hΦ
  have hsurj : Function.Surjective Φ := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne)
    rw [finrank_top, Module.finrank_fin_fun] at hlt
    have hor := Thm6S.finrank_orth (d := j) (LinearMap.range Φ)
    have hpos : 0 < Module.finrank (ZMod 2) (Thm6S.orth (LinearMap.range Φ)) := by omega
    have hnt : Nontrivial (Thm6S.orth (LinearMap.range Φ)) := Module.nontrivial_of_finrank_pos hpos
    obtain ⟨c', hc'⟩ := exists_ne (0 : Thm6S.orth (LinearMap.range Φ))
    have hc : (c' : Vec j) ∈ Thm6S.orth (LinearMap.range Φ) := c'.2
    set c : Vec j := (c' : Vec j) with hcdef
    have hc0 : c ≠ 0 := fun h => hc' (Subtype.ext h)
    apply hc0
    have hall : ∀ z : Vec d, z ⬝ᵥ (∑ i, c i • u i) = 0 := by
      intro z
      have h1 : c ⬝ᵥ (Φ z) = 0 := (Thm6S.mem_orth _ c).mp hc (Φ z) ⟨z, rfl⟩
      have h3 : c ⬝ᵥ (Φ z) = ∑ i, c i * (z ⬝ᵥ u i) := rfl
      calc z ⬝ᵥ (∑ i, c i • u i) = ∑ i, c i * (z ⬝ᵥ u i) := by
            rw [dotProduct_sum]
            exact sum_congr rfl fun i _ => by rw [dotProduct_smul, smul_eq_mul]
        _ = 0 := by rw [← h3]; exact h1
    have := hu c (dot_eq_zero_of_all hall)
    exact this
  choose x hx using fun k : Fin j => hsurj (Pi.single k 1)
  refine ⟨x, fun i k => ?_⟩
  have := congrFun (hx k) i
  simp only [hΦ, LinearMap.coe_mk, AddHom.coe_mk] at this
  rw [this, Pi.single_apply]

end Thm12

end

end SelectiveLookup
