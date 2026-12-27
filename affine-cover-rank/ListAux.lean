import RestrictFlat
import ListBound
import Peeling

/-!
# Auxiliary tests for the list argument (Section 8.1 of the paper)

Infrastructure for the nowhere-zero clause of Theorem 5.

* `fstC`, `sndC`, `cat`: the splitting `𝔽₂^(k+l) = 𝔽₂^k × 𝔽₂^l`, with `chi_cat`.
* `wsupp_comb_subset`, `sp_comb_le`, `eq_comb_of_wsupp`, `comb_reindex`: combinations of
  characters.
* `chi_sum_space`: a character that is nontrivial on a subspace sums to zero over it.
* `Aux`, `Aux.Valid`: auxiliary tests (scope, accepted answers, list).
* `Aux.pull` (Lemma 18(b), restriction to a slice given as an affine pullback),
  `Aux.ofTest` (Lemma 18(a)), `Aux.disj` (Lemma 18(c)).
* `sp_le_of_accepts`: the terminal step (a test accepting everywhere gives `sp g ≤ |S| 2^dim U`).
* `cnt`, `cnt_param`: counting points of a fiber through an injective parametrization.
-/

namespace AffineCoverRank.Flats

open Finset Module Classical

noncomputable section

variable {m n k l : ℕ}

/-! ## Splitting a cube -/

/-- First block of coordinates. -/
def fstC (z : Cube (k + l)) : Cube k := fun i => z (Fin.castAdd l i)
/-- Second block of coordinates. -/
def sndC (z : Cube (k + l)) : Cube l := fun j => z (Fin.natAdd k j)
/-- Concatenation. -/
def cat (u : Cube k) (v : Cube l) : Cube (k + l) := Fin.append u v

@[simp] lemma fstC_cat (u : Cube k) (v : Cube l) : fstC (cat u v) = u := by
  funext i; simp [fstC, cat]

@[simp] lemma sndC_cat (u : Cube k) (v : Cube l) : sndC (cat u v) = v := by
  funext i; simp [sndC, cat]

@[simp] lemma cat_split (z : Cube (k + l)) : cat (fstC z) (sndC z) = z := by
  exact Fin.append_castAdd_natAdd

lemma dot_cat (a u : Cube k) (b v : Cube l) : dot (cat a b) (cat u v) = dot a u + dot b v := by
  simp [dot, cat, Fin.sum_univ_add]

lemma dot_cat_left (a : Cube k) (b : Cube l) (z : Cube (k + l)) :
    dot (cat a b) z = dot a (fstC z) + dot b (sndC z) := by
  conv_lhs => rw [← cat_split z]
  exact dot_cat _ _ _ _

lemma chi_cat (a : Cube k) (b : Cube l) (z : Cube (k + l)) :
    chi (cat a b) z = chi a (fstC z) * chi b (sndC z) := by
  simp [chi, dot_cat_left, sgn_add]

/-- The first projection as a linear map. -/
def fstL : Cube (k + l) →ₗ[ZMod 2] Cube k where
  toFun := fstC
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The second projection as a linear map. -/
def sndL : Cube (k + l) →ₗ[ZMod 2] Cube l where
  toFun := sndC
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma fstL_apply (z : Cube (k + l)) : fstL z = fstC z := rfl
@[simp] lemma sndL_apply (z : Cube (k + l)) : sndL z = sndC z := rfl

/-- Counting a product set in the split cube. -/
lemma card_split (p : Cube k → Prop) (q : Cube l → Prop) [DecidablePred p] [DecidablePred q] :
    (univ.filter fun z : Cube (k + l) => p (fstC z) ∧ q (sndC z)).card =
      (univ.filter p).card * (univ.filter q).card := by
  rw [← card_product]
  refine card_bij' (fun z _ => (fstC z, sndC z)) (fun w _ => cat w.1 w.2) ?_ ?_ ?_ ?_
  · intro z hz; simp only [mem_filter, mem_univ, true_and] at hz; simpa using hz
  · intro w hw; simp only [mem_product, mem_filter, mem_univ, true_and] at hw; simpa using hw
  · intro z _; simp
  · intro w _; simp

/-! ## Combinations of characters -/

lemma walsh_chi (η ζ : Cube k) : walsh (chi η) ζ = if η = ζ then (2 : ℝ) ^ k else 0 := by
  simp only [walsh, ← chi_add_left, sum_chi, add_eq_zero_iff_eq']

lemma walsh_comb {ι : Type*} (I : Finset ι) (c : ι → ℝ) (φ : ι → Cube k) (ζ : Cube k) :
    walsh (fun x => ∑ i ∈ I, c i * chi (φ i) x) ζ =
      ∑ i ∈ I, c i * (if φ i = ζ then (2 : ℝ) ^ k else 0) := by
  simp only [walsh, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← walsh_chi, walsh, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma wsupp_comb_subset {ι : Type*} (I : Finset ι) (c : ι → ℝ)
    (φ : ι → Cube k) : wsupp (fun x => ∑ i ∈ I, c i * chi (φ i) x) ⊆ I.image φ := by
  intro ζ hζ
  by_contra h
  apply (mem_filter.mp hζ).2
  rw [walsh_comb]
  refine sum_eq_zero fun i hi => ?_
  have : φ i ≠ ζ := fun e => h (mem_image.mpr ⟨i, hi, e⟩)
  simp [this]

lemma sp_comb_le {ι : Type*} (I : Finset ι) (c : ι → ℝ) (φ : ι → Cube k) :
    sp (fun x => ∑ i ∈ I, c i * chi (φ i) x) ≤ I.card := by
  classical
  exact (card_le_card (wsupp_comb_subset I c φ)).trans card_image_le

lemma eq_comb_of_wsupp (f : Cube k → ℝ) (T : Finset (Cube k))
    (h : ∀ ζ ∉ T, walsh f ζ = 0) (x : Cube k) :
    f x = ∑ ζ ∈ T, ((2 : ℝ) ^ k)⁻¹ * walsh f ζ * chi ζ x := by
  have e := walsh_inversion f x
  have e2 : ∑ u, walsh f u * chi u x = ∑ u ∈ T, walsh f u * chi u x :=
    (sum_subset (subset_univ _) fun u _ hu => by rw [h u hu, zero_mul]).symm
  rw [e2] at e
  rw [show ∑ ζ ∈ T, ((2 : ℝ) ^ k)⁻¹ * walsh f ζ * chi ζ x =
      ((2 : ℝ) ^ k)⁻¹ * ∑ ζ ∈ T, walsh f ζ * chi ζ x by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring, e]
  field_simp

/-- The Walsh coefficients of a combination vanish off the image of the index set. -/
lemma walsh_comb_eq_zero {ι : Type*} (I : Finset ι) (c : ι → ℝ) (φ : ι → Cube k)
    (T : Finset (Cube k)) (hT : ∀ i ∈ I, φ i ∈ T) (ζ : Cube k) (hζ : ζ ∉ T) :
    walsh (fun x => ∑ i ∈ I, c i * chi (φ i) x) ζ = 0 := by
  rw [walsh_comb]
  refine sum_eq_zero fun i hi => ?_
  have : φ i ≠ ζ := fun e => hζ (by rw [← e]; exact hT i hi)
  simp [this]

/-- Reindexing a combination of characters to a list containing all the frequencies used. -/
lemma comb_reindex {ι : Type*} (I : Finset ι) (c : ι → ℝ) (φ : ι → Cube k)
    (S : Finset (Cube k)) (hS : ∀ i ∈ I, φ i ∈ S) :
    ∃ c' : Cube k → ℝ, ∀ x, ∑ i ∈ I, c i * chi (φ i) x = ∑ ζ ∈ S, c' ζ * chi ζ x :=
  ⟨fun ζ => ((2 : ℝ) ^ k)⁻¹ * walsh (fun x => ∑ i ∈ I, c i * chi (φ i) x) ζ, fun x =>
    eq_comb_of_wsupp _ S (walsh_comb_eq_zero I c φ S hS) x⟩

/-! ## Character sums over subspaces -/

lemma chi_sum_space (H : Space m) (ζ : Cube m) (hζ : ζ ∉ perp H) :
    ∑ h ∈ univ.filter (· ∈ H), chi ζ h = 0 := by
  obtain ⟨h0, hh0, hd⟩ : ∃ h0 ∈ H, dot ζ h0 ≠ 0 := by
    by_contra hc; push Not at hc; exact hζ (mem_perp.mpr hc)
  have h1 : chi ζ h0 = -1 := by
    have : dot ζ h0 = 1 := by
      have key : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
      exact key _ hd
    simp [chi, sgn, this]
  have shift : ∑ h ∈ univ.filter (· ∈ H), chi ζ (h + h0) =
      ∑ h ∈ univ.filter (· ∈ H), chi ζ h := by
    refine sum_nbij' (fun h => h + h0) (fun h => h + h0) ?_ ?_ ?_ ?_ ?_
    · intro h hh; simp only [mem_filter, mem_univ, true_and] at hh ⊢
      exact H.add_mem hh hh0
    · intro h hh; simp only [mem_filter, mem_univ, true_and] at hh ⊢
      exact H.add_mem hh hh0
    · intro h _; simp [add_assoc, add_self_cube]
    · intro h _; simp [add_assoc, add_self_cube]
    · intro h _; rfl
  simp only [chi_add_right, h1, mul_neg, mul_one, sum_neg_distrib] at shift
  linarith

/-! ## Auxiliary tests -/

/-- An auxiliary test on `𝔽₂^m`: a scope `U`, an acceptance predicate and a list `S`. -/
structure Aux (m : ℕ) where
  U : Space m
  acc : Cube m → Prop
  S : Finset (Cube m)

/-- Validity of an auxiliary test for the label `g`: acceptance depends only on the answer on the
scope, and on every accepted fiber `g` is a combination of the characters of the list. -/
def Aux.Valid (g : Cube m → ℝ) (T : Aux m) : Prop :=
  (∀ x y, x + y ∈ perp T.U → (T.acc x ↔ T.acc y)) ∧
  ∀ x, T.acc x → ∃ c : Cube m → ℝ, ∀ y, y + x ∈ perp T.U → g y = ∑ ξ ∈ T.S, c ξ * chi ξ y

lemma chi_affine (L : Cube n →ₗ[ZMod 2] Cube m) (b : Cube m) (ξ : Cube m) (y : Cube n) :
    chi ξ (L y + b) = chi ξ b * chi (tr L ξ) y := by
  rw [chi_add_right, mul_comm]
  congr 1
  exact congrArg sgn (dot_tr L ξ y).symm

/-- **Lemma 18(b) (restriction).** Pulling an auxiliary test back along `y ↦ L y + b`. -/
def Aux.pull (T : Aux m) (L : Cube n →ₗ[ZMod 2] Cube m) (b : Cube m) :
    Aux n :=
  ⟨T.U.map (tr L), fun y => T.acc (L y + b), T.S.image (tr L)⟩

lemma Aux.pull_valid {g : Cube m → ℝ} {T : Aux m} (hT : T.Valid g)
    (L : Cube n →ₗ[ZMod 2] Cube m) (b : Cube m) :
    (T.pull L b).Valid (fun y => g (L y + b)) := by
  have key : ∀ y y', y + y' ∈ perp (T.U.map (tr L)) → (L y + b) + (L y' + b) ∈ perp T.U := by
    intro y y' h
    rw [perp_map, Submodule.mem_comap, map_add] at h
    rwa [add_add_add_comm, add_self_cube, add_zero]
  refine ⟨fun y y' h => hT.1 _ _ (key y y' h), fun y hy => ?_⟩
  obtain ⟨c, hc⟩ := hT.2 _ hy
  obtain ⟨c', hc'⟩ := comb_reindex T.S (fun ξ => c ξ * chi ξ b) (tr L) (T.S.image (tr L))
    (fun ξ hξ => mem_image_of_mem _ hξ)
  refine ⟨c', fun y' hy' => ?_⟩
  show g (L y' + b) = _
  rw [hc _ (key y' y hy')]
  refine Eq.trans ?_ (hc' y')
  exact sum_congr rfl fun ξ _ => by rw [chi_affine]; ring

lemma Aux.pull_dim (T : Aux m) (L : Cube n →ₗ[ZMod 2] Cube m)
    (b : Cube m) : dim (T.pull L b).U ≤ dim T.U :=
  Submodule.finrank_map_le _ _

lemma Aux.pull_card (T : Aux m) (L : Cube n →ₗ[ZMod 2] Cube m)
    (b : Cube m) : (T.pull L b).S.card ≤ T.S.card :=
  card_image_le

/-- **Lemma 18(a).** A parity test of width `w` gives an auxiliary test with scope the span of its
linear forms, accepting where the test fires, with list the Walsh support of `g V`. -/
def Aux.ofTest {w : ℕ} (g : Cube m → ℝ) (V : Cube m → ℝ) (a : Fin w → Cube m) : Aux m :=
  ⟨Submodule.span (ZMod 2) (Set.range a), fun x => V x = 1, wsupp (g * V)⟩

lemma Aux.ofTest_valid {w : ℕ} (g : Cube m → ℝ) (V : Cube m → ℝ) (a : Fin w → Cube m)
    (b : Cube w) (φ : Cube w → Bool) (hV : ∀ x, V x = if φ (fun j => dot (a j) x + b j) then 1 else 0) :
    (Aux.ofTest g V a).Valid g := by
  have inv : ∀ x y, x + y ∈ perp (Aux.ofTest g V a).U → V x = V y := by
    intro x y h
    have e : ∀ j, dot (a j) x = dot (a j) y := by
      intro j
      have h0 := mem_perp.mp h (a j) (Submodule.subset_span ⟨j, rfl⟩)
      rw [dot_comm, dot_add_right] at h0
      have key : ∀ p q : ZMod 2, p + q = 0 → p = q := by decide
      exact key _ _ h0
    rw [hV x, hV y]; simp only [e]
  refine ⟨fun x y h => by simp only [Aux.ofTest]; rw [inv x y h], fun x hx => ?_⟩
  refine ⟨fun ξ => ((2 : ℝ) ^ m)⁻¹ * walsh (g * V) ξ, fun y hy => ?_⟩
  have hVy : V y = 1 := by rw [inv y x hy]; exact hx
  have e := eq_comb_of_wsupp (g * V) (wsupp (g * V))
    (fun ζ hζ => by simpa [wsupp] using hζ) y
  simp only [Pi.mul_apply, hVy, mul_one] at e
  rw [e]
  rfl

lemma Aux.ofTest_dim {w : ℕ} (g : Cube m → ℝ) (V : Cube m → ℝ) (a : Fin w → Cube m) :
    dim (Aux.ofTest g V a).U ≤ w := by
  have := finrank_range_le_card (R := ZMod 2) a
  simpa [Aux.ofTest, Set.finrank] using this

/-- **Lemma 18(c).** The disjunction of finitely many auxiliary tests. -/
def Aux.disj {κ : Type*} [Fintype κ] (T : κ → Aux m) : Aux m :=
  ⟨univ.sup fun j => (T j).U, fun x => ∃ j, (T j).acc x, univ.biUnion fun j => (T j).S⟩

lemma Aux.disj_valid {κ : Type*} [Fintype κ] {g : Cube m → ℝ}
    (T : κ → Aux m) (hT : ∀ j, (T j).Valid g) : (Aux.disj T).Valid g := by
  have sub : ∀ j, perp (Aux.disj T).U ≤ perp (T j).U := fun j =>
    perp_anti (le_sup (f := fun j => (T j).U) (mem_univ j))
  refine ⟨fun x y h => ?_, fun x hx => ?_⟩
  · simp only [Aux.disj]
    exact exists_congr fun j => (hT j).1 x y (sub j h)
  obtain ⟨j, hj⟩ := hx
  obtain ⟨c, hc⟩ := (hT j).2 x hj
  obtain ⟨c', hc'⟩ := comb_reindex (T j).S c id (Aux.disj T).S
    (fun ξ hξ => mem_biUnion.mpr ⟨j, mem_univ _, hξ⟩)
  exact ⟨c', fun y hy => (hc y (sub j hy)).trans (hc' y)⟩

lemma dim_sup_le {κ : Type*} (s : Finset κ) (U : κ → Space m) :
    dim (s.sup U) ≤ ∑ j ∈ s, dim (U j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dim]
  | insert j s hj ih =>
    rw [sup_insert, sum_insert hj]
    exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ih _)

lemma Aux.disj_dim {κ : Type*} [Fintype κ] (T : κ → Aux m) :
    dim (Aux.disj T).U ≤ ∑ j, dim (T j).U :=
  dim_sup_le _ _

lemma Aux.disj_card {κ : Type*} [Fintype κ] (T : κ → Aux m) :
    (Aux.disj T).S.card ≤ ∑ j, (T j).S.card :=
  card_biUnion_le

lemma Aux.disj_acc {κ : Type*} [Fintype κ] (T : κ → Aux m)
    (x : Cube m) : (Aux.disj T).acc x ↔ ∃ j, (T j).acc x := Iff.rfl

/-! ## The terminal step -/

/-- **Terminal step.** If a valid auxiliary test accepts everywhere, then
`sp g ≤ |S| · 2^dim U` (the Walsh support lies in `S + U`). -/
theorem sp_le_of_accepts (g : Cube m → ℝ) (T : Aux m) (hT : T.Valid g) (hall : ∀ x, T.acc x) :
    sp g ≤ T.S.card * 2 ^ dim T.U := by
  classical
  set H := perp T.U
  set Uf := univ.filter (· ∈ T.U)
  have hUf : Uf.card = 2 ^ dim T.U := by
    rw [← dim_card T.U, ← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight (by simp [Uf]))
  have hsub : wsupp g ⊆ (T.S ×ˢ Uf).image (fun p => p.1 + p.2) := by
    intro η hη
    by_contra hn
    apply (mem_filter.mp hη).2
    -- average over shifts by `H`
    have shift : ∀ h, walsh g η = ∑ x, g (x + h) * chi η (x + h) := by
      intro h
      exact (Fintype.sum_equiv (Equiv.addRight h) _ _ (fun x => rfl)).symm
    have hcard : (0 : ℝ) < (univ.filter (· ∈ H)).card := by
      exact_mod_cast card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_univ _, H.zero_mem⟩⟩
    have avg : ((univ.filter (· ∈ H)).card : ℝ) * walsh g η =
        ∑ x, ∑ h ∈ univ.filter (· ∈ H), g (x + h) * chi η (x + h) := by
      rw [← nsmul_eq_mul, ← sum_const, sum_comm]
      exact sum_congr rfl fun h _ => shift h
    have zero : ∀ x, ∑ h ∈ univ.filter (· ∈ H), g (x + h) * chi η (x + h) = 0 := by
      intro x
      obtain ⟨c, hc⟩ := hT.2 x (hall x)
      have e : ∀ h ∈ univ.filter (· ∈ H), g (x + h) * chi η (x + h) =
          ∑ ξ ∈ T.S, c ξ * chi (ξ + η) x * chi (ξ + η) h := by
        intro h hh
        rw [hc (x + h) (by
          rw [add_comm x h, add_assoc, add_self_cube, add_zero]; exact (mem_filter.mp hh).2),
          sum_mul]
        refine sum_congr rfl fun ξ _ => ?_
        rw [chi_add_left, chi_add_left, chi_add_right, chi_add_right]; ring
      rw [sum_congr rfl e, sum_comm]
      refine sum_eq_zero fun ξ hξ => ?_
      rw [← mul_sum]
      have hnot : ξ + η ∉ perp H := by
        rw [perp_perp]
        intro hu
        apply hn
        refine mem_image.mpr ⟨(ξ, ξ + η), mem_product.mpr ⟨hξ, mem_filter.mpr ⟨mem_univ _, hu⟩⟩, ?_⟩
        simp [← add_assoc, add_self_cube]
      rw [chi_sum_space H _ hnot, mul_zero]
    have : ((univ.filter (· ∈ H)).card : ℝ) * walsh g η = 0 := by
      rw [avg]; exact sum_eq_zero fun x _ => zero x
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact h
  calc sp g ≤ ((T.S ×ˢ Uf).image (fun p => p.1 + p.2)).card := card_le_card hsub
    _ ≤ (T.S ×ˢ Uf).card := card_image_le
    _ = T.S.card * 2 ^ dim T.U := by rw [card_product, hUf]

/-! ## Counting points of fibers -/

/-- Number of points of the fiber `z + H` satisfying `bad`. -/
def cnt (bad : Cube m → Prop) (z : Cube m) (H : Space m) : ℕ :=
  (univ.filter fun x => x + z ∈ H ∧ bad x).card

lemma cnt_param (bad : Cube m → Prop) [DecidablePred bad] (z : Cube m) (H : Space m)
    (L : Cube n →ₗ[ZMod 2] Cube m) (hL : Function.Injective L) (hr : LinearMap.range L = H) :
    cnt bad z H = (univ.filter fun y => bad (L y + z)).card := by
  unfold cnt
  symm
  refine card_bij (fun y _ => L y + z) ?_ ?_ ?_
  · intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    refine ⟨?_, hy⟩
    rw [add_assoc, add_self_cube, add_zero, ← hr]; exact ⟨y, rfl⟩
  · intro y _ y' _ h
    exact hL (add_right_cancel h)
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    rw [← hr] at hx
    obtain ⟨y, hy⟩ := hx.1
    refine ⟨y, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      rw [hy, add_assoc, add_self_cube, add_zero]; exact hx.2
    · rw [hy, add_assoc, add_self_cube, add_zero]

lemma cnt_shift (bad : Cube m → Prop) (z h : Cube m) (H : Space m) (hh : h ∈ H) :
    cnt bad (z + h) H = cnt bad z H := by
  classical
  unfold cnt
  congr 1
  ext x
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    have := H.add_mem h1 hh
    rwa [← add_assoc, add_assoc, add_self_cube, add_zero] at this
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    rw [← add_assoc]; exact H.add_mem h1 hh

end

end AffineCoverRank.Flats
