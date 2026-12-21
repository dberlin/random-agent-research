import Mathlib

/-!
# Group words: short conjunctions, equality reads, and the `A₅` instance

Section 2 of the paper.  Everything here is about a group `G` with a set `C` of
"good labels" (for `A₅`: the five-cycles).
-/

namespace DepthThree

/-- Number of variables of the height-`h` conjunction word: `N₀ = 1`, `N₁ = 2`,
`N_{h+2} = 2 N_{h+1} + N_h`. -/
def pell : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | (h + 2) => 2 * pell (h + 1) + pell h

/-- The properties of the label class used by the proof. -/
structure GoodClass (G : Type) [Group G] (C : Set G) : Prop where
  /-- closed under inverses -/
  inv_mem : ∀ u ∈ C, u⁻¹ ∈ C
  /-- closed under conjugation -/
  conj_mem : ∀ u ∈ C, ∀ g : G, g * u * g⁻¹ ∈ C
  /-- every label is the commutator `[b a b⁻¹, a]` of labels -/
  comm : ∀ u ∈ C, ∃ a ∈ C, ∃ b ∈ C, (b * a * b⁻¹) * a * (b * a * b⁻¹)⁻¹ * a⁻¹ = u
  /-- every label is a product of two involutions, each of which is a commutator -/
  split : ∀ u ∈ C, ∃ v w av bv aw bw : G, u = v * w ∧ v * v = 1 ∧ w * w = 1 ∧
      av * bv * av⁻¹ * bv⁻¹ = v ∧ aw * bw * aw⁻¹ * bw⁻¹ = w
  /-- the labels generate the group -/
  gen : Subgroup.closure C = ⊤

/-! ### Words of reads: evaluation, formal inverse, renaming of variables -/

/-- The value of a word of reads `(label, variable)` under the assignment `z`: a read contributes
its label when its variable is true and the identity otherwise. -/
def evalWord {G ι : Type} [Group G] (z : ι → Bool) (w : List (G × ι)) : G :=
  (w.map (fun p => if z p.2 = true then p.1 else 1)).prod

/-- The formal inverse of a word: reversed, with inverted labels. -/
def invWord {G ι : Type} [Group G] (w : List (G × ι)) : List (G × ι) :=
  (w.map (fun p => (p.1⁻¹, p.2))).reverse

/-- Rename the variables of a word. -/
def mapWord {G ι κ : Type} (f : ι → κ) (w : List (G × ι)) : List (G × κ) :=
  w.map (fun p => (p.1, f p.2))

theorem evalWord_append {G ι : Type} [Group G] (z : ι → Bool) (w₁ w₂ : List (G × ι)) :
    evalWord z (w₁ ++ w₂) = evalWord z w₁ * evalWord z w₂ := by
  simp [evalWord]

theorem evalWord_invWord {G ι : Type} [Group G] (z : ι → Bool) (w : List (G × ι)) :
    evalWord z (invWord w) = (evalWord z w)⁻¹ := by
  induction w with
  | nil => simp [evalWord, invWord]
  | cons p w ih =>
    have hcons : invWord (p :: w) = invWord w ++ [(p.1⁻¹, p.2)] := by simp [invWord]
    rw [hcons, evalWord_append, ih]
    by_cases hz : z p.2 = true <;> simp [evalWord, hz]

theorem evalWord_mapWord {G ι κ : Type} [Group G] (f : ι → κ) (z : κ → Bool)
    (w : List (G × ι)) : evalWord z (mapWord f w) = evalWord (fun i => z (f i)) w := by
  simp [evalWord, mapWord, List.map_map, Function.comp_def]

@[simp] theorem length_invWord {G ι : Type} [Group G] (w : List (G × ι)) :
    (invWord w).length = w.length := by
  simp [invWord]

@[simp] theorem length_mapWord {G ι κ : Type} (f : ι → κ) (w : List (G × ι)) :
    (mapWord f w).length = w.length := by
  simp [mapWord]

theorem labels_invWord {G ι : Type} [Group G] {C : Set G} (hinv : ∀ u ∈ C, u⁻¹ ∈ C)
    {w : List (G × ι)} (hw : ∀ p ∈ w, p.1 ∈ C) : ∀ p ∈ invWord w, p.1 ∈ C := by
  intro p hp
  simp only [invWord, List.mem_reverse, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  exact hinv _ (hw q hq)

theorem labels_mapWord {G ι κ : Type} {C : Set G} (f : ι → κ)
    {w : List (G × ι)} (hw : ∀ p ∈ w, p.1 ∈ C) : ∀ p ∈ mapWord f w, p.1 ∈ C := by
  intro p hp
  simp only [mapWord, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  exact hw q hq

/-- The group identity behind the recursion: `y x y⁻¹ z y x⁻¹ y⁻¹ z⁻¹` with `x, z ∈ {1, a}` and
`y ∈ {1, b}` is `[b a b⁻¹, a]` when all three are nontrivial and `1` otherwise. -/
theorem conj_step_eval {G : Type} [Group G] (a b u : G)
    (hab : (b * a * b⁻¹) * a * (b * a * b⁻¹)⁻¹ * a⁻¹ = u) (p q r : Prop)
    [Decidable p] [Decidable q] [Decidable r] :
    (if r then b else 1) * (if p then a else 1) * (if r then b else 1)⁻¹ * (if q then a else 1) *
      (if r then b else 1) * (if p then a else 1)⁻¹ * (if r then b else 1)⁻¹ *
      (if q then a else 1)⁻¹ = if p ∧ q ∧ r then u else 1 := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> simp [hp, hq, hr]
  rw [← hab]; group

/-- The conjunction word over an arbitrary index type with `pell h` elements. -/
theorem exists_conj_word_aux {G : Type} [Group G] {C : Set G} (hC : GoodClass G C) :
    ∀ (h : ℕ) (u : G), u ∈ C → ∃ (ι : Type) (_ : Fintype ι), Fintype.card ι = pell h ∧
      ∃ word : List (G × ι), word.length = pell h * 2 ^ h ∧ (∀ p ∈ word, p.1 ∈ C) ∧
        ∀ z : ι → Bool, evalWord z word = if (∀ i, z i = true) then u else 1
  | 0, u, hu => by
    refine ⟨Unit, inferInstance, by simp [pell], [(u, ())], by simp [pell], by simpa using hu, ?_⟩
    intro z
    by_cases hz : z () = true
    · rw [ite_eq_left (fun _ => hz)]
      simp [evalWord, hz]
    · rw [ite_eq_right (fun H => hz (H ()))]
      simp [evalWord, hz]
  | 1, u, hu => by
    obtain ⟨a, ha, b, hb, hab⟩ := hC.comm u hu
    have hc : b * a * b⁻¹ ∈ C := hC.conj_mem a ha b
    obtain ⟨c, hcdef⟩ : ∃ c, c = b * a * b⁻¹ := ⟨_, rfl⟩
    rw [← hcdef] at hab hc
    refine ⟨Bool, inferInstance, by simp [pell],
      [(c, true), (a, false), (c⁻¹, true), (a⁻¹, false)], by simp [pell], ?_, ?_⟩
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      exacts [hc, ha, hC.inv_mem _ hc, hC.inv_mem _ ha]
    · intro z
      by_cases h1 : z true = true <;> by_cases h2 : z false = true
      · rw [ite_eq_left (by intro i; cases i <;> assumption)]
        simpa [evalWord, h1, h2, mul_assoc] using hab
      · rw [ite_eq_right (fun H => h2 (H false))]
        simp [evalWord, h1, h2]
      · rw [ite_eq_right (fun H => h1 (H true))]
        simp [evalWord, h1, h2]
      · rw [ite_eq_right (fun H => h1 (H true))]
        simp [evalWord, h1, h2]
  | (h + 2), u, hu => by
    obtain ⟨a, ha, b, hb, hab⟩ := hC.comm u hu
    obtain ⟨ιX, _, hcX, X, hlX, hmX, heX⟩ := exists_conj_word_aux hC (h + 1) a ha
    obtain ⟨ιZ, _, hcZ, Z, hlZ, hmZ, heZ⟩ := exists_conj_word_aux hC (h + 1) a ha
    obtain ⟨ιY, _, hcY, Y, hlY, hmY, heY⟩ := exists_conj_word_aux hC h b hb
    obtain ⟨X', hX'⟩ : ∃ X' : List (G × (ιX ⊕ ιZ ⊕ ιY)), X' = mapWord Sum.inl X := ⟨_, rfl⟩
    obtain ⟨Z', hZ'⟩ : ∃ Z' : List (G × (ιX ⊕ ιZ ⊕ ιY)),
      Z' = mapWord (fun i => Sum.inr (Sum.inl i)) Z := ⟨_, rfl⟩
    obtain ⟨Y', hY'⟩ : ∃ Y' : List (G × (ιX ⊕ ιZ ⊕ ιY)),
      Y' = mapWord (fun i => Sum.inr (Sum.inr i)) Y := ⟨_, rfl⟩
    have hmX' : ∀ p ∈ X', p.1 ∈ C := hX' ▸ labels_mapWord _ hmX
    have hmZ' : ∀ p ∈ Z', p.1 ∈ C := hZ' ▸ labels_mapWord _ hmZ
    have hmY' : ∀ p ∈ Y', p.1 ∈ C := hY' ▸ labels_mapWord _ hmY
    refine ⟨ιX ⊕ ιZ ⊕ ιY, inferInstance, ?_,
      Y' ++ X' ++ invWord Y' ++ Z' ++ Y' ++ invWord X' ++ invWord Y' ++ invWord Z', ?_, ?_, ?_⟩
    · simp only [Fintype.card_sum, hcX, hcZ, hcY, pell]; omega
    · simp only [List.length_append, length_invWord, hX', hY', hZ', length_mapWord, hlX, hlZ, hlY,
        pell, pow_succ]
      ring
    · intro p hp
      simp only [List.mem_append] at hp
      rcases hp with ((((((hp | hp) | hp) | hp) | hp) | hp) | hp) | hp
      · exact hmY' p hp
      · exact hmX' p hp
      · exact labels_invWord hC.inv_mem hmY' p hp
      · exact hmZ' p hp
      · exact hmY' p hp
      · exact labels_invWord hC.inv_mem hmX' p hp
      · exact labels_invWord hC.inv_mem hmY' p hp
      · exact labels_invWord hC.inv_mem hmZ' p hp
    · intro z
      simp only [evalWord_append, evalWord_invWord, hX', hY', hZ', evalWord_mapWord, heX, heZ,
        heY]
      rw [conj_step_eval a b u hab]
      have hall : (∀ i, z i = true) ↔ (∀ i, z (Sum.inl i) = true) ∧
          (∀ i, z (Sum.inr (Sum.inl i)) = true) ∧ ∀ i, z (Sum.inr (Sum.inr i)) = true := by
        simp only [Sum.forall]
      by_cases hz : ∀ i, z i = true
      · rw [ite_eq_left hz, ite_eq_left (hall.1 hz)]
      · rw [ite_eq_right hz, ite_eq_right (fun H => hz (hall.2 H))]

/-- The short conjunction word: `pell h` variables, `pell h * 2 ^ h` reads, every read is
`u ^ z` for a label `u ∈ C` and a variable `z`; the product is the prescribed label when all
variables are true and the identity otherwise. -/
theorem exists_conj_word {G : Type} [Group G] {C : Set G} (hC : GoodClass G C) (h : ℕ)
    (u : G) (hu : u ∈ C) :
    ∃ word : List (G × Fin (pell h)), word.length = pell h * 2 ^ h ∧ (∀ p ∈ word, p.1 ∈ C) ∧
      ∀ z : Fin (pell h) → Bool,
        (word.map (fun p => if z p.2 = true then p.1 else 1)).prod =
          if (∀ i, z i = true) then u else 1 := by
  obtain ⟨ι, _, hcard, word, hlen, hmem, hev⟩ := exists_conj_word_aux hC h u hu
  obtain ⟨e⟩ : Nonempty (ι ≃ Fin (pell h)) := ⟨Fintype.equivFinOfCardEq hcard⟩
  refine ⟨mapWord e word, by rw [length_mapWord, hlen], labels_mapWord e hmem, ?_⟩
  intro z
  have key := hev (fun i => z (e i))
  rw [← evalWord_mapWord] at key
  change evalWord z (mapWord e word) = _
  by_cases hz : ∀ j, z j = true
  · rw [ite_eq_left hz, key, ite_eq_left (fun i => hz (e i))]
  · rw [ite_eq_right hz, key, ite_eq_right (fun H => hz (fun j => by simpa using H (e.symm j)))]

/-- A nonconstant predicate changes across right multiplication by some label, in either
orientation. -/
theorem exists_separating {G : Type} [Group G] {C : Set G} (hC : GoodClass G C) (f : G → Bool)
    (hf : ∃ g g', f g ≠ f g') (β : Bool) :
    ∃ g : G, ∃ c ∈ C, f g = β ∧ f (g * c) = !β := by
  obtain ⟨g1, g2, hne⟩ := hf
  have key : ∃ g0 : G, ∃ c ∈ C, f (g0 * c) ≠ f g0 := by
    by_contra hcon
    push Not at hcon
    let H : Subgroup G :=
      { carrier := {h | ∀ g, f (g * h) = f g}
        mul_mem' := by
          intro a b ha hb g
          rw [← mul_assoc, hb, ha]
        one_mem' := by intro g; simp
        inv_mem' := by
          intro a ha g
          have := ha (g * a⁻¹)
          simpa using this.symm }
    have hle : Subgroup.closure C ≤ H :=
      (Subgroup.closure_le H).2 (fun c hc g => hcon g c hc)
    rw [hC.gen] at hle
    have h1 : ∀ h, f h = f 1 := fun h => by simpa using (hle (Subgroup.mem_top h)) 1
    exact hne ((h1 g1).trans (h1 g2).symm)
  obtain ⟨g0, c, hc, hne'⟩ := key
  by_cases hβ : f g0 = β
  · refine ⟨g0, c, hc, hβ, ?_⟩
    revert hne' hβ
    cases f g0 <;> cases f (g0 * c) <;> cases β <;> simp
  · refine ⟨g0 * c, c⁻¹, hC.inv_mem c hc, ?_, ?_⟩
    · revert hne' hβ
      cases f g0 <;> cases f (g0 * c) <;> cases β <;> simp
    · rw [mul_inv_cancel_right]
      revert hβ
      cases f g0 <;> cases β <;> simp

/-! ### The five-cycles of `A₅` -/

namespace A5Data

open Equiv Equiv.Perm

/-- A permutation of `Fin 5` from explicit forward and inverse tables. -/
def mk5 (f g : Fin 5 → Fin 5) (h1 : ∀ i, g (f i) = i) (h2 : ∀ i, f (g i) = i) :
    Perm (Fin 5) := ⟨f, g, h1, h2⟩

def pa : Perm (Fin 5) := mk5 ![1, 2, 3, 4, 0] ![4, 0, 1, 2, 3] (by decide) (by decide)
def pb : Perm (Fin 5) := mk5 ![1, 2, 4, 0, 3] ![3, 0, 1, 4, 2] (by decide) (by decide)
def pc : Perm (Fin 5) := mk5 ![1, 3, 0, 4, 2] ![2, 0, 4, 1, 3] (by decide) (by decide)
def pv : Perm (Fin 5) := mk5 ![1, 0, 3, 2, 4] ![1, 0, 3, 2, 4] (by decide) (by decide)
def pw : Perm (Fin 5) := mk5 ![0, 2, 1, 4, 3] ![0, 2, 1, 4, 3] (by decide) (by decide)
def pav : Perm (Fin 5) := mk5 ![2, 3, 0, 1, 4] ![2, 3, 0, 1, 4] (by decide) (by decide)
def pbv : Perm (Fin 5) := mk5 ![0, 2, 3, 1, 4] ![0, 3, 1, 2, 4] (by decide) (by decide)
def paw : Perm (Fin 5) := mk5 ![0, 3, 4, 1, 2] ![0, 3, 4, 1, 2] (by decide) (by decide)
def pbw : Perm (Fin 5) := mk5 ![0, 1, 3, 4, 2] ![0, 1, 4, 2, 3] (by decide) (by decide)

theorem pcomm : pb * pa * pb⁻¹ * pa * (pb * pa * pb⁻¹)⁻¹ * pa⁻¹ = pc := by decide
theorem psplit : pc = pv * pw := by decide
theorem pv_sq : pv * pv = 1 := by decide
theorem pw_sq : pw * pw = 1 := by decide
theorem pv_comm : pav * pbv * pav⁻¹ * pbv⁻¹ = pv := by decide
theorem pw_comm : paw * pbw * paw⁻¹ * pbw⁻¹ = pw := by decide

theorem sign_pa : sign pa = 1 := by decide
theorem sign_pb : sign pb = 1 := by decide
theorem sign_pc : sign pc = 1 := by decide
theorem sign_pv : sign pv = 1 := by decide
theorem sign_pw : sign pw = 1 := by decide
theorem sign_pav : sign pav = 1 := by decide
theorem sign_pbv : sign pbv = 1 := by decide
theorem sign_paw : sign paw = 1 := by decide
theorem sign_pbw : sign pbw = 1 := by decide

/-- A nontrivial permutation of `Fin 5` of order dividing 5 is a five-cycle. -/
theorem cycleType_eq_five (σ : Perm (Fin 5)) (h5 : σ ^ 5 = 1) (h1 : σ ≠ 1) :
    σ.cycleType = {5} := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have ho : orderOf σ = 5 := orderOf_eq_prime h5 h1
  obtain ⟨n, hn⟩ := cycleType_prime_order (σ := σ) (by rw [ho]; norm_num)
  have hs := sum_cycleType_le σ
  rw [hn, ho] at hs
  simp at hs
  have hn0 : n = 0 := by omega
  rw [hn, ho, hn0]; rfl

theorem cycleType_pa : pa.cycleType = {5} := cycleType_eq_five pa (by decide) (by decide)
theorem cycleType_pb : pb.cycleType = {5} := cycleType_eq_five pb (by decide) (by decide)
theorem cycleType_pc : pc.cycleType = {5} := cycleType_eq_five pc (by decide) (by decide)

/-- Package an even permutation as an element of `A₅`. -/
def mkA (σ : Perm (Fin 5)) (h : sign σ = 1) : alternatingGroup (Fin 5) :=
  ⟨σ, mem_alternatingGroup.2 h⟩

def a0 := mkA pa sign_pa
def b0 := mkA pb sign_pb
def c0 := mkA pc sign_pc
def v0 := mkA pv sign_pv
def w0 := mkA pw sign_pw
def av0 := mkA pav sign_pav
def bv0 := mkA pbv sign_pbv
def aw0 := mkA paw sign_paw
def bw0 := mkA pbw sign_pbw

theorem comm0 : b0 * a0 * b0⁻¹ * a0 * (b0 * a0 * b0⁻¹)⁻¹ * a0⁻¹ = c0 := Subtype.ext pcomm
theorem split0 : c0 = v0 * w0 := Subtype.ext psplit
theorem v0_sq : v0 * v0 = 1 := Subtype.ext pv_sq
theorem w0_sq : w0 * w0 = 1 := Subtype.ext pw_sq
theorem v0_comm : av0 * bv0 * av0⁻¹ * bv0⁻¹ = v0 := Subtype.ext pv_comm
theorem w0_comm : aw0 * bw0 * aw0⁻¹ * bw0⁻¹ = w0 := Subtype.ext pw_comm

/-- Every five-cycle of `A₅` is the image of the fixed five-cycle `c0` under an automorphism of
`A₅` (conjugation by an element of `S₅`) that preserves cycle types. -/
theorem exists_aut (u : alternatingGroup (Fin 5)) (hu : (u : Perm (Fin 5)).cycleType = {5}) :
    ∃ φ : alternatingGroup (Fin 5) ≃* alternatingGroup (Fin 5), φ c0 = u ∧
      ∀ x : alternatingGroup (Fin 5),
        ((φ x : alternatingGroup (Fin 5)) : Perm (Fin 5)).cycleType =
          (x : Perm (Fin 5)).cycleType := by
  have hconj : IsConj pc (u : Perm (Fin 5)) :=
    isConj_iff_cycleType_eq.2 (by rw [hu]; exact cycleType_pc)
  obtain ⟨π, hπ⟩ := isConj_iff.1 hconj
  refine ⟨MulAut.conjNormal π, Subtype.ext ?_, fun x => ?_⟩
  · rw [MulAut.conjNormal_apply]; exact hπ
  · rw [MulAut.conjNormal_apply, cycleType_conj]

end A5Data

open A5Data in
/-- The five-cycles of `A₅` are a good class. -/
theorem goodClass_A5 :
    GoodClass (alternatingGroup (Fin 5))
      {g | (g : Equiv.Perm (Fin 5)).cycleType = {5}} where
  inv_mem := by
    intro u hu
    simp only [Set.mem_ofPred_eq] at hu ⊢
    rw [Subgroup.coe_inv, Equiv.Perm.cycleType_inv]; exact hu
  conj_mem := by
    intro u hu g
    simp only [Set.mem_ofPred_eq] at hu ⊢
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.cycleType_conj]
    exact hu
  comm := by
    intro u hu
    obtain ⟨φ, hφ, hct⟩ := exists_aut u hu
    refine ⟨φ a0, (hct a0).trans cycleType_pa, φ b0, (hct b0).trans cycleType_pb, ?_⟩
    rw [← hφ, ← comm0]
    simp only [map_mul, map_inv]
  split := by
    intro u hu
    obtain ⟨φ, hφ, -⟩ := exists_aut u hu
    refine ⟨φ v0, φ w0, φ av0, φ bv0, φ aw0, φ bw0, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← hφ, ← map_mul, split0]
    · rw [← map_mul, v0_sq, map_one]
    · rw [← map_mul, w0_sq, map_one]
    · rw [← v0_comm]; simp only [map_mul, map_inv]
    · rw [← w0_comm]; simp only [map_mul, map_inv]
  gen := by
    obtain ⟨C, hCdef⟩ : ∃ C : Set (alternatingGroup (Fin 5)),
      C = {g : alternatingGroup (Fin 5) | (g : Equiv.Perm (Fin 5)).cycleType = {5}} :=
      ⟨_, rfl⟩
    rw [← hCdef]
    have hconj : Group.conjugatesOfSet C = C := by
      refine Set.Subset.antisymm ?_ Group.subset_conjugatesOfSet
      intro x hx
      obtain ⟨a, ha, hax⟩ := Group.mem_conjugatesOfSet_iff.1 hx
      obtain ⟨c, rfl⟩ := isConj_iff.1 hax
      rw [hCdef] at ha ⊢
      simp only [Set.mem_ofPred_eq] at ha ⊢
      rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.cycleType_conj]
      exact ha
    have hnc : Subgroup.closure C = Subgroup.normalClosure C := by
      rw [Subgroup.normalClosure, hconj]
    rw [hnc]
    rcases alternatingGroup.normal_subgroup_eq_bot_or_eq_top (α := Fin 5) (by simp)
      (N := Subgroup.normalClosure C) with h | h
    · exfalso
      have hc0 : c0 ∈ Subgroup.normalClosure C :=
        Subgroup.subset_normalClosure (by rw [hCdef]; exact cycleType_pc)
      rw [h, Subgroup.mem_bot] at hc0
      have : pc = 1 := congrArg Subtype.val hc0
      exact absurd this (by decide)
    · exact h

end DepthThree

#print axioms DepthThree.exists_conj_word
#print axioms DepthThree.exists_separating
#print axioms DepthThree.goodClass_A5
