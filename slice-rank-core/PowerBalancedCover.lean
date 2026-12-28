module

public import PowerPassiveBoxMin
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Logic.Equiv.Fintype

/-! The exact fractional cover in the balanced matching example of Theorem 33. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power.Passive
open Classical Finset

variable {J L : Type} [Fintype J] {Y : J → Type}
  (G : SimpleGraph J) (label : ∀ i, Y i → L) {n b : ℕ}

section Blocks
variable (c : Fin n ↪ L) (e : ∀ i, Y i ≃ Fin n)
  (he : ∀ i y, label i y = c (e i y))

/-- Number all the slots in the ordered blocks at once. -/
private def blockBox (D : J × Fin b ≃ Fin n) : Box G label :=
  ⟨fun i => univ.image (fun k => (e i).symm (D (i,k))), by
    intro i x hx j _ edge y hy eq
    obtain ⟨k,_,rfl⟩ := mem_image.mp hx
    obtain ⟨l,_,rfl⟩ := mem_image.mp hy
    simp only [he, Equiv.apply_symm_apply] at eq
    exact edge.ne (congrArg Prod.fst (D.injective (c.injective eq)))⟩

private theorem block_card (D : J × Fin b ≃ Fin n) (i : J) :
    #((blockBox G label c e he D).val i) = b := by
  change #(univ.image (fun k => (e i).symm (D (i,k)))) = b
  rw [card_image_of_injective _ (fun _ _ h =>
    congrArg Prod.snd (D.injective ((e i).symm.injective h))), card_univ, Fintype.card_fin]

private theorem block_contains (D : J × Fin b ≃ Fin n) (p : ∀ i, Y i) :
    Contains G label (blockBox G label c e he D) p ↔ ∀ i, ∃ k, D (i,k) = e i (p i) := by
  simp only [Contains, blockBox, mem_image, mem_univ, true_and, Equiv.symm_apply_eq]

/-- A balanced extremizer exists independently of any upper bound on volumes. -/
theorem exists_balanced_box (c : Fin n ↪ L) (e : ∀ i, Y i ≃ Fin n)
    (he : ∀ i y, label i y = c (e i y)) (hn : n = Fintype.card J * b) :
    ∃ B : Box G label, ∀ i, #(B.val i) = b := by
  let D : J × Fin b ≃ Fin n := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_prod, Fintype.card_fin, ← hn])
  exact ⟨blockBox G label c e he D, block_card G label c e he D⟩
end Blocks

variable [∀ i, Fintype (Y i)]

private def eligibleRows := univ.filter (Valid G.Adj label)

/-- Admissibility makes the eligibility test redundant inside a box. -/
private theorem inside_card (B : Box G label) :
    #((eligibleRows G label).filter (Contains G label B)) = ∏ i, #(B.val i) := by
  have eq : (eligibleRows G label).filter (Contains G label B) = Fintype.piFinset B.val := by
    ext p
    rw [mem_filter, Fintype.mem_piFinset]
    exact ⟨fun h => h.2, fun h => ⟨mem_filter.mpr ⟨mem_univ _, fun i j hij =>
      B.property i _ (h i) j (mem_univ _) hij _ (h j)⟩, h⟩⟩
  rw [eq, Fintype.card_piFinset]

private theorem counting_lower {v : ℕ} (hv : 0 < (v : ℝ))
    (hvol : ∀ B : Box G label, (∏ i, #(B.val i)) ≤ v) :
    (#(eligibleRows G label) : ℝ) / v ≤ tau G label := by
  obtain ⟨w,hw,mass⟩ := (tau_least G label).1
  apply (div_le_iff₀ hv).mpr
  calc
    _ = ∑ _ ∈ eligibleRows G label, (1 : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ p ∈ eligibleRows G label, ∑ B ∈ univ.filter (fun B => Contains G label B p), w B :=
      sum_le_sum fun p hp => hw.2 p (mem_filter.mp hp).2
    _ = ∑ B, ((∏ i, #(B.val i) : ℕ) : ℝ) * w B := by
      simp only [sum_filter]
      rw [sum_comm]
      exact sum_congr rfl fun B _ => by rw [← sum_filter, sum_const, inside_card, nsmul_eq_mul]
    _ ≤ ∑ B, (v : ℝ) * w B := sum_le_sum fun B _ =>
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hvol B)) (hw.1 B)
    _ = _ := by rw [← mul_sum, mass, mul_comm]

/-- A transitive family of equally large boxes gives the counting bound in
reverse. Weights are summed over the entire fibre of each box. -/
private theorem symmetric_upper {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (B : Ω → Box G label) {v : ℕ} (hv : 0 < (v : ℝ))
    (hvol : ∀ z, (∏ i, #((B z).val i)) = v)
    (symm : ∀ p q, Valid G.Adj label p → Valid G.Adj label q →
      ∃ σ : Equiv.Perm Ω, ∀ z, Contains G label (B z) p ↔ Contains G label (B (σ z)) q) :
    tau G label ≤ (#(eligibleRows G label) : ℝ) / v := by
  let U := eligibleRows G label
  let a := ((#U : ℝ) / v) / Fintype.card Ω
  have pos : 0 < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have total : (Fintype.card Ω : ℝ) * a = (#U : ℝ) / v := by
    rw [mul_comm, div_mul_cancel₀ _ pos.ne']
  let w (A : Box G label) := ∑ z, if B z = A then a else 0
  let f (p : ∀ i, Y i) := ∑ z, if Contains G label (B z) p then a else 0
  refine (tau_least G label).2 ⟨w, ⟨?_, ?_⟩, ?_⟩
  · intro A
    exact sum_nonneg fun z _ => ite_nonneg (by unfold a; positivity) le_rfl
  · intro p hp
    have uniform (q) (hq : q ∈ U) : f q = f p := by
      obtain ⟨σ,hσ⟩ := symm q p (mem_filter.mp hq).2 hp
      exact Fintype.sum_equiv σ _ _ fun z => by simp only [hσ z]
    have count : (#U : ℝ) * f p = (#U : ℝ) := by
      calc
        _ = ∑ q ∈ U, f q := by rw [sum_congr rfl uniform, sum_const, nsmul_eq_mul]
        _ = ∑ _ : Ω, (v : ℝ) * a := by
          unfold f
          rw [sum_comm]
          exact sum_congr rfl fun z _ => by
            rw [← sum_filter, sum_const, nsmul_eq_mul, inside_card, hvol]
        _ = _ := by
          rw [sum_const, card_univ, nsmul_eq_mul, mul_left_comm, total, mul_comm,
            div_mul_cancel₀ _ hv.ne']
    have hU : 0 < (#U : ℝ) := Nat.cast_pos.mpr (card_pos.mpr
      ⟨p, mem_filter.mpr ⟨mem_univ _,hp⟩⟩)
    have eq : f p = 1 := mul_left_cancel₀ hU.ne' (count.trans (mul_one _).symm)
    rw [← eq]
    unfold w f
    rw [sum_comm (s := univ.filter (fun A => Contains G label A p))]
    exact le_of_eq (sum_congr rfl fun z _ => by simp only [sum_ite_eq, mem_filter, mem_univ, true_and])
  · unfold w
    rw [sum_comm]
    simpa only [sum_ite_eq, mem_univ, ↓reduceIte, sum_const, card_univ, nsmul_eq_mul] using total

/-- Exact passive cost for the matching example when the common alphabet
splits into equal blocks. The volume hypothesis is the separate AM–GM step. -/
theorem tau_balanced (hG : ∀ i j, i ≠ j → G.Adj i j)
    (c : Fin n ↪ L) (e : ∀ i, Y i ≃ Fin n) (he : ∀ i y, label i y = c (e i y))
    (hn : n = Fintype.card J * b) (hb : 0 < b)
    (hvol : ∀ B : Box G label, (∏ i, #(B.val i)) ≤ b ^ Fintype.card J) :
    tau G label = (n.descFactorial (Fintype.card J) : ℝ) / (b : ℝ) ^ Fintype.card J := by
  have inj (p : ∀ i, Y i) (hp : Valid G.Adj label p) : Function.Injective (fun i => e i (p i)) := by
    intro i j eq
    by_contra ne
    exact hp i j (hG i j ne) (by rw [he, he]; exact congrArg c eq)
  have num : #(eligibleRows G label) = n.descFactorial (Fintype.card J) := by
    let embed (p : ∀ i, Y i) (hp : p ∈ eligibleRows G label) : J ↪ Fin n :=
      ⟨fun i => e i (p i), inj p (mem_filter.mp hp).2⟩
    have eq : #(eligibleRows G label) = #(univ : Finset (J ↪ Fin n)) := by
      refine card_bij embed (fun _ _ => mem_univ _) ?_ ?_
      · intro p hp q hq h
        funext i
        exact (e i).injective (DFunLike.congr_fun h i)
      · intro f _
        let p := fun i => (e i).symm (f i)
        have valid : Valid G.Adj label p := by
          intro i j hij h
          simp only [he, p, Equiv.apply_symm_apply] at h
          exact hij.ne (f.injective (c.injective h))
        refine ⟨p, mem_filter.mpr ⟨mem_univ _,valid⟩, ?_⟩
        exact DFunLike.ext _ _ fun i => (e i).apply_symm_apply (f i)
    rw [eq, card_univ, Fintype.card_embedding_eq, Fintype.card_fin]
  have hv : 0 < ((b ^ Fintype.card J : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos hb _)
  rw [← num, ← Nat.cast_pow]
  refine le_antisymm ?_ (counting_lower G label hv hvol)
  let _ : Nonempty (J × Fin b ≃ Fin n) := ⟨Fintype.equivFinOfCardEq (by
    rw [Fintype.card_prod, Fintype.card_fin, ← hn])⟩
  refine symmetric_upper G label (blockBox (b := b) G label c e he) hv ?_ ?_
  · intro D
    simp only [block_card, prod_const, card_univ]
  · intro p q hp hq
    obtain ⟨ρ,hρ⟩ := Equiv.Perm.exists_extending_pair _ _ (inj p hp) (inj q hq)
    change ∀ i, ρ (e i (p i)) = e i (q i) at hρ
    refine ⟨(Equiv.refl (J × Fin b)).equivCongr ρ, fun D => ?_⟩
    simp only [block_contains, Equiv.equivCongr_apply_apply, ← hρ, ρ.injective.eq_iff]
    rfl

#check exists_balanced_box
#print axioms exists_balanced_box
#check tau_balanced
#print axioms tau_balanced
end SliceCore.TensorTransport.Power.Passive
