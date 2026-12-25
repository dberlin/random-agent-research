module

public import SlackImage
public import SlackCommon
public import SlackEndSlots
public import SlackPair

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular.Slack
open Classical Finset Joint JointKernel SlackInterior

variable {n m N q e : ℕ} {K J : Type} [Field K] [Finite J] {t : J → ℕ}

private theorem slot_alignment (L : Layout (Fin n) (Fin N) (LowSlot q n) (LowSlot q n) (Fin N) m)
    (σ : Equiv.Perm (Fin n)) (hslot : ∀ i, (σ (L.axis (.inr i))).val = i.val + 2)
    (hnm : n = m + 2) : L.Aligned σ := by
  intro k
  constructor
  · intro hk
    let i : Fin m := ⟨(σ k).val - 2,by omega⟩
    refine ⟨i,σ.injective (Fin.ext ?_)⟩
    rw [hslot]
    exact Nat.sub_add_cancel hk
  · rintro ⟨i,rfl⟩
    rw [hslot]; omega

/-- One set of three probes covers all systems in an orientation. Only the
systems eligible for a probe enter its simultaneous separation problem. -/
theorem select_readings [Nonempty (Fin N)] (a : (Bool ⊕ Fin m) ≃ Fin n)
    (σ : Equiv.Perm (Fin n)) (hslot : ∀ i, (σ (a (.inr i))).val = i.val + 2)
    (hn : 3 ≤ n) (hnm : n = m + 2) (hq : 0 < q) (B : Subfield K) [Infinite B]
    (lown : Widths.low q n ≤ N) (tall : ∀ i : Fin m, width q (n^n) (i.val + 2) ≤ N)
    (G : ∀ j, System (univ : Finset (Fin n)) (Fin N) K (t j))
    (size : ∀ j, t j ≤ q) (two : ∀ j i, ((G j).D i).card + 2 ≤ n)
    (P Q : Scan N K (LowSlot q n)) (S : Fin m → Module.End K (Fin N → K))
    (left right : J → Prop)
    (detect : ∀ j, let W := (pairSpan (G j) (a (.inl false)) (a (.inl true))).map (compressPair P Q)
                   (left j → right j → Detects W
                     (initialBlock (Fin (width q (n^n) 1)) q (Widths.root q e))
                     (initialBlock (Fin (width q (n^n) 1)) q (Widths.root q e))) ∧
                   (left j → ¬right j → Detects W (0 : Fin 0 → _)
                     (initialBlock (Fin (width q (n^n) 1)) q (Widths.columns q e)))) :
    ∃ (R0 : (LowSlot q n × LowSlot q n × (∀ i : Fin m, Hi q n i) → K) →ₗ[K]
        (Fin (Widths.neither q n) → K))
      (R1 : (LowSlot q n × (∀ i : Fin m, Hi q n i) → K) →ₗ[K] (Fin (Widths.remote q n) → K))
      (R2 : ((∀ i : Fin m, Hi q n i) → K) →ₗ[K] (Fin (Widths.ell q e * q * Widths.tail q n) → K)),
      (∀ u, (∀ p, u p ∈ B) → ∀ i, R0 u i ∈ B) ∧
      (∀ u, (∀ p, u p ∈ B) → ∀ i, R1 u i ∈ B) ∧
      (∀ u, (∀ p, u p ∈ B) → ∀ i, R2 u i ∈ B) ∧
      ∀ j, ∀ T ∈ (G j).space,
        let F : LowSlot q n → LowSlot q n → (∀ i : Fin m, Hi q n i) → K :=
          fun x y h => readout a P Q (Z := fun _ => Fin N) S T x y (fun i => Fin.castLE (tall i) (h i))
        (¬left j → ¬right j → R0 (fun p => F p.1 p.2.1 p.2.2) = 0 → ∀ h, (fun x y => F x y h) = 0) ∧
        (left j → ¬right j → (∀ h i, colOutput
          (initialBlock (Fin (width q (n^n) 1)) q (Widths.columns q e) i) (fun x y => F x y h) = 0) →
          (∀ x, R1 (fun p => F x p.1 p.2) = 0) → ∀ h, (fun x y => F x y h) = 0) ∧
        (left j → right j → (∀ x y, R2 (F x y) = 0) → ∀ h, (fun x y => F x y h) ∈
          (pairSpan (G j) (a (.inl false)) (a (.inl true))).map (compressPair P Q)) := by
  have low := (lowSlot_card q n).le
  let L := scanLayout a (low.trans lown) (low.trans lown)
  let z (h : ∀ i : Fin m, Hi q n i) (i : Fin m) := Fin.castLE (tall i) (h i)
  -- Use the same image operation as `Layout.within_of_sides` on a general alphabet.
  let : DecidableEq (Fin N) := fun _ _ => Classical.propDecidable _
  let U (i : Fin m) := univ.image fun h => z h i
  have clip (i) : (U i).card ≤ Widths.raw q n (i.val + 2) := by
    have sub : U i ⊆ univ.image (Fin.castLE (tall i)) := by
      intro v hv
      obtain ⟨h,_,rfl⟩ := mem_image.mp hv
      exact mem_image.mpr ⟨h i,mem_univ _,rfl⟩
    apply ((card_le_card sub).trans card_image_le).trans
    rw [card_univ,Fintype.card_fin]
    exact Nat.le_add_right _ _
  have align := slot_alignment L σ hslot hnm
  have fit : L.Within z q σ := by
    apply L.within_of_sides z align low low
    intro i
    change (U i).card ≤ Widths.cap q n (σ (a (.inr i))).val
    rw [hslot]
    exact (clip i).trans (Widths.raw_le_cap hn q _)
  choose H fixed span image using fun j =>
    scan_image a (low.trans lown) (low.trans lown) (G j) (two j) P Q S
  let J0 := {j // ¬left j ∧ ¬right j}
  let J1 := {j // left j ∧ ¬right j}
  let J2 := {j // left j ∧ right j}
  obtain ⟨R0,base0,test0⟩ := simultaneous_neither B L (fun j : J0 => H j.val) z hn hq
    (fun j => size j.val) (fun j => fixed j.val) align fit
  let c := initialBlock (F := K) (Fin (width q (n^n) 1)) q (Widths.columns q e)
  have one (j : J1) : Detects (L.localPair (H j.val)) (0 : Fin 0 → _) c := by
    rw [span j.val]
    exact (detect j.val).2 j.property.1 j.property.2
  obtain ⟨R1,base1,test1⟩ := simultaneous_one B L (fun j : J1 => H j.val) z hn hq
    (fun j => size j.val) (fun j => fixed j.val) align fit c one
  have banks (j : J2) : ∃ C : LowSlot q n × LowSlot q n → Module.Dual K (LowSlot q n → LowSlot q n → K),
      Nonempty (Bank L (H j.val) C (Widths.ell q e) q) := by
    have d := (detect j.val).1 j.property.1 j.property.2
    rw [← span j.val] at d
    rw [Widths.ell,two_mul,← add_assoc]
    exact bank_of_detection (size j.val) d
  choose C bank using banks
  obtain ⟨R2,base2,test2⟩ := simultaneous_high B z U (fun h i => mem_image.mpr ⟨h,mem_univ _,rfl⟩)
    (high_tail hnm hq U clip) (fun j : J2 => Classical.choice (bank j))
  refine ⟨R0,R1,R2,base0,base1,base2,?_⟩
  intro j T mem F
  obtain ⟨V,hV,read⟩ := image j T mem
  have fibre (h) : L.fibre V (z h) = fun x y => F x y h := funext fun x => funext fun y => read x y (z h)
  refine ⟨fun nl nr zero h => ?_,fun l nr cols zero h => ?_,fun l r zero h => ?_⟩
  · rw [← fibre h]
    apply test0 ⟨j,nl,nr⟩ V hV _ h
    simpa only [fibre] using zero
  · rw [← fibre h]
    apply test1 ⟨j,l,nr⟩ V hV _ _ h
    · intro k i; rw [fibre]; exact cols k i
    · intro x
      change R1 (fun p => L.fibre V (z p.2) x p.1) = 0
      simp only [fibre]
      exact zero x
  · rw [← fibre h,← span j]
    apply test2 ⟨j,l,r⟩ V hV _ h
    intro x y
    simp only [fibre]
    exact zero x y

#check select_readings
#print axioms select_readings
end SliceCore.Block.Rectangular.Slack
