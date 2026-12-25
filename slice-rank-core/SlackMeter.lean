module

public import SlackCommon
public import SlackEndSlots
public import SlackPair

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular.Slack
open Joint JointKernel

/-- The margin, neither-axis, column, one-axis, and two-axis readings. -/
abbrev Meter (q n m e : ℕ) :=
  ((RawSlot q n × RawSlot q n × Margin q n m) ⊕ Fin (Widths.neither q n)) ⊕
  ((RawSlot q n × ((Fin (Widths.columns q e) × (∀ i : Fin m, Hi q n i)) ⊕
    Fin (Widths.remote q n))) ⊕
   (RawSlot q n × RawSlot q n × Fin (Widths.ell q e * q * Widths.tail q n)))

variable {q n m e : ℕ} {K : Type} [Field K] (B : Subfield K)
  (R0 : (LowSlot q n × LowSlot q n × (∀ i : Fin m, Hi q n i) → K) →ₗ[K]
    (Fin (Widths.neither q n) → K))
  (R1 : (LowSlot q n × (∀ i : Fin m, Hi q n i) → K) →ₗ[K] (Fin (Widths.remote q n) → K))
  (R2 : ((∀ i : Fin m, Hi q n i) → K) →ₗ[K] (Fin (Widths.ell q e * q * Widths.tail q n) → K))

/-- Keep raw axes where the corresponding multiplier is unrestricted. -/
def meter : (RawSlot q n → RawSlot q n → (∀ i : Fin m, Hi q n i ⊕ Fin q) → K) →ₗ[K]
    (Meter q n m e → K) :=
  let atSlot (x y : RawSlot q n) (z : ∀ i : Fin m, Hi q n i ⊕ Fin q) :
      Module.Dual K (RawSlot q n → RawSlot q n → (∀ i : Fin m, Hi q n i ⊕ Fin q) → K) :=
    { toFun F := F x y z
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  let inside (x y : RawSlot q n) (h : ∀ i : Fin m, Hi q n i) := atSlot x y (fun i => .inl (h i))
  LinearMap.pi (Sum.elim
    (Sum.elim (fun p => atSlot p.1 p.2.1 p.2.2.val)
      (fun i => (LinearMap.proj i).comp (R0.comp (LinearMap.pi fun p =>
        inside (.inl p.1) (.inl p.2.1) p.2.2))))
    (Sum.elim (fun p => Sum.elim
      (fun c => (initialBlock (Fin (width q (n^n) 1)) q (Widths.columns q e) c.1).comp
        (LinearMap.pi fun y => inside p.1 (.inl y) c.2))
      (fun i => (LinearMap.proj i).comp (R1.comp (LinearMap.pi fun t =>
        inside p.1 (.inl t.1) t.2))) p.2)
      (fun p => (LinearMap.proj p.2.2).comp (R2.comp (LinearMap.pi (inside p.1 p.2.1))))))

theorem meter_base
    (b0 : ∀ u, (∀ p, u p ∈ B) → ∀ i, R0 u i ∈ B)
    (b1 : ∀ u, (∀ p, u p ∈ B) → ∀ i, R1 u i ∈ B)
    (b2 : ∀ u, (∀ p, u p ∈ B) → ∀ i, R2 u i ∈ B)
    (F : RawSlot q n → RawSlot q n → (∀ i : Fin m, Hi q n i ⊕ Fin q) → K)
    (base : ∀ x y z, F x y z ∈ B) (a : Meter q n m e) : meter R0 R1 R2 F a ∈ B := by
  rcases a with (⟨x,y,z⟩|i)|(⟨x,⟨i,h⟩|i⟩|⟨x,y,i⟩)
  · exact base x y z.val
  · exact b0 (fun p => F (.inl p.1) (.inl p.2.1) (fun j => .inl (p.2.2 j)))
      (fun _ => base _ _ _) i
  · change initialBlock (Fin (width q (n^n) 1)) q (Widths.columns q e) i
      (fun y => F x (.inl y) (fun j => .inl (h j))) ∈ B
    unfold initialBlock initial
    split
    · exact base _ _ _
    · exact B.zero_mem
  · exact b1 (fun p => F x (.inl p.1) (fun j => .inl (p.2 j))) (fun _ => base _ _ _) i
  · exact b2 (fun h => F x y (fun j => .inl (h j))) (fun _ => base _ _ _) i

theorem meter_zero (F : RawSlot q n → RawSlot q n → (∀ i : Fin m, Hi q n i ⊕ Fin q) → K)
    (zero : meter R0 R1 R2 F = 0) :
    (∀ x y (z : Margin q n m), F x y z.val = 0) ∧
    R0 (fun p => F (.inl p.1) (.inl p.2.1) (fun i => .inl (p.2.2 i))) = 0 ∧
    (∀ x (h : ∀ i : Fin m, Hi q n i) i,
      initialBlock (Fin (width q (n^n) 1)) q (Widths.columns q e) i
        (fun y => F x (.inl y) (fun j => .inl (h j))) = 0) ∧
    (∀ x, R1 (fun p => F x (.inl p.1) (fun i => .inl (p.2 i))) = 0) ∧
    ∀ x y, R2 (fun h => F x y (fun i => .inl (h i))) = 0 := by
  exact ⟨fun x y z => congrFun zero (.inl (.inl (x,y,z))),
    funext fun i => congrFun zero (.inl (.inr i)),
    fun x h i => congrFun zero (.inr (.inl (x,.inl (i,h)))),
    fun x => funext fun i => congrFun zero (.inr (.inl (x,.inr i))),
    fun x y => funext fun i => congrFun zero (.inr (.inr (x,y,i)))⟩

#check Meter
#print axioms Meter
#check meter
#print axioms meter
#check meter_base
#print axioms meter_base
#check meter_zero
#print axioms meter_zero
end SliceCore.Block.Rectangular.Slack
