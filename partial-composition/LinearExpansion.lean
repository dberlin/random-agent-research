module
public import LinearCapacity
public import LinearStageError
public import LinearSparseWeight
public import Certificates

@[expose] public section
namespace PartialComposition.Secret.Linear
open Finset
open scoped Classical
noncomputable section

abbrev Label (N : ℕ) := Fin (2^labels N)
abbrev Group (N : ℕ) := Fin (groups N)
abbrev Letter (t : ℕ) := Fin (alphabet t)

def cutoff (N t : ℕ) := 3 * (groups N * 2^t)

def error (N : ℕ) : ℝ :=
  2^labels N * (16^(groups N/8))⁻¹ * Real.exp (36*groups N/4096)

/-- Only local, uncorrected slot laws are required; no hardness, list-size,
    packing or multi-stage assumptions enter here. -/
structure SlotLaws (T A S : Type) [Fintype T] [Fintype A] (D : ℕ) (δ : ℝ) where
  decode : (T → A) → S
  law : S → Cube (T × A) → ℝ
  target : Cube (T × A) → ℝ
  pos : ∀ s z, 0 ≤ law s z
  mass : ∀ s, ∑ z, law s z = 1
  good : ∀ s z, law s z ≠ 0 → ∃ a, decode a = s ∧ z = single a
  low : ∀ s, Vanishes (fun z => target z - law s z) (Fintype.card T / 4)
  gap : ∀ s f, Deg (ordinary (T × A)).coord D f → (∀ z, |f z| ≤ 1) →
    |∑ z, (target z - law s z)*f z| ≤ δ

abbrev Slot (N t : ℕ) :=
  SlotLaws (Group N) (Letter t) (Label N) (cutoff N t) (error N)

variable {N t i r : ℕ}

/-- Keep real addresses unchanged as binary vectors. The first unused label
    denotes the dummy, so no carry is introduced on a real address. -/
def name (N : ℕ) (i : Option (Fin r)) (_ : Unit) : Label N :=
  Fin.ofNat (2^labels N) (i.elim r Fin.val)

theorem name_injective (room : i < 2^labels N) : Function.Injective (name (r:=i) N) := by
  intro x y h
  have bound (z : Option (Fin i)) : z.elim i Fin.val < 2^labels N := by
    cases z with
    | none => exact room
    | some j => exact j.isLt.trans room
  have e := congrArg Fin.val (congrFun h ())
  simp only [name, Fin.val_ofNat, Nat.mod_eq_of_lt (bound _)] at e
  cases x <;> cases y <;> simp [Option.elim, Fin.ext_iff] at e ⊢ <;> omega

def flatten (N t r : ℕ) : Family.Bits (Fin r) Unit (Group N) (Letter t) ≃
    Fin (r * (groups N * alphabet t)) :=
  (Equiv.prodCongr (Equiv.prodPUnit (Fin r)) finProdFinEquiv).trans finProdFinEquiv

def expand (P : Printed i) (S : Slot N t) (r : ℕ) : Printed (r * (groups N * alphabet t)) where
  L := P.L × Unit × Group N
  W := Family.Witness P.L P.W (Fin r) Unit (Group N) (Letter t)
  family := (P.family.expand (Fin r) S.decode (name N)).remap (flatten N t r)

theorem width_expand (P : Printed i) (S : Slot N t) (r : ℕ) :
    (expand P S r).width = P.width * groups N := by
  change Fintype.card (P.L × Unit × Group N) = _
  simp [Printed.width, Group]

theorem size_expand (P : Printed i) (S : Slot N t) (r : ℕ) :
    (expand P S r).size = P.size * (r * alphabet t ^ groups N)^P.width := by
  change Fintype.card (P.W × (P.L → Fin r) × (P.L → Unit → Group N → Letter t)) = _
  simp [Printed.size, Printed.width, Group, Letter, mul_pow]

theorem expand_hard {l : List ℕ} (large : 16 ≤ depth N) (h : Fits N (t :: l))
    (chain : (t :: l).IsChain (fun t u => 2*u+1 ≤ 3*t)) (S : Slot N t)
    (P : Printed (inputs N l))
    (old : P.family.Hard (weight (bits N) l) (degree (bits N) l) (1/3)) :
    (expand P S (weight (bits N) l)).family.Hard
      (weight (bits N) (t :: l)) (degree (bits N) (t :: l)) (1/3) := by
  let R := Fin (weight (bits N) l)
  have c : Fintype.card R = weight (bits N) l := Fintype.card_fin _
  have g : Fintype.card (Group N) = groups N := Fintype.card_fin _
  have a : Fintype.card (Letter t) = alphabet t := Fintype.card_fin _
  obtain ⟨bound, big, dv⟩ := group_bound large
  have : Nonempty (Group N) := ⟨⟨0, by omega⟩⟩
  have hδ : 0 ≤ error N := by unfold error; positivity
  have n := base_size large
  have small := stageError bound dv (label_bound N) (by omega) (slots_bound large h.tail.1) hδ le_rfl
  have d : degree (bits N) l * cutoff N t / 3 = degree (bits N) (t :: l) := by
    rw [cutoff, Nat.mul_div_assoc _ (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (by decide),
      degree_cons, mul_comm (degree _ _)]
    rfl
  have range : groups N / 4 ≤ cutoff N t := by
    have p := Nat.le_mul_of_pos_right (groups N) (show 0 < 2^t by positivity)
    unfold cutoff; omega
  have step := P.family.linear_step (R:=R) (D:=cutoff N t) (θ':=weight (bits N) (t :: l))
    S.decode (name N) (name_injective (label_room large h.tail.1 chain.tail))
    (by rw [c]; exact old : P.family.Hard (Fintype.card R) (degree (bits N) l) (1/3))
    S.law S.target S.pos S.mass S.good (by rw [g]; exact dvd_trans (by decide : 4 ∣ 8) dv)
    (dvd_mul_right _ _) (by rw [g]; exact range) S.low hδ
    (by rw [c]; exact small) S.gap (by rw [g,c,d,a]; exact correction_budget chain)
  rw [d] at step
  exact Family.remap_hard _ step (flatten N t _).toEmbedding le_rfl

#check expand_hard
#print axioms expand_hard
#check size_expand
#print axioms size_expand
end
end PartialComposition.Secret.Linear
