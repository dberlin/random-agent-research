module

public import RichLayout
public import SmallBox

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList
open Classical Finset

/-- One set of alphabets, supports and actual lists, chosen before the field.
The guarded family has one more tensor and uses just the second list. -/
def Forcing (n q s K : ℕ) : Prop :=
  ∃ (w : Axis n → ℕ) (_ : ∀ i, Nonempty (Fin (w i))) (a b c : Axis n)
    (M : Layout (fun i => Fin (w i)) (Fin s) (Late n) a b c (Fin.last n)),
    let X := fun i => Fin (w i)
    let L := Fintype.card M.Slot
    let first := patterns (pair X M.ab)
    let second := patterns M.second
    M.Comparison (scale q K ^ 2) ∧ K * scale q K ^ 2 < q ∧ q ≤ 4*K * scale q K ^ 2 ∧
    Fintype.card (PairSlot X a b) < q ∧ L < q ∧
    (∀ i, (first i).parts.card = 2) ∧ (∀ i, (second i).parts.card = 2) ∧
    ∀ (F : Type) [Field F],
      (∀ j z, M.data F j z = 0 ∨ M.data F j z = 1) ∧
      (∀ j z, attach (M.data F) L j z = 0 ∨ attach (M.data F) L j z = 1) ∧
      (∀ S, (∀ j, Extends S (M.data F j) first) → (∀ j, Extends S (M.data F j) second) →
        (∀ i, S i = univ) ∧ s^2 * q ^ twicePower n ≤
          (4*K) ^ twicePower n * (S (Fin.last n)).card^2) ∧
      (∀ S, (∀ j, Extends S (attach (M.data F) L j) second) →
        (∀ i, S i = univ) ∧ (s+1)^2 * q ^ twicePower n ≤
          (4*K) ^ twicePower n * (2 * (S (Fin.last n)).card)^2)

def listFactor (n B : ℕ) := Layout.budget (Late n) (widthFactor n B)

theorem listFactor_pos {n B : ℕ} (hb : 0 < B) : 0 < listFactor n B := by
  unfold listFactor Layout.budget widthFactor
  positivity

/-- The threshold does not depend on the number of output groups. -/
theorem forcing_of_prefixes {n B k₀ : ℕ} (hn : 3 ≤ n) (hb : 0 < B)
    (systems : ∀ k ≥ k₀, ∀ d : Late n,
      ∃ P : Prefix (I := Axis n) Fin.val k B d.val.val, Nonempty (Diagonal P)) :
    ∃ q₀ : ℕ, ∀ q ≥ q₀, ∀ s : ℕ, 0 < s → Forcing n q s (listFactor n B) := by
  let C := widthFactor n B
  let K := listFactor n B
  let U := k₀ + C^2 + K + 1
  have pos : 0 < K := listFactor_pos hb
  refine ⟨K*U^2+1,fun q hq s hs => ?_⟩
  let k := scale q K
  have big : U ≤ k := by
    change U ≤ Nat.sqrt ((q-1)/K)
    rw [Nat.le_sqrt, Nat.le_div_iff_mul_le pos,mul_comm,← pow_two]
    omega
  have large : K < q := by
    have : 0 < U := by unfold U; omega
    have := Nat.le_mul_of_pos_right K (show 0 < U^2 by positivity)
    omega
  have k0 : k₀ ≤ k := by unfold U at big; omega
  have cap : C^2 + 1 ≤ k := by unfold U at big; omega
  have kg : K < k := by unfold U at big; omega
  have kp : 0 < k := by omega
  have cp : 0 < C := by unfold C widthFactor; positivity
  let X := Alphabet C k n s
  let : NeZero s := ⟨hs.ne'⟩
  choose P rich using systems k k0
  obtain ⟨M,⟨copies⟩,cost,x,y,⟨groups⟩,wide,⟨reserve⟩⟩ :=
    packed_rich hn hb hs cap P (fun d => (rich d).some)
  let : ∀ i, Nonempty (X i) := fun i => Fintype.card_pos_iff.mp
    (lt_of_lt_of_le (show 0 < C*k^increment i.val by positivity) (wide i))
  have length : Fintype.card M.Slot ≤ K*k^2 := M.cost_le (Nat.one_le_pow _ _ kp) x y cost
  have guard : ∀ i : Axis n, i ≠ ⟨0,by omega⟩ → i ≠ ⟨1,by omega⟩ →
      Fintype.card M.Slot + 1 ≤ Fintype.card (X i) := by
    intro i ha hb'
    have h0 : i.val ≠ 0 := fun e => ha (Fin.ext e)
    have h1 : i.val ≠ 1 := fun e => hb' (Fin.ext e)
    exact (Nat.succ_le_succ length).trans ((guard_room kg cp (show 2 ≤ i.val by omega)).trans (wide i))
  refine ⟨fun i => side C k n s i.val, ‹∀ i, Nonempty (X i)›,_,_,_,M,?_⟩
  obtain ⟨h₁,h₂,b₁,b₂,all⟩ := M.from_copies (n := n) (Fintype.card_fin _) pos large copies groups x y cost
  have hy : 2 ≤ Fintype.card (X ⟨1,by omega⟩) := by
    apply le_trans _ (wide _)
    change 2 ≤ C*k^2
    exact le_trans (by nlinarith : 2 ≤ k^2) (Nat.le_mul_of_pos_left _ cp)
  have bounds := scale_bounds pos large
  refine ⟨M.comparison reserve hy,bounds.1,bounds.2,h₁,h₂,b₁,b₂,fun F _ => ?_⟩
  obtain ⟨binary,guarded,two,one⟩ := all F
  refine ⟨binary,guarded,?_,?_⟩
  · simpa only [Axis,Fintype.card_fin,Nat.add_sub_cancel] using! two
  · simpa only [Axis,Fintype.card_option,Fintype.card_fin,Nat.add_sub_cancel] using! one guard

#check forcing_of_prefixes
#print axioms forcing_of_prefixes
end SliceCore.Block.Joint.TwoList
