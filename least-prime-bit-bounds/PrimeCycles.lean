module
public import FourCycle
public import LiftedDigits
public import PrimePeriods

/-! Counting the terms which survive cancellation on a full residue period.
If no corner occurs just once, each row index or the corresponding column
index has a repeated label. This costs at least h free labels overall. -/
@[expose] public section
noncomputable section
namespace LeastPrimeBitBounds
open Finset GrowingBudget GrowingBudget.FreqModel
open scoped Classical

abbrev Axis (h : ℕ) := Fin h × Bool
abbrev Corner (h : ℕ) := Axis h × Bool
abbrev Board (h : ℕ) (X Y : Type) := (Axis h → X) × (Axis h → Y)
variable {h m t : ℕ} {X Y : Type} [Fintype X] [Fintype Y]

def entry (z : Board h X Y) (i : Corner h) := (z.1 i.1,z.2 (i.1.1,i.2))

def UniqueAt {I X : Type} (f : I → X) (i : I) := ∀ j, f i = f j → i = j

def repeated (h : ℕ) (X Y : Type) [Fintype X] [Fintype Y] :=
  univ.filter fun z : Board h X Y => ¬ ∃ i, UniqueAt (entry z) i

section Count
variable {I Z : Type} [Fintype I] [Fintype Z]

def singles (f : I → Z) := univ.filter (UniqueAt f)

omit [Fintype Z] in
theorem image_card_bound (f : I → Z) :
    2*(univ.image f).card ≤ Fintype.card I + (singles f).card := by
  let S := univ.image f
  have hs : ∀ i ∈ univ, f i ∈ S := fun i _ => mem_image_of_mem _ (mem_univ i)
  have aux (z : Z) (hz : z ∈ S) :
      2 ≤ (univ.filter (fun i => f i = z)).card + ((singles f).filter (fun i => f i = z)).card := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    have hi : i ∈ univ.filter (fun j => f j = f i) := mem_filter.mpr ⟨mem_univ i,rfl⟩
    by_cases hu : UniqueAt f i
    · have h1 : 0 < (univ.filter (fun j => f j = f i)).card := card_pos.mpr ⟨i,hi⟩
      have h2 : 0 < ((singles f).filter (fun j => f j = f i)).card :=
        card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hu⟩,rfl⟩⟩
      omega
    · unfold UniqueAt at hu
      push Not at hu
      obtain ⟨j,he,hne⟩ := hu
      have h1 : 1 < (univ.filter (fun j => f j = f i)).card :=
        one_lt_card.mpr ⟨i,hi,j,mem_filter.mpr ⟨mem_univ _,he.symm⟩,hne⟩
      omega
  have hsum := sum_le_sum aux
  rw [sum_add_distrib,← card_eq_sum_card_fiberwise hs,
    ← card_eq_sum_card_fiberwise (s := singles f) (fun i _ => hs i (mem_univ _)),card_univ,
    sum_const,smul_eq_mul,mul_comm] at hsum
  exact hsum

def smallRange (I Z : Type) [Fintype I] [DecidableEq I] [Fintype Z] (d : ℕ) :=
  univ.filter fun f : I → Z => (univ.image f).card ≤ d

theorem small_range_count [DecidableEq I] (d : ℕ) [Nonempty Z] :
    (smallRange I Z d).card ≤
      d^(Fintype.card I) * (Fintype.card Z)^d := by
  let decode (w : (I → Fin d) × (Fin d → Z)) := w.2 ∘ w.1
  have sub : (univ.filter fun f : I → Z => (univ.image f).card ≤ d) ⊆ univ.image decode := by
    intro f hf
    let S := univ.image f
    have hc : Fintype.card S ≤ Fintype.card (Fin d) := by
      rw [Fintype.card_coe,Fintype.card_fin]; exact (mem_filter.mp hf).2
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
    let g := Function.extend e (fun x : ↥S => x.val) (fun _ => Classical.arbitrary Z)
    refine mem_image.mpr ⟨(fun i => e ⟨f i,mem_image_of_mem f (mem_univ i)⟩,g),mem_univ _,?_⟩
    funext i
    exact e.injective.extend_apply (fun x : ↥S => x.val) (fun _ => Classical.arbitrary Z)
      ⟨f i,mem_image_of_mem f (mem_univ i)⟩
  simpa [smallRange,Fintype.card_fun] using (card_le_card sub).trans card_image_le
end Count

theorem repeated_size {z : Board h X Y} (hz : z ∈ repeated h X Y) :
    (univ.image z.1).card + (univ.image z.2).card ≤ 3*h := by
  have hd : Disjoint (singles z.1) (singles z.2) := by
    apply disjoint_left.mpr
    rintro ⟨i,b⟩ hu hv
    apply (mem_filter.mp hz).2
    refine ⟨((i,b),b),?_⟩
    rintro ⟨⟨j,c⟩,d⟩ he
    have h1 : (i,b) = (j,c) := (mem_filter.mp hu).2 _ (congrArg Prod.fst he)
    have h2 : (i,b) = (j,d) := (mem_filter.mp hv).2 _ (congrArg Prod.snd he)
    have hd : b = d := congrArg Prod.snd h2
    exact Prod.ext h1 hd
  have ha := image_card_bound z.1
  have hb := image_card_bound z.2
  have hc := card_le_univ (singles z.1 ∪ singles z.2)
  rw [card_union_of_disjoint hd] at hc
  simp only [Axis,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at ha hb hc
  omega

def boardFee (h : ℕ) := (2*h+1)^(4*h+1)

private theorem label_bound {i j x y a b : ℕ}
    (hi : i ≤ 2*h) (hj : j ≤ 2*h) (hij : i+h ≤ 2*h + (2*h-j))
    (ha : a ≤ i^(2*h)*x^i) (hb : b ≤ j^(2*h)*y^j) (hp : 0 < x) (hxy : x ≤ y) :
    a*b*x^h ≤ x^(2*h)*y^(2*h)*(2*h+1)^(4*h) := by
  have exp : x^(i+h) * y^j ≤ x^(2*h) * y^(2*h) := by
    calc
      _ ≤ x^(2*h+(2*h-j)) * y^j := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp hij)
      _ ≤ x^(2*h) * y^(2*h-j) * y^j := by
        rw [pow_add]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hxy _))
      _ = _ := by rw [mul_assoc,← pow_add,Nat.sub_add_cancel hj]
  calc
    _ ≤ (i^(2*h)*x^i)*(j^(2*h)*y^j)*x^h := Nat.mul_le_mul_right _ (Nat.mul_le_mul ha hb)
    _ = (x^(i+h)*y^j)*(i^(2*h)*j^(2*h)) := by rw [pow_add]; ring
    _ ≤ (x^(2*h)*y^(2*h))*((2*h+1)^(2*h)*(2*h+1)^(2*h)) := Nat.mul_le_mul exp
      (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_succ_of_le hi) _) (Nat.pow_le_pow_left (Nat.le_succ_of_le hj) _))
    _ = _ := by rw [← pow_add (2*h+1),show 2*h+2*h=4*h by omega]

theorem board_card (h : ℕ) (X Y : Type) [Fintype X] [Fintype Y] :
    Fintype.card (Board h X Y) = Fintype.card X^(2*h) * Fintype.card Y^(2*h) := by
  simp [Board,Axis,mul_comm h]

theorem repeated_card [Nonempty X] [Nonempty Y] (hxy : Fintype.card X ≤ Fintype.card Y) :
    (repeated h X Y).card * Fintype.card X ^ h ≤
      Fintype.card (Board h X Y) * boardFee h := by
  let F := fun i => smallRange (Axis h) X i ×ˢ smallRange (Axis h) Y (min (2*h) (3*h-i))
  have size : Fintype.card (Axis h) = 2*h := by simp [Axis,mul_comm]
  have sub : repeated h X Y ⊆ (range (2*h+1)).biUnion F := by
    intro z hz
    have a := card_image_le (s := univ) (f := z.1)
    have b := card_image_le (s := univ) (f := z.2)
    rw [card_univ,size] at a b
    have c := repeated_size hz
    exact mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le a),mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,le_rfl⟩,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩⟩
  let x := Fintype.card X
  have bound (i) (hi : i ∈ range (2*h+1)) :
      (F i).card * x^h ≤ Fintype.card (Board h X Y) * (2*h+1)^(4*h) := by
    let j := min (2*h) (3*h-i)
    have hi' := mem_range.mp hi
    have hj : j ≤ 2*h := min_le_left _ _
    have hij : i + h ≤ 2*h + (2*h-j) := by unfold j; omega
    have ha := small_range_count (I := Axis h) (Z := X) i
    have hb := small_range_count (I := Axis h) (Z := Y) j
    rw [size] at ha hb
    rw [board_card]
    unfold F
    rw [card_product]
    exact label_bound (Nat.le_of_lt_succ hi') hj hij ha hb Fintype.card_pos hxy
  refine (Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)).trans ?_
  rw [sum_mul]
  refine (sum_le_sum bound).trans_eq ?_
  rw [sum_const,card_range,smul_eq_mul,boardFee,pow_succ]; ring

private theorem pair_sum {Z : Type} [Fintype Z] (f : Z → Z → ℝ) :
    (∑ x : Bool → Z, f (x false) (x true)) = ∑ x, ∑ y, f x y := by
  let e : (Bool → Z) ≃ Z × Z :=
    ⟨fun x => (x false,x true), fun p b => if b then p.2 else p.1,
      fun x => by funext b; cases b <;> rfl, fun p => rfl⟩
  rw [← Fintype.sum_prod_type' f]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

private theorem trace_eq (M : X → Y → ℝ) :
    trace4 M = ∑ u : Bool → X, ∑ v : Bool → Y, ∏ i : Bool, ∏ j : Bool, M (u i) (v j) := by
  simp only [trace4, gram, Fintype.sum_prod_type, Fintype.prod_bool]
  rw [pair_sum (fun x y => ∑ v : Bool → Y, M y (v true) * M y (v false) * (M x (v true) * M x (v false)))]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [pair_sum (fun a b => M y b * M y a * (M x b * M x a)), sq, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun b _ => by ring

private theorem flatten {Z : Type} [Fintype Z] (f : Fin h → (Bool → Z) → ℝ) :
    (∏ i, ∑ x, f i x) = ∑ u : Axis h → Z, ∏ i, f i (fun j => u (i,j)) := by
  rw [Fintype.prod_sum]
  exact (Fintype.sum_equiv (Equiv.curry (Fin h) Bool Z) _ _ fun _ => rfl).symm

theorem trace_power (M : X → Y → ℝ) (h : ℕ) :
    trace4 M ^ h = ∑ z : Board h X Y, ∏ i, M (entry z i).1 (entry z i).2 := by
  have e (r : ℝ) : r^h = ∏ _ : Fin h, r := by simp
  rw [trace_eq,e,Fintype.sum_prod_type]
  let F (u : Bool → X) (v : Bool → Y) := ∏ i, ∏ j, M (u i) (v j)
  rw [flatten (fun _ : Fin h => fun u => ∑ v, F u v)]
  apply sum_congr rfl
  intro u _
  rw [flatten (fun i : Fin h => F (fun r => u (i,r)))]
  apply sum_congr rfl
  intro v _
  rw [Fintype.prod_prod_type (α₁ := Axis h) (α₂ := Bool),
    Fintype.prod_prod_type (α₁ := Fin h) (α₂ := Bool)]
  rfl

theorem box_injective {A B : Finset (Fin m)} (hab : Disjoint A B) (z : Input m) :
    Function.Injective (fun p : Bits A × Bits B => box A B z p.1 p.2) := by
  intro p q he
  apply Prod.ext
  · funext i
    simpa [box,i.property] using congrFun he i.val
  · funext j
    simpa [box,j.property,disjoint_left.mp hab.symm j.property] using congrFun he j.val

theorem offset_injective {A B : Finset (Fin m)} (hab : Disjoint A B) (ht : 0 < t) :
    Function.Injective (fun p : Bits A × Bits B => t * (bitSum A p.1 + bitSum B p.2)) := by
  intro p q he
  let z : Input m := fun _ => false
  apply box_injective hab z
  apply (digits m).symm.injective
  apply Fin.ext
  apply Nat.add_left_cancel (n := 2^m)
  change value _ = value _
  rw [value_box hab,value_box hab,add_assoc,add_assoc,Nat.eq_of_mul_eq_mul_left ht he]
  ac_rfl

#print axioms trace_power
#print axioms repeated_card
end LeastPrimeBitBounds
