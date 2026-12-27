module

public import RankSpecialize
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
noncomputable section
namespace PartitionRank.Contract
open Classical Finset

variable {I X F K : Type*} [Field F] [Field K]

abbrev Slot (I : Type*) := Option (Option I)

def put (a b : X) (x : I → X) : Slot I → X
  | none => a
  | some none => b
  | some (some i) => x i

variable [Fintype I]

def side (S : Set (Slot I)) := univ.filter fun i => some (some i) ∈ S

theorem mem_side (S : Set (Slot I)) (i : I) : i ∈ side S ↔ some (some i) ∈ S := by
  simp [side]

private def mix (S : Set (Slot I)) (x y : I → X) (i : I) :=
  if some (some i) ∈ S then x i else y i

private def perm (S : Set (Slot I)) : ((I → X) × (I → X)) ≃ ((I → X) × (I → X)) :=
  let f := fun z : (I → X) × (I → X) => (mix S z.1 z.2,mix S z.2 z.1)
  have h : Function.Involutive f := by
    rintro ⟨x,y⟩
    apply Prod.ext <;> funext i <;> by_cases hi : some (some i) ∈ S <;> simp [f,mix,hi]
  ⟨f,f,h,h⟩

/-- Only one copy of each monomial is taken, even in small characteristic.
Slots not belonging to the cut are pinned to `o`, never summed freely. -/
def coeff (o : X) (S : Set (Slot I)) (f : (Slot I → X) → F) (a b : X) (x : I → X) : F :=
  if ∀ i, some (some i) ∉ S → x i = o then f (put a b x) else 0

variable [Fintype X]

def piece (φ : F →+* K) (z : I → X → K) (o : X) (S : Set (Slot I))
    (f : (Slot I → X) → F) (a b : X) : K :=
  ∑ x, φ (coeff o S f a b x) * ∏ i ∈ side S, z i (x i)

def matrix (φ : F →+* K) (z : I → X → K) (T : (Slot I → X) → F) (a b : X) : K :=
  ∑ x : I → X, φ (T (put a b x)) * ∏ i, z i (x i)

variable {S : Set (Slot I)} {f g : (Slot I → X) → F}

omit [Fintype X] in
private theorem mix_coeff (o a b : X) (hf : On S f) (hg : On Sᶜ g) (x y : I → X) :
    coeff o S f a b (mix S x y) * coeff o Sᶜ g a b (mix S y x) =
      if y = fun _ => o then f (put a b x) * g (put a b x) else 0 := by
  have h1 : f (put a b (mix S x y)) = f (put a b x) := by
    apply hf
    rintro (_|_|i) hi
    · rfl
    · rfl
    · simp [put,mix,hi]
  have h2 : g (put a b (mix S y x)) = g (put a b x) := by
    apply hg
    rintro (_|_|i) hi
    · rfl
    · rfl
    · simp [put,mix,show some (some i) ∉ S from hi]
  by_cases e : y = fun _ => o
  · have ha (i : I) (hi : some (some i) ∉ S) : mix S x y i = o := by simp [mix,hi,e]
    have hb (i : I) (hi : some (some i) ∉ Sᶜ) : mix S y x i = o := by
      simp [mix,show some (some i) ∈ S from not_not.mp hi,e]
    unfold coeff
    rw [ite_eq_left ha,ite_eq_left hb,h1,h2,ite_eq_left e]
  · rw [ite_eq_right e]
    unfold coeff
    split
    next ha =>
      split
      next hb =>
        exfalso
        apply e
        funext i
        by_cases hi : some (some i) ∈ S
        · simpa [mix,hi] using hb i (fun h => h hi)
        · simpa [mix,hi] using ha i hi
      next => exact mul_zero _
    next => exact zero_mul _

/-- Contracting a single cut factors exactly into the two smaller forms. -/
theorem factor (φ : F →+* K) (z : I → X → K) (o : X) (hf : On S f) (hg : On Sᶜ g)
    (a b : X) : matrix φ z (fun x => f x * g x) a b =
      piece φ z o S f a b * piece φ z o Sᶜ g a b := by
  let H (w : (I → X) × (I → X)) :=
    (φ (coeff o S f a b w.1) * ∏ i ∈ side S, z i (w.1 i)) *
    (φ (coeff o Sᶜ g a b w.2) * ∏ i ∈ side Sᶜ, z i (w.2 i))
  have eq (x y : I → X) : H (perm S (x,y)) =
      if y = fun _ => o then φ (f (put a b x) * g (put a b x)) * ∏ i, z i (x i) else 0 := by
    have h1 : (∏ i ∈ side S, z i (mix S x y i)) = ∏ i ∈ side S, z i (x i) := by
      apply prod_congr rfl
      intro i hi; simp [mix,(mem_side _ _).mp hi]
    have h2 : (∏ i ∈ side Sᶜ, z i (mix S y x i)) = ∏ i ∈ side Sᶜ, z i (x i) := by
      apply prod_congr rfl
      intro i hi; simp [mix,show some (some i) ∉ S from (mem_side _ _).mp hi]
    have hc : side Sᶜ = (side S)ᶜ := by ext; simp [mem_side]
    simp only [H,perm,Equiv.coe_fn_mk,h1,h2]
    rw [mul_mul_mul_comm,← map_mul,mix_coeff _ _ _ hf hg,hc,prod_mul_prod_compl]
    split <;> simp
  have sumH : piece φ z o S f a b * piece φ z o Sᶜ g a b = ∑ w, H w := by
    rw [Fintype.sum_prod_type]
    simp only [piece,H,sum_mul_sum]
  rw [sumH,← Equiv.sum_comp (perm S) H,Fintype.sum_prod_type]
  simp [eq,matrix]

private theorem piece_eq (φ : F →+* K) (z : I → X → K) (o : X) (hf : On S f)
    {a b c d : X} (ha : none ∈ S → a = c) (hb : some none ∈ S → b = d) :
    piece φ z o S f a b = piece φ z o S f c d := by
  apply sum_congr rfl
  intro x _
  have he : f (put a b x) = f (put c d x) := by
    apply hf
    rintro (_|_|i) hi
    · exact ha hi
    · exact hb hi
    · rfl
  simp only [coeff,he]

private theorem side_nonempty (hs : S.Nonempty) (ha : none ∉ S) (hb : some none ∉ S) :
    (side S).Nonempty := by
  obtain ⟨i,hi⟩ := hs
  cases i with
  | none => exact (ha hi).elim
  | some i =>
    cases i with
    | none => exact (hb hi).elim
    | some i => exact ⟨i,(mem_side _ _).mpr hi⟩

/-- Terms for which the endpoints are together are killed by the factor
opposite both of them. Separated terms each give a genuine outer product. -/
private theorem one (φ : F →+* K) (z : I → X → K) (o : X) (hf : On S f) (hg : On Sᶜ g)
    (left : none ∉ S → some none ∉ S → piece φ z o S f o o = 0)
    (right : none ∈ S → some none ∈ S → piece φ z o Sᶜ g o o = 0) :
    Outer (matrix φ z (fun x => f x * g x)) 1 := by
  have eq : matrix φ z (fun x => f x * g x) =
      fun a b => piece φ z o S f a b * piece φ z o Sᶜ g a b := by
    funext a b; exact factor φ z o hf hg a b
  rw [eq]
  by_cases ha : none ∈ S <;> by_cases hb : some none ∈ S
  · convert (Outer.zero (X := X) (Y := X) (F := K)).mono (Nat.zero_le 1) using 1
    funext a b
    rw [piece_eq φ z o hg (c := o) (d := o) (fun h => (h ha).elim) (fun h => (h hb).elim),
      right ha hb,mul_zero]
    rfl
  · convert Outer.term (fun a => piece φ z o S f a o) (fun b => piece φ z o Sᶜ g o b) using 1
    funext a b
    rw [piece_eq φ z o hf (c := a) (d := o) (fun _ => rfl) (fun h => (hb h).elim),
      piece_eq φ z o hg (c := o) (d := b) (fun h => (h ha).elim) (fun _ => rfl)]
  · convert Outer.term (fun a => piece φ z o Sᶜ g a o) (fun b => piece φ z o S f o b) using 1
    funext a b
    rw [piece_eq φ z o hf (c := o) (d := b) (fun h => (ha h).elim) (fun _ => rfl),
      piece_eq φ z o hg (c := a) (d := o) (fun _ => rfl) (fun h => (h hb).elim),mul_comm]
  · convert (Outer.zero (X := X) (Y := X) (F := K)).mono (Nat.zero_le 1) using 1
    funext a b
    rw [piece_eq φ z o hf (c := o) (d := o) (fun h => (ha h).elim) (fun h => (hb h).elim),
      left ha hb,zero_mul]
    rfl

/-- A presentation yields at most its length many nonempty multilinear
equations, fixed over the original field and valid for all scalar extensions. -/
theorem equations (o : X) {T : (Slot I → X) → F} {n : ℕ} (h : Cost T n) :
    ∃ (J : Type) (_ : Fintype J) (s : J → Finset I) (a : J → (I → X) → F),
      Fintype.card J ≤ n ∧ (∀ j, (s j).Nonempty) ∧
      ∀ (K : Type*) [Field K] (φ : F →+* K) (z : I → X → K),
        (∀ j, ∑ y, φ (a j y) * ∏ i ∈ s j, z i (y i) = 0) → Outer (matrix φ z T) n := by
  obtain ⟨L,instL,S,A,B,hL,hS,eq⟩ := h.products
  let J := {l : L // (none ∈ S l ↔ some none ∈ S l)}
  let H (l : J) := if none ∈ S l.val then (S l.val)ᶜ else S l.val
  let C (l : J) := if none ∈ S l.val then B l.val else A l.val
  refine ⟨J,inferInstance,fun j => side (H j),fun j => coeff o (H j) (C j) o o,
    (Fintype.card_le_of_injective (Subtype.val : J → L) Subtype.val_injective).trans hL,?_,?_⟩
  · intro j
    obtain ⟨hl,hr,_⟩ := hS j.val
    change (side (H j)).Nonempty
    unfold H
    split
    next ha => exact side_nonempty hr (fun h => h ha) (fun h => h (j.property.mp ha))
    next ha => exact side_nonempty hl ha (fun h => ha (j.property.mpr h))
  · intro K _ φ z sol
    let M (l : L) := matrix φ z (fun x => A l x * B l x)
    have term (l : L) : Outer (M l) 1 := by
      obtain ⟨_,_,hf,hg⟩ := hS l
      apply one φ z o hf hg
      · intro ha hb
        let j : J := ⟨l,iff_of_false ha hb⟩
        have e := sol j
        simpa only [j,H,C,ha,↓reduceIte,piece] using e
      · intro ha hb
        let j : J := ⟨l,iff_of_true ha hb⟩
        have e := sol j
        simpa only [j,H,C,ha,↓reduceIte,piece] using e
    have sumM (s : Finset L) : Outer (fun a b => ∑ l ∈ s, M l a b) s.card := by
      induction s using Finset.induction_on with
      | empty => simp only [sum_empty,card_empty]; exact Outer.zero
      | @insert l s hl ih =>
        simp only [sum_insert hl,card_insert_of_notMem hl,Nat.add_comm s.card]
        exact (term l).add ih
    have he : matrix φ z T = fun a b => ∑ l, M l a b := by
      funext a b
      simp only [matrix,M,eq,map_sum,sum_mul]
      rw [sum_comm]
    rw [he]
    exact (sumM univ).mono (by simpa using hL)

end PartitionRank.Contract
end
