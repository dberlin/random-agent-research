module
public import Uniform

@[expose] public section
namespace Adjacent.Uniform
open Finset Filter Layout Protocol Product
open scoped Classical
noncomputable section

variable {b N t s d : ℕ} {X Y Ω : Type} [Fintype X] [Fintype Y] [Fintype Ω]

theorem generated_error (gen : X → Y) (bad : Y × Ω → Prop)
    (yes : ∀ z, bad z → ∃ x, gen x = z.1) :
    count bad ≤ count (fun z : X × Ω => bad (gen z.1,z.2)) := by
  let B := univ.filter fun z : X × Ω => bad (gen z.1,z.2)
  have sub : univ.filter bad ⊆ B.image (fun z => (gen z.1,z.2)) := by
    rintro ⟨y,u⟩ h
    have hy := (mem_filter.mp h).2
    obtain ⟨x,hx⟩ := yes _ hy
    change gen x = y at hx
    subst y
    exact mem_image.mpr ⟨(x,u),mem_filter.mpr ⟨mem_univ _,hy⟩,rfl⟩
  exact (card_le_card sub).trans card_image_le

theorem count_le {P Q : X → Prop} (h : ∀ u, P u → Q u) : count P ≤ count Q := by
  apply card_le_card
  exact fun _ hu => mem_filter.mpr ⟨mem_univ _,h _ (mem_filter.mp hu).2⟩

theorem count_compl (P : X → Prop) : count P + count (fun x => ¬P x) = Fintype.card X := by
  have h := (card_filter_add_card_filter_not (s := univ) P).trans card_univ
  unfold count
  convert h using 3
  congr 1

theorem count_pair (P : X × Y → Prop) :
    count P = ∑ x, count (fun y => P (x,y)) := by
  have h := Fintype.sum_prod_type fun z => if P z then 1 else (0 : ℕ)
  simp only [sum_boole,Nat.cast_id] at h
  exact h

theorem projected_error {f : Fin t → Fin N} (hf : Function.Injective f) (P : Word t × Ω → Prop)
    {L : ℕ} (h : count P * L ≤ Fintype.card (Word t × Ω)) :
    count (fun u : Word N × Ω => P (u.1 ∘ f,u.2)) * L ≤ Fintype.card (Word N × Ω) := by
  let sw := fun z : Word t × (Word N × Ω) =>
    (z.2.1 ∘ f, Function.extend f z.1 z.2.1,z.2.2)
  have invol : Function.Involutive sw := by
    rintro ⟨y,x,c⟩
    have e : Function.extend f y x ∘ f = y := funext (hf.extend_apply y x)
    have ex : Function.extend f (x ∘ f) (Function.extend f y x) = x := by
      funext i
      by_cases hi : ∃ j, f j = i
      · obtain ⟨j,rfl⟩ := hi
        exact hf.extend_apply _ _ j
      rw [Function.extend_apply' _ _ _ hi,Function.extend_apply' _ _ _ hi]
    simp only [sw,e,ex]
  let Q := fun z : Word t × (Word N × Ω) => P (z.1,z.2.2)
  let B := fun u : Word N × Ω => P (u.1 ∘ f,u.2)
  have eq := count_equiv (Function.Involutive.toPerm _ invol) Q
  change count (fun z : Word t × (Word N × Ω) => B z.2) = count Q at eq
  have lhs : count (fun z : Word t × (Word N × Ω) => B z.2) = Fintype.card (Word t)*count B := by
    rw [count_pair,sum_const_nat (m := count B) (fun _ _ => rfl),card_univ]
  have rhs : count Q = Fintype.card (Word N)*count P := by
    rw [count_pair,count_pair P,mul_sum]
    apply sum_congr rfl
    intro y _
    rw [count_pair,sum_const_nat (m := count (fun u => P (y,u))) (fun _ _ => rfl),card_univ]
  rw [lhs,rhs] at eq
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := Word t))
  change Fintype.card (Word t)*(count B * L) ≤ _
  rw [← Nat.mul_assoc,eq,Nat.mul_assoc]
  apply le_trans (Nat.mul_le_mul_left _ h)
  rw [Fintype.card_prod,Fintype.card_prod,Nat.mul_left_comm]

theorem lift_frequency (kind : Frequency) (hb : 0 < b) {P : ℕ → Prop}
    (good : kind.lengths P) : kind.lengths (fun N => P (index b N)) := by
  cases kind with
  | eventual =>
    obtain ⟨s,hs⟩ := eventually_atTop.mp good
    exact eventually_atTop.mpr ⟨base b s,fun _ h => hs _ (le_index hb h)⟩
  | infinitelyOften =>
    apply frequently_atTop.mpr
    intro n
    obtain ⟨s,hs,h⟩ := frequently_atTop.mp good n
    have hn : s ≤ base b s := (Nat.le_self_pow hb.ne' s).trans
      ((ge_groups s (s^b)).trans (Nat.le_add_left ..))
    exact ⟨base b s,hs.trans hn,by rw [index_base hb]; exact h⟩

abbrev Finder (coins : ℕ → ℕ) := ∀ s, Fin 2 → Query s → Word (coins s) → Witness s
abbrev physicalCoins (b : ℕ) (coins : ℕ → ℕ) := fun N => coins (index b N)

variable {coins : ℕ → ℕ} (R : Verifiers)

def error (F : Finder coins) (s : ℕ) (d : Fin 2) (u : Query s × Word (coins s)) :=
  (∃ w, R s d u.1 w) ∧ ¬R s d u.1 (F s d u.1 u.2)

def needed (d : ℕ) (tag : Fin 2) := tag = 1 ∨ d = 0

def accurate (F : Finder coins) (d s : ℕ) :=
  ∀ tag, needed d tag → count (error R F s tag) * (4*s^6) ≤ Fintype.card (Query s × Word (coins s))

/-- The same random tape may be used for every invocation: union bounds
only need the correct marginal at each slot. No search calls at K+1. -/
def compose (F : Finder coins) (b d : ℕ) : Solver b (physicalCoins b coins) := fun N u =>
  if h : Active b N then
    let slot := fun tag j => F _ tag (get (position h tag) u.1 j) u.2
    (if d = 0 then slot 0 else fun _ _ => false,slot 1)
  else (fun _ _ => false,fun _ _ => false)

theorem compose_success (F : Finder coins) (h : Active b N) (hN : 2 ≤ N)
    (ok : accurate R F d (index b N)) :
    NotSmall N 1 (BatchWin (source R 0) (source R 1) d (compose F b d) N) := by
  let s := index b N
  let X := Samples (physicalCoins b coins) N
  let J := Fin 2 × Fin (s^6)
  let W := BatchWin (source R 0) (source R 1) d (compose F b d) N
  let B := fun i : J => fun u : X =>
    needed d i.1 ∧ error R F s i.1 (get (position h i.1) u.1 i.2,u.2)
  have cover : ∀ u, ¬W u → ∃ i, B i u := by
    intro u
    contrapose!
    intro no _
    have hit : ∀ tag, needed d tag → Solves
        (source R tag s _ (splitBits (placement h) u.1).data)
        (fun j => F s tag (get (position h tag) u.1 j) u.2) := by
      intro tag ht j w hw
      rw [source_iff R h tag] at hw ⊢
      exact not_not.mp fun hn => no (tag,j) ⟨ht,⟨w,hw⟩,hn⟩
    simp only [compose,dite_eq_left h]
    refine ⟨fun hd => ?_,hit 1 (Or.inl rfl)⟩
    rw [ite_eq_left hd]
    exact hit 0 (Or.inr hd)
  have each : ∀ i, count (B i)*(4*s^6) ≤ Fintype.card X := by
    rintro ⟨tag,j⟩
    by_cases ht : needed d tag
    · let f := fun k => position h tag (j,k)
      have hf : Function.Injective f :=
        fun _ _ e => congrArg Prod.snd (position_inj h tag e)
      apply le_trans _ (projected_error hf (error R F s tag) (ok tag ht))
      apply Nat.mul_le_mul_right
      exact count_le fun _ hu => hu.2
    simp [B,ht,count]
  have loss := cover_count (fun u => ¬W u) B cover _ each
  let w := count W
  let z := count (fun u => ¬W u)
  have total : w+z = Fintype.card X := count_compl W
  have eq : Fintype.card J = 2*s^6 := by simp [J,Fintype.card_prod]
  have hs : 0 < s := (show 0 < 2000 by decide).trans_le (shape h).1
  rw [eq] at loss
  have twice : z*2 ≤ Fintype.card X := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2*s^6)
    exact le_trans (le_of_eq (show 2*s^6*(z*2) = z*(4*s^6) by ring)) loss
  unfold NotSmall
  rw [pow_one]
  exact (show Fintype.card X ≤ 2*w by omega).trans (Nat.mul_le_mul_right _ hN)

theorem questions_to_selector (kind : Frequency) (hb : 0 < b) (d : ℕ) (F : Finder coins)
    (good : kind.lengths (accurate R F d)) :
    Noticeable kind (CertWin (source R 0) (source R 1) b d
      (Protocol.write (source R 0) (source R 1) d (compose F b d))) := by
  apply batch_to_selector
  refine ⟨1,Frequency.transfer (lift_frequency kind hb good) ?_⟩
  filter_upwards [eventually_ge_atTop (base b 2000),eventually_ge_atTop 2] with N hn hN
  exact compose_success R F ⟨hb,hn⟩ hN

#print axioms questions_to_selector
#print axioms generated_error
end
end Adjacent.Uniform
