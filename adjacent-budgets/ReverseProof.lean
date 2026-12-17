module
public import Reverse

@[expose] public section
namespace Adjacent.Reverse
open Finset Filter Layout Protocol Adjacent.Uniform Hash Machine Portfolio Decision Adjacent.Runtime Buckets
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 512
variable {s n k e : ℕ} {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

def errorAt (A : Heuristic e) (n k : ℕ) (z : Word n × Word (clock e (n+k))) :=
  ¬(A n k z.1 z.2 = true ↔ language n z.1)

def wrong (A : Heuristic e) (tag : Fin 2) (z : Query s × Draw e s) :=
  ∃ (i : Levels s) (j : Fin (2*s)), ¬(propose A tag z.1 z.2 i j = true ↔
    asks (Compute.policy s tag z.1) z.2.1 i j)

theorem lift_bad (P : X → Prop) (Q : Y → Prop) (forget : Y → X)
    (h : ∀ x, P x → ∃ y, Q y ∧ forget y = x) : count P ≤ count Q := by
  unfold count
  apply le_trans _ (card_image_le (f := forget))
  apply card_le_card
  intro x hx
  obtain ⟨y,hy,e⟩ := h x (mem_filter.mp hx).2
  exact mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,hy⟩,e⟩

theorem project_failure (A : Heuristic e) (tag : Fin 2) (s : ℕ) :
    count (wrong (s := s) A tag) ≤ count (errorAt A (length s) (tolerance s)) := by
  apply lift_bad _ _ (fun z => ((pack s z.1).1,(pack s z.1).2.1,z.2))
  rintro ⟨q,r,t⟩ ⟨i,j,h⟩
  refine ⟨(query s tag q r i j,t),?_,?_⟩
  · intro ok
    exact h (ok.trans (meaning tag q r i j))
  simp only [query,Equiv.apply_symm_apply]

theorem labels_bound (s : ℕ) :
    Fintype.card (Labels s) ≤ 2*(2*(height (2*s)+1))*(2*(2*s+1)) := by
  have j : Fintype.card (Label (2*s)) ≤ 2*(2*s+1) := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    by_cases h : 2*s = 0
    · simp [h]
    exact (clog_bound (Nat.pos_of_ne_zero h)).trans (by omega)
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (FiniteMaps.label_size _) j)

theorem error_bound {A : Heuristic e} (tag : Fin 2)
    (h : tolerance s * count (errorAt A (length s) (tolerance s)) ≤
      Fintype.card (Word (length s) × Word (bits e s))) :
    (tries s * (tries s * 8))*count (wrong (s := s) A tag) ≤ Fintype.card (Query s × Draw e s) := by
  let B := 2*(2*(height (2*s)+1))*(2*(2*s+1))
  have bp : 0 < B := by unfold B; positivity
  apply Nat.le_of_mul_le_mul_left _ bp
  have scale : B*(tries s*(tries s*8)) = tolerance s := by unfold B tolerance tries; ring
  rw [← Nat.mul_assoc,scale]
  apply (Nat.mul_le_mul_left _ (project_failure A tag s)).trans
  apply h.trans
  rw [Fintype.card_prod,Fintype.card_congr (pack s),Fintype.card_prod,
    Fintype.card_prod (α := Raw (2*s)),Fintype.card_prod (α := Query s),
    Fintype.card_prod (α := Raw (2*s))]
  apply le_trans _ (Nat.mul_le_mul_right _ (labels_bound s))
  exact le_of_eq (by ring)

theorem repeated [Nonempty Y] (H : Y → Prop) (F : (Fin (k*8) → Y) → Prop)
    (mass : Fintype.card Y ≤ 8 * count H) (miss : ∀ z, F z → ∀ j, ¬H (z j)) :
    k*count F ≤ Fintype.card (Fin (k*8) → Y) := by
  let B := univ.filter H
  let G := univ.filter F
  let send : ↥G → Fin (k*8) → ↥(Bᶜ : Finset Y) := fun z i =>
    ⟨z.val i,mem_compl.mpr (fun h => miss _ (mem_filter.mp z.property).2 i (mem_filter.mp h).2)⟩
  have inj : Function.Injective send := fun _ _ e =>
    Subtype.ext (funext fun i => congrArg Subtype.val (congrFun e i))
  have bound := Fintype.card_le_of_injective send inj
  rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_coe,card_compl,Fintype.card_fin] at bound
  rw [Fintype.card_fun,Fintype.card_fin]
  exact (Nat.mul_le_mul Nat.lt_two_pow_self.le bound).trans
    (Product.amplify (card_le_univ B) mass Fintype.card_pos)

theorem marginal_repeat (B : X × Y → Prop) (j : Fin n) :
    count (fun z : X × (Fin n → Y) => B (z.1,z.2 j)) * Fintype.card Y ≤
      count B * Fintype.card (Fin n → Y) := by
  let T := Fin n → Y
  let E := fun z : (X × T) × Y => ((z.1.1,z.1.2 j),Function.update z.1.2 j z.2)
  have inv : Function.Injective E := by
    rintro ⟨⟨x,u⟩,a⟩ ⟨⟨y,v⟩,b⟩ eq
    simp only [E,Prod.mk.injEq] at eq
    obtain ⟨⟨rfl,e⟩,h⟩ := eq
    have ab : a = b := by simpa using congrFun h j
    have uv : u = v := by
      funext i
      by_cases k : i = j
      · exact k.symm ▸ e
      simpa [Function.update_of_ne k] using congrFun h i
    rw [ab,uv]
  rw [← on_first (Y := Y),← on_first (Y := T) B]
  apply card_le_card_of_injOn E
  · exact fun z hz => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩
  exact inv.injOn

theorem union_repeat [Nonempty Y] (B : X × Y → Prop) (n k : ℕ)
    (h : k*n*count B ≤ Fintype.card (X × Y)) :
    k * count (fun z : X × (Fin n → Y) => ∃ j, B (z.1,z.2 j)) ≤
      Fintype.card (X × (Fin n → Y)) := by
  let T := Fin n → Y
  let Q := fun j (z : X × T) => B (z.1,z.2 j)
  have le := weighted_cover (fun z => ∃ j, Q j z) Q (fun _ hz => hz) _ _ (marginal_repeat B)
  rw [Fintype.card_fin] at le
  rw [Fintype.card_prod] at h ⊢
  apply Nat.le_of_mul_le_mul_right _ (show 0 < Fintype.card Y from Fintype.card_pos)
  rw [Nat.mul_assoc]
  apply (Nat.mul_le_mul_left _ le).trans
  rw [← Nat.mul_assoc,← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right _ h).trans (le_of_eq (by ring))

abbrev Trials (e s : ℕ) := Fin (tries s*8) → Draw e s

def solved (A : Heuristic e) (tag : Fin 2) (q : Query s) (z : Draw e s) :=
  Buckets.wins (Compute.policy s tag q) z.1 (propose A tag q z)

theorem mass (A : Heuristic e) (tag : Fin 2) (q : Query s) (yes : ∃ w, Compute.policy s tag q w) :
    Fintype.card (Draw e s) ≤ 8*count (solved A tag q) := by
  have each (t : Word (bits e s)) := decision_reconstruction (Compute.policy s tag q)
    yes (fun r => propose A tag q (r,t))
  let E := Equiv.prodComm (Word (bits e s)) (Raw (2*s))
  rw [← Fintype.card_congr E,Fintype.card_prod]
  have row := sum_le_sum (s := univ) fun t _ => each t
  rw [sum_const_nat (m := Fintype.card (Raw (2*s))) (fun _ _ => rfl),card_univ,← mul_sum] at row
  apply row.trans
  apply Nat.mul_le_mul_left
  apply le_trans _ (change_tape E (P := fun z => solved A tag q (E z)) (Q := solved A tag q)
    (fun _ h => h))
  rw [count_pair]
  exact le_rfl

variable (A : Heuristic e) (tag : Fin 2)

def unlucky (z : Query s × Trials e s) :=
  (∃ w, Compute.policy s tag z.1 w) ∧ ∀ i, ¬solved A tag z.1 (z.2 i)

theorem unlucky_bound (s : ℕ) : tries s * count (unlucky (s := s) A tag) ≤
    Fintype.card (Query s × Trials e s) := by
  rw [count_pair,mul_sum,Fintype.card_prod]
  have row (q : Query s) : tries s * count (fun r : Trials e s => unlucky A tag (q,r)) ≤
      Fintype.card (Trials e s) := by
    by_cases yes : ∃ w, Compute.policy s tag q w
    · exact repeated (solved A tag q) _ (mass A tag q yes) (fun _ h => h.2)
    simp [unlucky,count,yes]
  exact (sum_le_sum (s := univ) fun q _ => row q).trans (by simp)

theorem pick_valid {W : Type} [Inhabited W] (P : Fin k → Prop) [DecidablePred P]
    (f : Fin k → W) (R : W → Prop) (h : ∃ i, P i) (ok : ∀ i, P i → R (f i)) :
    R (Scan.pick P f) := by
  have t : (univ.filter P).Nonempty := by simpa [Finset.Nonempty] using h
  rw [Scan.pick,dite_eq_left t]
  exact ok _ (mem_filter.mp (min'_mem _ t)).2

theorem nested_pick {W : Type} [Inhabited W] (R : W → Prop) (f : Fin n → Fin k → W)
    (H : Fin n → Prop) [DecidablePred H] [DecidablePred R]
    (h : ∃ i, H i) (ok : ∀ i, H i → ∃ j, R (f i j)) :
    R (Scan.pick H (fun i => Scan.pick (fun j => R (f i j)) (f i))) :=
  pick_valid H _ R h fun i hi => pick_valid _ _ R (ok i hi) (fun _ hj => hj)

theorem good (q : Query s) (u : Word (coins e s)) (h : ∃ i, hit A tag q (draws e s u i)) :
    Compute.policy s tag q (finder e A s tag q u) := by
  let := Compute.verify s tag q
  let := fun i => (show Decidable (hit A tag q (draws e s u i)) from by unfold hit; infer_instance)
  exact nested_pick (Compute.policy s tag q) (fun i => propose A tag q (draws e s u i))
    (fun i => hit A tag q (draws e s u i)) h (fun _ hi => hi)

theorem search_error (s : ℕ) (h : tolerance s * count (errorAt A (length s) (tolerance s)) ≤
    Fintype.card (Word (length s) × Word (bits e s))) :
    count (error Compute.policy (finder e A) s tag) * (4*s^6) ≤
      Fintype.card (Query s × Word (coins e s)) := by
  let E := (Equiv.refl (Query s)).prodCongr (draws e s)
  let bad := fun z : Query s × Trials e s => ∃ i, wrong A tag (z.1,z.2 i)
  have left : count (error Compute.policy (finder e A) s tag) ≤
      count (fun z => unlucky A tag z ∨ bad z) := by
    apply change_tape E
    rintro ⟨q,u⟩ ⟨yes,fail⟩
    by_cases b : bad (q,draws e s u)
    · exact Or.inr b
    refine Or.inl ⟨yes,fun i hh => ?_⟩
    rcases hh with hit|err
    · exact fail (good A tag q u ⟨i,hit⟩)
    exact b ⟨i,err⟩
  have sum := left.trans (count_cover _ (unlucky A tag) bad (fun _ e => e))
  have both := Nat.add_le_add (unlucky_bound A tag s)
    (union_repeat (wrong A tag) (tries s*8) (tries s) (error_bound tag h))
  rw [← Nat.mul_add] at both
  have loss := (Nat.mul_le_mul_left _ sum).trans both
  rw [Fintype.card_congr E]
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  rw [← two_mul] at loss
  rw [Nat.mul_left_comm,← Nat.mul_assoc 2 4,show 2*4=8 by decide,Nat.mul_comm _ (8*s^6)]
  exact loss

theorem accurate (h : ∀ n k, k*count (errorAt A n k) ≤
    Fintype.card (Word n × Word (clock e (n+k)))) (s : ℕ) :
    Uniform.accurate Compute.policy (finder e A) 0 s :=
  fun tag _ => search_error A tag s (h _ _)

/-- Nonadaptive decision queries reuse one tape within a hash trial.
Each distinct trial has its own full independent tape. The packed word is
materialized once per bit. We allow both full passes over all levels, even
when a successful hash level has already been found. -/
def workCap (e s : ℕ) :=
  let input := length s
  let queries := 2*s*(64*(input+1)+bits e s+tolerance s+1)
  let test := verifyCap s + 2*s + 1
  let per := ((height (2*s)+1)+1)*(queries+test+1)
  coins e s + 2*(tries s*8+1)*per + queries + test

local infixl:65 " ⊕ₚ " => poly_add
local infixl:70 " ⊗ₚ " => poly_mul

theorem poly_raw : PolyLength (fun s => rawBits (2*s)) := by
  have d := poly_const 2 ⊗ₚ poly_id
  exact d ⊗ₚ poly_height d ⊕ₚ d ⊗ₚ poly_height d ⊕ₚ poly_height d

theorem poly_length : PolyLength length := by
  have d := poly_const 2 ⊗ₚ poly_id
  exact poly_header poly_id ⊕ₚ (poly_raw ⊕ₚ (poly_const 1 ⊕ₚ
    (poly_clog (poly_height d ⊕ₚ poly_const 1) ⊕ₚ poly_clog d)))

theorem poly_tries : PolyLength tries := poly_const 8 ⊗ₚ poly_pow 6 poly_id

theorem poly_tolerance : PolyLength tolerance := by
  have t := poly_const 2
  have one := poly_const 1
  have d := t ⊗ₚ poly_id
  exact poly_tries ⊗ₚ (poly_tries ⊗ₚ poly_const 8) ⊗ₚ
    (t ⊗ₚ (t ⊗ₚ (poly_height d ⊕ₚ one)) ⊗ₚ (t ⊗ₚ (d ⊕ₚ one)))

theorem poly_bits (e : ℕ) : PolyLength (bits e) :=
  poly_pow e (poly_length ⊕ₚ poly_tolerance ⊕ₚ poly_const 2)

theorem poly_coins (e : ℕ) : PolyLength (coins e) :=
  poly_tries ⊗ₚ poly_const 8 ⊗ₚ (poly_raw ⊕ₚ poly_bits e)

theorem poly_work (e : ℕ) : PolyLength (workCap e) := by
  have t := poly_const 2
  have one := poly_const 1
  have d := t ⊗ₚ poly_id
  have queries := d ⊗ₚ (poly_const 64 ⊗ₚ (poly_length ⊕ₚ one) ⊕ₚ poly_bits e ⊕ₚ
    poly_tolerance ⊕ₚ one)
  have test := policy_poly ⊕ₚ d ⊕ₚ one
  have per := (poly_height d ⊕ₚ one ⊕ₚ one) ⊗ₚ (queries ⊕ₚ test ⊕ₚ one)
  exact poly_coins e ⊕ₚ t ⊗ₚ (poly_tries ⊗ₚ poly_const 8 ⊕ₚ one) ⊗ₚ per ⊕ₚ queries ⊕ₚ test

#print axioms accurate
#print axioms poly_work
#print axioms search_error
end
end Adjacent.Reverse
