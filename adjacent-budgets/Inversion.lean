module
public import HashQueries

@[expose] public section
namespace Adjacent.Hash
open Finset Filter Layout Protocol Product Adjacent.Uniform
open scoped Classical
noncomputable section

theorem change_tape {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y)
    {P : X → Prop} {Q : Y → Prop} (h : ∀ x, P x → Q (e x)) : count P ≤ count Q := by
  apply card_le_card_of_injOn e
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _,h x (mem_filter.mp hx).2⟩
  exact e.injective.injOn

abbrev inputBits (s : ℕ) := s^9 * seedWidth s
abbrev outputBits (s : ℕ) := s^9 * header s
abbrev Inverter (coins : ℕ → ℕ) :=
  ∀ s, Word (outputBits s) → Word (coins s) → Word (inputBits s)

variable {coins : ℕ → ℕ} (sim : Simulator) (sat : Accept) (A : Inverter coins)

def productSuccess (s : ℕ) (u : Word (inputBits s) × Word (coins s)) :=
  productMap sim s (A s (productMap sim s u.1) u.2) = productMap sim s u.1

def answerProduct (s : ℕ) : Algorithm (Query s) (Seed s) (Word (coins s)) (s^9) :=
  fun y u => blocks _ _ (A s ((blocks _ _).symm y) u)

abbrev productTape (coins : ℕ → ℕ) (s : ℕ) := Tape (Seed s) (Word (coins s)) (s^9)

theorem inverse_all {s c : ℕ} (win : NotSmall s c (productSuccess sim A s)) :
    Fintype.card (productTape coins s) ≤
      s^c * count (allYes (generate sim s) (inverse sim s) (answerProduct A s)) := by
  let e : Word (inputBits s) × Word (coins s) ≃ productTape coins s :=
    (blocks (s^9) (seedWidth s)).prodCongr (Equiv.refl _)
  rw [← Fintype.card_congr e]
  apply (show _ ≤ _ from win).trans
  apply Nat.mul_le_mul_left
  apply change_tape e
  rintro ⟨z,u⟩ h j _
  have he := (blocks (s^9) (header s)).symm.injective
    (show (blocks (s^9) (header s)).symm
      (generate sim s ∘ blocks _ _ (A s (productMap sim s z) u)) =
      (blocks (s^9) (header s)).symm (generate sim s ∘ blocks _ _ z) from h)
  exact congrFun he j

abbrev attempts (s c : ℕ) := s^8 * (2*s^c*s^9)
def finderCoins (coins : ℕ → ℕ) (c s : ℕ) := attempts s c * (inputBits s + coins s)

def parseTape (s c : ℕ) : Word (finderCoins coins c s) ≃ (Fin (attempts s c) → productTape coins s) :=
  (blocks _ _).trans (Equiv.piCongrRight fun _ =>
    (split _ _).trans ((blocks _ _).prodCongr (Equiv.refl _)))

def findInverse (c : ℕ) : Finder (finderCoins coins c) :=
  fun s _ y u => pad (Product.search (generate sim s) (inverse sim s) (answerProduct A s) y
    (parseTape s c u))

theorem uniform_inverse_error {s c : ℕ} (hs : 3 ≤ s) (hg : 2*s^c < 2^s)
    (win : NotSmall s c (productSuccess sim A s)) :
    accurate (questions sim sat) (findInverse sim A c) 1 s := by
  intro tag ht
  have eq : tag = 1 := ht.resolve_right (by decide)
  subst tag
  let V := questions sim sat
  let F := findInverse sim A c
  let U := Word (finderCoins coins c s)
  let T := Fin (attempts s c) → productTape coins s
  let fail := Product.fails (T := attempts s c) (generate sim s) (inverse sim s) (answerProduct A s)
  let e : Seed s × U ≃ Seed s × T := (Equiv.refl _).prodCongr (parseTape s c)
  have bound : count (error V F s 1) ≤ count fail := by
    apply le_trans (generated_error (generate sim s) _ (by
      intro z hz
      exact (header_map sim sat z.1).mp hz.1))
    apply change_tape e
    rintro ⟨x,u⟩ hx
    refine ⟨⟨x,rfl⟩,fun h => hx.2 ?_⟩
    exact inverse_witness sim sat _ _ h
  have hq : s^9 = s*s^8 := by ring
  have hd : s^8 * count fail ≤ 2 * Fintype.card (Seed s × T) :=
    direct_product _ _ _ hq (Nat.one_le_pow _ _ (by omega)) hg (inverse_all sim A win)
  have size : Fintype.card (Seed s × T) ≤ Fintype.card (Query s × U) := by
    rw [← Fintype.card_congr e,Fintype.card_prod,Fintype.card_prod]
    exact Nat.mul_le_mul_right _ (generated_size s)
  have pow : 2*(4*s^6) ≤ s^8 := by
    calc
      _ = 8*s^6 := by ring
      _ ≤ s^2*s^6 := Nat.mul_le_mul_right _ (by nlinarith)
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  calc
    _ = (2*(4*s^6))*count (error V F s 1) := by
      change 2*(count (error V F s 1)*(4*s^6)) = _; ring
    _ ≤ s^8*count fail := Nat.mul_le_mul pow bound
    _ ≤ _ := hd.trans (Nat.mul_le_mul_left _ size)

def useInverse (b c : ℕ) : Selector (physicalCoins b (finderCoins coins c)) :=
  Protocol.write (source (questions sim sat) 0) (source (questions sim sat) 1) 1
    (compose (findInverse sim A c) b 1)

/-- A single inverter on the header-preserving product suffices; at sparse
lengths the map from s to physical lengths uses the base-length right inverse. -/
theorem inverter_to_selector (kind : Frequency) {b c : ℕ} (hb : 0 < b)
    (win : kind.lengths (fun s => NotSmall s c (productSuccess sim A s))) :
    Noticeable kind (CertWin (source (questions sim sat) 0) (source (questions sim sat) 1)
      b 1 (useInverse sim sat A b c)) := by
  apply questions_to_selector _ kind hb
  refine Frequency.transfer win ?_
  filter_upwards [beats_power (c+1),eventually_ge_atTop 3] with s hg hs
  have grow : 2*s^c < 2^s := by
    apply lt_of_lt_of_le _ hg
    apply Nat.mul_lt_mul_of_pos_left _ (by decide)
    exact lt_of_le_of_lt (Nat.pow_le_pow_left (by omega : s ≤ s+1) c)
      (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self c))
  exact uniform_inverse_error sim sat A hs grow

#print axioms uniform_inverse_error
#print axioms inverter_to_selector
end
end Adjacent.Hash
