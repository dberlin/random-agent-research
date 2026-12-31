module

public import CertifiedRawBank

@[expose] public section
namespace ThresholdCounting.Certified.Raw
open Finset ProductPanel Counted Families Records

private lemma combine {H X Y p a b : ℕ} (big : 2 ≤ X) (size : Y ≤ X^12)
    (pass : a ≤ (H+1)^2 * X^66) (work : b ≤ (H+1)^60 * Y^p) (large : 66 ≤ 12*p) :
    a+b ≤ (H+1)^60 * X^(12*p+1) := by
  have first := pass.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.succ_pos H) (by decide : 2 ≤ 60))
    (Nat.pow_le_pow_right (by omega) large))
  have second : b ≤ (H+1)^60 * X^(12*p) := by
    rw [pow_mul]
    exact work.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size p))
  rw [pow_succ X (12*p),← mul_assoc]
  exact (Nat.add_le_add first second).trans ((mul_two _).symm.le.trans (Nat.mul_le_mul_left _ big))

variable {I F : Type} {A : I → Type} [DecidableEq I] [∀ i, DecidableEq (A i)]
    [Fintype I] [∀ i, Fintype (A i)] [Fintype F] [DecidableEq F] [Nonempty F]
    {K : F → Type} [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    {J : ∀ i, K i → Type} [∀ i k, Fintype (J i k)] {d : ℕ} {ε : ℚ}
    (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (io : Order I)
    (ko : ∀ i, Order (K i)) (js : ∀ i k, Order (J i k)) (fo : Order F)
    (f : ∀ i k, J i k → RationalTable A d) (a : ∀ i, K i → ℚ) (he : 0 < ε)

def solveFamilies : Counted (List Packet) := do
  let tape ← bank letters io ko js fo f a
  Cache.computedFamilies ko fo (fun i k => (tape i k).2) w letters io js f a
    (fun i k => (tape i k).1) he

/-- Theorem 5 on literal rational tables. No externally certified
multiplier, score bound, prefix law or mean is used. The budget depends
on the maximum of the separate width products, not their product. -/
theorem answer_families (hw : ∀ i b, 0 ≤ w i b) (total : ∀ i, ∑ b, w i b = 1) :
    let H := Fintype.card F
    let m := listLength (patterns K) H ε
    let X := largest w letters io ko js f a ε + width f a + ⌈1/ε⌉₊
    let out := solveFamilies w letters io ko js fo f a he
    let xs := (Panel.run w letters io ko js fo f a (bankD f a) (bankU f a) he).val
    0 < m ∧ out.val.length = m ∧ out.val = xs.map (Records.word letters io) ∧
    (∀ x ∈ xs, 0 < wordMass w x) ∧ out.cost ≤ (H+1)^60 * X^(12*(374410*2^d+2)+1) ∧
    ∀ (i : F) (po : Order (K i → Bool)) (event : (K i → Bool) → Bool),
      let accept := event ∘ Families.answers f a i
      let r := askFamily letters io ko js fo f a i (truth (ko i) po event) out.val
      r.val = eventFrequency xs.get accept ∧ r.val ∈ Set.Icc (0 : ℚ) 1 ∧
      |r.val - eventMass w accept| ≤ ε ∧ out.cost + r.cost ≤ (H+1)^60 * X^(12*(374410*2^d+3)+1) := by
  intro H m X out xs
  have big := size_big w letters io ko js f a ε
  have le := family_size w letters io ko js f a ε
  have pass := bank_cost w letters io ko js fo f a ε
  have positive := Nat.one_le_two_pow (n:=d)
  obtain ⟨pos,len,enc,supp,build,reply⟩ := Cache.answer_families w letters io ko js fo f a
    (bankD f a) (bankU f a) he (fun i => clears (f i) (a i))
    (fun i => Automatic.ranges_valid (f i) (a i) (bankD f a i)) hw total
  unfold out solveFamilies
  rw [bind_val,bind_cost,bank_val]
  refine ⟨pos,len,enc,supp,combine big le pass build (by omega),?_⟩
  intro i po event accept r
  obtain ⟨v,b,acc,cost⟩ := reply i po event
  refine ⟨v,b,acc,?_⟩
  rw [Nat.add_assoc]
  exact combine big le pass cost (by omega)

end ThresholdCounting.Certified.Raw
