module

public import Mathlib

@[expose] public section
noncomputable section
open Finset
namespace NOF

/-- A finite public random tape. The probabilities need not be rational. -/
structure Law (I : Type) [Fintype I] where
  p : I → ℝ
  pos : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1

variable {I J Y X A : Type} {k c : ℕ}
namespace Law
variable [Fintype I] [Fintype J]

def E (d : Law I) (f : I → ℝ) := ∑ i, d.p i * f i

def point : Law Unit := ⟨fun _ => 1, by simp, by simp⟩

def uniform (I : Type) [Fintype I] [Nonempty I] : Law I :=
  ⟨fun _ => (Fintype.card I : ℝ)⁻¹, fun _ => by positivity,
    by simp [Fintype.card_ne_zero]⟩

def prod (d : Law I) (e : Law J) : Law (I × J) :=
  ⟨fun z => d.p z.1 * e.p z.2, fun _ => mul_nonneg (d.pos _) (e.pos _), by
    rw [Fintype.sum_prod_type]; simp only [← mul_sum, e.total, mul_one, d.total]⟩

theorem E_prod (d : Law I) (e : Law J) (f : I × J → ℝ) :
    (d.prod e).E f = d.E fun i => e.E fun j => f (i,j) := by
  simp only [E, prod, Fintype.sum_prod_type, mul_sum, mul_assoc]

theorem mono (d : Law I) {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : d.E f ≤ d.E g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (d.pos i)

@[simp] theorem const (d : Law I) (a : ℝ) : d.E (fun _ => a) = a := by
  rw [E, ← sum_mul, d.total, one_mul]

theorem upper (d : Law I) {f : I → ℝ} {a : ℝ} (h : ∀ i, f i ≤ a) : d.E f ≤ a :=
  (d.mono (g := fun _ => a) h).trans_eq (d.const a)

theorem add (d : Law I) (f g : I → ℝ) :
    d.E (fun i => f i + g i) = d.E f + d.E g := by simp [E, mul_add, sum_add_distrib]

theorem sub (d : Law I) (f g : I → ℝ) :
    d.E (fun i => f i - g i) = d.E f - d.E g := by simp [E, mul_sub, sum_sub_distrib]

theorem scale (d : Law I) (a : ℝ) (f : I → ℝ) :
    d.E (fun i => a * f i) = a * d.E f := by
  simp only [E, mul_sum, mul_left_comm]

theorem sumE (d : Law I) (f : I → J → ℝ) :
    d.E (fun i => ∑ j, f i j) = ∑ j, d.E fun i => f i j := by
  simp only [E, mul_sum]; rw [sum_comm]

theorem commute (d : Law I) (e : Law J) (f : I → J → ℝ) :
    d.E (fun i => e.E (f i)) = e.E fun j => d.E fun i => f i j := by
  simp only [E, mul_sum]; rw [sum_comm]; simp only [mul_left_comm]
end Law

/-- A partial Boolean function, totalized arbitrarily off its domain. -/
structure Task (Y X : Type) where
  dom : Y → X → Bool
  bit : Y → X → Bool

def ind (b : Bool) : ℝ := if b then 1 else 0

theorem ind_nonneg (b : Bool) : 0 ≤ ind b := by cases b <;> norm_num [ind]
theorem ind_le (b : Bool) : ind b ≤ 1 := by cases b <;> norm_num [ind]
theorem ind_and (a b : Bool) : ind (a && b) = ind a * ind b := by
  cases a <;> cases b <;> norm_num [ind]

def hit (a b : Bool) := ind (a == b)

@[simp] theorem hit_self (b : Bool) : hit b b = 1 := by simp [hit, ind]

def Public (P : Type) (out : P → Y → X → Bool) (f : Task Y X) (ε : ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (d : Law I) (π : I → P),
    ∀ y x, f.dom y x = true → 1 - ε ≤ d.E fun i => hit (out (π i) y x) (f.bit y x)

structure One (Y X : Type) (n : ℕ) where
  send : Y → Fin n
  reply : Fin n → X → Bool

def One.out {n : ℕ} (p : One Y X n) (y : Y) := p.reply (p.send y)

def Alice (f : Task Y X) (ε : ℝ) (c : ℕ) := Public (One Y X (2^c)) One.out f ε

abbrev Board (k : ℕ) (A : Type) := Fin k → A

def Same {B : Type} (j : Fin k) (x z : Board k B) := ∀ i, i ≠ j → x i = z i

def Earlier {B : Type} (j : Fin k) (x z : Board k B) := ∀ i, i < j → x i = z i

/-- Prefix-framed broadcasts. A transcript is named by a padded c-bit tag.
`locality` is the extensional deterministic strategy rule: the next message
is determined by the player's view and the previous messages. No player
sees the tag; it just indexes the transcript table for the analysis. -/
structure Broadcast (Y A : Type) (k c : ℕ) where
  run : Y → Board k A → Fin (2^c)
  msg : Fin (2^c) → Board k (List Bool)
  budget : ∀ y x, ∑ j, (msg (run y x) j).length ≤ c
  framed : ∀ y x y' x' j, Earlier j (msg (run y x)) (msg (run y' x')) →
    msg (run y x) j <+: msg (run y' x') j → msg (run y x) j = msg (run y' x') j
  distinct : ∀ y x y' x', msg (run y x) = msg (run y' x') → run y x = run y' x'
  locality : ∀ y x z j, Same j x z → Earlier j (msg (run y x)) (msg (run y z)) →
    msg (run y x) j = msg (run y z) j
  reply : Fin (2^c) → Board k A → Bool

def Broadcast.out (p : Broadcast Y A k c) (y : Y) (z : Board k A) := p.reply (p.run y z) z

def Task.lift (f : Task Y X) (g : Board k A → X) : Task Y (Board k A) :=
  ⟨fun y z => f.dom y (g z), fun y z => f.bit y (g z)⟩

def Players (F : Task Y (Board k A)) (ε : ℝ) (c : ℕ) :=
  Public (Broadcast Y A k c) Broadcast.out F ε

/-- Predicate factors that ignore one coordinate each. -/
def Cylinder (C : Board k A → ℝ) :=
  ∃ φ : Fin k → Board k A → Prop, (∀ j x z, Same j x z → φ j x → φ j z) ∧
    ∀ x, C x = @ite ℝ (∀ j, φ j x) (Classical.propDecidable _) 1 0

theorem cylinder_one : Cylinder (k := k) (A := A) (fun _ => 1) :=
  ⟨fun _ _ => True, by simp, by simp⟩

theorem Cylinder.mul {C D : Board k A → ℝ} (hc : Cylinder C) (hd : Cylinder D) :
    Cylinder (fun x => C x * D x) := by
  classical
  obtain ⟨φ,hφ,eφ⟩ := hc
  obtain ⟨ψ,hψ,eψ⟩ := hd
  refine ⟨fun j x => φ j x ∧ ψ j x, fun j x z h hp =>
    ⟨hφ j x z h hp.1, hψ j x z h hp.2⟩, ?_⟩
  intro x
  by_cases h : ∀ j, φ j x <;> by_cases h' : ∀ j, ψ j x <;>
    simp [eφ, eψ, forall_and, h, h']

def Broadcast.cell (p : Broadcast Y A k c) (m : Fin (2^c)) (y : Y) (z : Board k A) : ℝ :=
  if p.run y z = m then 1 else 0

theorem Broadcast.cylinder (p : Broadcast Y A k c) (hk : 0 < k) (m : Fin (2^c)) (y : Y) :
    Cylinder (p.cell m y) := by
  classical
  refine ⟨fun j x => ∃ z, Same j z x ∧ p.run y z = m, ?_, ?_⟩
  · rintro j x z h ⟨w,hw,hm⟩
    exact ⟨w, fun i hi => (hw i hi).trans (h i hi), hm⟩
  · intro x
    have iff : p.run y x = m ↔ ∀ j, ∃ z, Same j z x ∧ p.run y z = m := by
      refine ⟨fun h j => ⟨x, fun _ _ => rfl, h⟩, fun h => ?_⟩
      obtain ⟨w, _, hw⟩ := h ⟨0,hk⟩
      apply Eq.trans (p.distinct y x y w ?_) hw
      rw [hw]
      funext j
      induction j using WellFoundedLT.induction with
      | ind j ih =>
        obtain ⟨z, hz, hm⟩ := h j
        rw [← hm]
        exact (p.locality y z x j hz (fun i hi => by rw [hm, ih i hi])).symm
    by_cases hx : p.run y x = m
    · simp [cell, hx, iff.mp hx]
    · simp [cell, hx, mt iff.mpr hx]

def wordEquiv (c : ℕ) : Fin (2^c) ≃ (Fin c → Bool) :=
  Fintype.equivOfCardEq (by simp)

def One.simulate (p : One Y X (2^c)) (g : Board k A → X) (j : Fin k) : Broadcast Y A k c where
  run y _ := p.send y
  msg m i := if i = j then List.ofFn (wordEquiv c m) else []
  budget _ _ := by simp [apply_ite List.length]
  framed _ _ _ _ i _ h := by
    obtain ⟨l,hl⟩ := h
    have hlen := congrArg List.length hl
    simp [apply_ite List.length] at hlen
    simp_all
  distinct := by
    intro _ _ _ _ h
    apply (wordEquiv c).injective
    simpa using congrFun h j
  locality _ _ _ _ _ _ := rfl
  reply m z := p.reply m (g z)

theorem simulate {f : Task Y X} {ε : ℝ} (g : Board k A → X) (j : Fin k)
    (h : Alice f ε c) : Players (f.lift g) ε c := by
  obtain ⟨I,i,d,π,hπ⟩ := h
  exact ⟨I,i,d,fun s => (π s).simulate g j, fun y z => hπ y (g z)⟩

open Classical in
theorem send_all [Fintype Y] (f : Task Y X) {ε : ℝ} (hε : 0 ≤ ε)
    (h : Fintype.card Y ≤ 2^c) : Alice f ε c := by
  let e : Y ↪ Fin (2^c) := (Function.Embedding.nonempty_of_card_le (by simpa using h)).some
  let p : One Y X (2^c) := ⟨e, fun m => if a : ∃ y, e y = m then f.bit a.choose else fun _ => false⟩
  refine ⟨Unit, inferInstance, Law.point, fun _ => p, ?_⟩
  intro y x _
  have h' : ∃ z, e z = e y := ⟨y,rfl⟩
  have eq : p.out y = f.bit y := by
    simp only [p, One.out, dite_eq_left h', e.injective h'.choose_spec]
  rw [Law.const, eq, hit_self]; linarith

open Classical in
def cost (P : ℕ → Prop) := sInf {c | P c}

def R [Fintype Y] (f : Task Y X) (ε : ℝ) := cost (Alice f ε)
def RN (F : Task Y (Board k A)) (ε : ℝ) := cost (Players F ε)

theorem cost_le {P : ℕ → Prop} (h : P c) : cost P ≤ c := Nat.sInf_le h

theorem optimal {P : ℕ → Prop} (h : ∃ c, P c) : P (cost P) := Nat.sInf_mem h

theorem alice_opt [Fintype Y] (f : Task Y X) {ε : ℝ} (hε : 0 ≤ ε) : Alice f ε (R f ε) :=
  optimal ⟨Fintype.card Y, send_all f hε (Nat.lt_two_pow_self).le⟩

theorem upper [Fintype Y] (f : Task Y X) (g : Board k A → X) (hk : 0 < k)
    {ε : ℝ} (hε : 0 ≤ ε) : RN (f.lift g) ε ≤ R f ε :=
  cost_le (simulate g ⟨0,hk⟩ (alice_opt f hε))

theorem players_opt [Fintype Y] (f : Task Y X) (g : Board k A → X) (hk : 0 < k)
    {ε : ℝ} (hε : 0 ≤ ε) : Players (f.lift g) ε (RN (f.lift g) ε) :=
  optimal ⟨_, simulate g ⟨0,hk⟩ (alice_opt f hε)⟩

end NOF
