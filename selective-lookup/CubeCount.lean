module

public import LocalRules
public import Restrict

/-!
# Counting circuit descriptions with hubs

This file proves the path-counting engine of the section "Counting local
rules" of the paper.

Fix a circuit, a finite set `𝔵` of address assignments (the cube), a set `Live`
of bottom gates and sets `Hub j` of gates of the layers `1 ≤ j ≤ d - 2`. Every
bottom gate outside `Live` is constant on the cube for each table, and a live
bottom gate has at most two restrictions to the cube as the table varies.

*Structural propagation* (`knownSrc`) marks the gates whose function on a fiber
is described: the live bottom gates, and every gate above which is not a hub and
has at least one pin fed by a marked gate. The *fiber* of `x` for a table `Y`
is the set of points of the cube on which all hubs have the same values as at
`x`.

`cube_count`: as the table and the point vary, the number of pairs (fiber,
output function masked to the fiber) is at most

`2 ^ |Live| * (max 4 q) ^ (number of known pins) * 2 ^ (number of hubs) * (output options)`.

The proof processes the layers in order. The state after the layers below `j`
(`cstate`) is the fiber for the hubs below `j` together with the functions of
the marked gates below `j`, masked to that fiber. Given the state, a reached
gate of layer `j` with `t ≥ 1` known pins computes one of at most `(max 4 q) ^ t`
functions on the fiber (`induced_count_le`), every unreached gate is constant on
the fiber (`unkConst`), and the hub bits of layer `j` then determine the next
state (`step_det`).
-/

@[expose] public section

namespace SelectiveLookup

open Finset

noncomputable section

/-! ## Generic counting lemmas -/

namespace CubeCount

/-- The image version of `ncard_range_le_of_factor`. -/
theorem ncard_image_le_of_factor {A β P : Type*} [Finite P] (F : A → β) (S : Set A) (φ : A → P)
    (h : ∀ a ∈ S, ∀ a' ∈ S, φ a = φ a' → F a = F a') : (F '' S).ncard ≤ Nat.card P := by
  have hr : F '' S = Set.range fun a : S => F a := by
    ext y
    simp
  rw [hr]
  exact ncard_range_le_of_factor _ (fun a : S => φ a) fun a a' hh => h a a.2 a' a'.2 hh

/-- If `F` factors through `φ`, it has at most as many values as `φ`. -/
theorem ncard_range_le_ncard_range {A β γ : Type*} [Finite A] (F : A → β) (φ : A → γ)
    (h : ∀ a a', φ a = φ a' → F a = F a') : (Set.range F).ncard ≤ (Set.range φ).ncard := by
  rw [← Nat.card_coe_set_eq (Set.range φ)]
  exact ncard_range_le_of_factor F (fun a => (⟨φ a, a, rfl⟩ : Set.range φ))
    fun a a' hh => h a a' (congrArg Subtype.val hh)

/-- Sequential counting: `N₁` values of `f`, and at most `N₂` values of `g` for
each value of `f`. -/
theorem ncard_range_pair_le {Ω α β : Type*} [Finite Ω] (f : Ω → α) (g : Ω → β) (N₁ N₂ : ℕ)
    (hf : (Set.range f).ncard ≤ N₁) (hg : ∀ ω₀, (g '' {ω | f ω = f ω₀}).ncard ≤ N₂) :
    (Set.range fun ω => (f ω, g ω)).ncard ≤ N₁ * N₂ := by
  classical
  have hfin : (Set.range fun ω => (f ω, g ω)).Finite := Set.finite_range _
  have hfinf : (Set.range f).Finite := Set.finite_range _
  rw [Set.ncard_eq_toFinset_card _ hfin]
  have h1 : hfin.toFinset.card ≤ N₂ * (hfin.toFinset.image Prod.fst).card := by
    refine Finset.card_le_mul_card_image _ _ fun a ha => ?_
    obtain ⟨⟨a', b'⟩, hp, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨ω₀, hω₀⟩ := hfin.mem_toFinset.1 hp
    have ha' : f ω₀ = a' := congrArg Prod.fst hω₀
    have hfin2 : (g '' {ω | f ω = f ω₀}).Finite := Set.toFinite _
    refine le_trans ?_ (hg ω₀)
    rw [Set.ncard_eq_toFinset_card _ hfin2]
    refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset] at hp
      obtain ⟨⟨ω, rfl⟩, hpa⟩ := hp
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      exact ⟨ω, hpa.trans ha'.symm, rfl⟩
    · intro p hp p' hp' hh
      rw [Finset.mem_coe, Finset.mem_filter] at hp hp'
      exact Prod.ext (hp.2.trans hp'.2.symm) hh
  refine h1.trans ?_
  rw [mul_comm]
  refine Nat.mul_le_mul_right _ (le_trans ?_ hf)
  rw [Set.ncard_eq_toFinset_card _ hfinf]
  refine Finset.card_le_card fun a ha => ?_
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ha
  obtain ⟨ω, rfl⟩ := hfin.mem_toFinset.1 hp
  exact hfinf.mem_toFinset.2 ⟨ω, rfl⟩

/-- Counting a finite family coordinate by coordinate. -/
theorem ncard_image_pi_le {Ω ι β : Type*} [Finite Ω] [Fintype ι] (g : Ω → ι → β) (S : Set Ω)
    (N : ι → ℕ) (h : ∀ i, ((fun ω => g ω i) '' S).ncard ≤ N i) :
    (g '' S).ncard ≤ ∏ i, N i := by
  classical
  have hfin : (g '' S).Finite := Set.toFinite _
  have hfi : ∀ i, ((fun ω => g ω i) '' S).Finite := fun i => Set.toFinite _
  rw [Set.ncard_eq_toFinset_card _ hfin]
  calc hfin.toFinset.card ≤ (Fintype.piFinset fun i => (hfi i).toFinset).card := by
        refine Finset.card_le_card fun y hy => ?_
        obtain ⟨ω, hω, rfl⟩ := hfin.mem_toFinset.1 hy
        exact Fintype.mem_piFinset.2 fun i => (hfi i).mem_toFinset.2 ⟨ω, hω, rfl⟩
    _ = ∏ i, (hfi i).toFinset.card := Fintype.card_piFinset _
    _ ≤ ∏ i, N i := by
        gcongr with i _
        rw [← Set.ncard_eq_toFinset_card _ (hfi i)]
        exact h i

/-- Counting the positions of a list with a property. -/
theorem card_filter_get {α : Type*} (l : List α) (P : α → Bool) :
    (univ.filter fun p : Fin l.length => P (l.get p) = true).card = (l.filter P).length := by
  rw [← List.countP_eq_length_filter]
  conv_rhs => rw [← List.ofFn_get l]
  rw [List.countP_ofFn]

end CubeCount

/-! ## Definitions -/

/-- A pin is known when it is a wire from a known source. -/
def Pin.known (K : ℕ → ℕ → Bool) : Pin → Bool
  | .const _ => false
  | .wire l i _ => K l i

variable {b B d : ℕ}

/-- `knownSrc C Live Hub j l i`, for `l < j`: gate `i` of layer `l` is a known
source. The live bottom gates are known sources; a gate of a higher layer is a
known source when it is not a hub and at least one of its pins is known. -/
def knownSrc (C : Circuit b B d) (Live : Finset ℕ) (Hub : ℕ → Finset ℕ) : ℕ → ℕ → ℕ → Bool
  | 0 => fun _ _ => false
  | j + 1 => fun l i =>
    if l < j then knownSrc C Live Hub j l i
    else if l = j then
      (if j = 0 then decide (i ∈ Live)
       else decide (i ∉ Hub j) && (C.upper j i).pins.any (Pin.known (knownSrc C Live Hub j)))
    else false

/-- The number of known pins of gate `i` of layer `j ≥ 1`, with multiplicity. -/
def knownPins (C : Circuit b B d) (Live : Finset ℕ) (Hub : ℕ → Finset ℕ) (j i : ℕ) : ℕ :=
  ((C.upper j i).pins.filter (Pin.known (knownSrc C Live Hub j))).length

/-- The total number of known pins of the gates of layers `1, ..., d - 2`. -/
def knownTotal (C : Circuit b B d) (Live : Finset ℕ) (Hub : ℕ → Finset ℕ) : ℕ :=
  ∑ j ∈ Finset.Ico 1 (d - 1), ∑ i ∈ Finset.range (C.width j), knownPins C Live Hub j i

/-- The number of hubs in layers `1, ..., d - 2`. -/
def hubTotal (C : Circuit b B d) (Hub : ℕ → Finset ℕ) : ℕ :=
  ∑ j ∈ Finset.Ico 1 (d - 1), ((Hub j).filter (· < C.width j)).card

open Classical in
/-- The fiber of `x` for the hubs of the layers `1 ≤ l < j`. -/
def fib (C : Circuit b B d) (Hub : ℕ → Finset ℕ) (𝔵 : Finset (Addr b B)) (j : ℕ)
    (Y : Word b → Bool) (x : Addr b B) : Finset (Addr b B) :=
  𝔵.filter fun x' => ∀ l ∈ Finset.Ico 1 j, ∀ i ∈ Hub l, i < C.width l →
    C.vals (Y, x') d l i = C.vals (Y, x) d l i

open Classical in
/-- The fiber of `x`: the points of the cube on which every hub has the same
value as at `x`. -/
def fiber (C : Circuit b B d) (Hub : ℕ → Finset ℕ) (𝔵 : Finset (Addr b B))
    (Y : Word b → Bool) (x : Addr b B) : Finset (Addr b B) :=
  𝔵.filter fun x' => ∀ j ∈ Finset.Ico 1 (d - 1), ∀ i ∈ Hub j, i < C.width j →
    C.vals (Y, x') d j i = C.vals (Y, x) d j i

/-- The number of alternatives for a last rule `R`, with `F` unknown wires and a
domain of `N` points. -/
def ruleOpts {n : ℕ} (R : Rule n) (F N : ℕ) : ℕ :=
  match R with
  | .symmetric _ => F + 1
  | .threshold _ _ => N + 1
  | .group G _ _ _ _ _ => Fintype.card G

/-- The number of alternatives for the output rule on a fiber. -/
def outOpts (C : Circuit b B d) (𝔵 : Finset (Addr b B)) : ℕ :=
  match (C.upper (d - 1) 0).rule with
  | .symmetric _ => C.outputFanIn + 1
  | .threshold _ _ => 𝔵.card + 1
  | .group G _ _ _ _ _ => Fintype.card G

namespace CubeCount

/-- A pin is a wire. -/
def isWire : Pin → Bool
  | .const _ => false
  | .wire _ _ _ => true

/-- The function of a pin, given the functions of the gates. -/
def pinFn {X : Type*} (s : ℕ → ℕ → X → Bool) : Pin → X → Bool
  | .const v => fun _ => v
  | .wire l i neg => fun z => s l i z != neg

variable (C : Circuit b B d) (Live : Finset ℕ) (Hub : ℕ → Finset ℕ) (𝔵 : Finset (Addr b B))

theorem fiber_eq (Y : Word b → Bool) (x : Addr b B) :
    fiber C Hub 𝔵 Y x = fib C Hub 𝔵 (d - 1) Y x := rfl

theorem outOpts_eq : outOpts C 𝔵 = ruleOpts (C.upper (d - 1) 0).rule C.outputFanIn 𝔵.card := by
  unfold outOpts ruleOpts
  cases (C.upper (d - 1) 0).rule <;> rfl

theorem ruleOpts_mono {n : ℕ} (R : Rule n) {F F' N N' : ℕ} (hF : F ≤ F') (hN : N ≤ N') :
    ruleOpts R F N ≤ ruleOpts R F' N' := by
  cases R with
  | threshold w θ => exact Nat.succ_le_succ hN
  | symmetric f => exact Nat.succ_le_succ hF
  | group G inst fin c a S => exact le_rfl

theorem outputFanIn_eq : C.outputFanIn = ((C.upper (d - 1) 0).pins.filter isWire).length := by
  unfold Circuit.outputFanIn
  congr 2
  funext p
  cases p <;> rfl

/-! ## Values and known sources -/

theorem vals_succ_of_lt (x : LookupInput b B) {j l : ℕ} (h : l < j) (i : ℕ) :
    C.vals x (j + 1) l i = C.vals x j l i := by
  simp [Circuit.vals, h]

theorem vals_succ_self (x : LookupInput b B) {j : ℕ} (hj : j ≠ 0) (i : ℕ) :
    C.vals x (j + 1) j i = (C.upper j i).val (C.vals x j) := by
  simp [Circuit.vals, hj]

theorem vals_of_le (x : LookupInput b B) {j j' l : ℕ} (h : l < j) (hjj : j ≤ j') (i : ℕ) :
    C.vals x j' l i = C.vals x j l i := by
  induction j', hjj using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [vals_succ_of_lt C x (lt_of_lt_of_le h hk), ih]

theorem vals_bottom (x : LookupInput b B) (hd : 0 < d) (i : ℕ) :
    C.vals x d 0 i = (C.bottom i).val x := by
  rw [vals_of_le C x (Nat.lt_succ_self 0) hd]
  simp [Circuit.vals]

theorem upper_val_congr (G : UpperGate) (p q : ℕ → ℕ → Bool)
    (h : ∀ l i neg, Pin.wire l i neg ∈ G.pins → p l i = q l i) : G.val p = G.val q := by
  unfold UpperGate.val
  congr 1
  funext j
  have hm : G.pins.get j ∈ G.pins := List.get_mem _ _
  generalize G.pins.get j = pn at hm
  cases pn with
  | const v => rfl
  | wire l i neg => simp [Pin.val, h l i neg hm]

/-- The value of a higher gate from the values of its pins. -/
theorem vals_gate (hC : C.WF) (x : LookupInput b B) {l : ℕ} (hl1 : 1 ≤ l) (hld : l < d) {i : ℕ}
    (hi : i < C.width l) :
    C.vals x d l i =
      (C.upper l i).rule.val fun p => ((C.upper l i).pins.get p).val (C.vals x d) := by
  rw [vals_of_le C x (Nat.lt_succ_self l) (Nat.succ_le_of_lt hld),
    vals_succ_self C x (by omega)]
  exact upper_val_congr _ _ _ fun l' i' neg hm =>
    (vals_of_le C x (hC.wires l hl1 hld i hi l' i' neg hm).1 (le_of_lt hld) i').symm

theorem knownSrc_succ_of_lt {j l : ℕ} (h : l < j) (i : ℕ) :
    knownSrc C Live Hub (j + 1) l i = knownSrc C Live Hub j l i := by
  simp [knownSrc, h]

theorem knownSrc_succ_zero (l i : ℕ) :
    knownSrc C Live Hub (0 + 1) l i = (decide (l = 0) && decide (i ∈ Live)) := by
  by_cases h : l = 0 <;> simp [knownSrc, h]

theorem knownSrc_succ_self {j : ℕ} (hj : j ≠ 0) (i : ℕ) :
    knownSrc C Live Hub (j + 1) j i =
      (decide (i ∉ Hub j) && (C.upper j i).pins.any (Pin.known (knownSrc C Live Hub j))) := by
  rw [knownSrc]
  simp only [lt_irrefl, ↓reduceIte, hj]

theorem knownSrc_of_le : ∀ {j l : ℕ}, j ≤ l → ∀ i, knownSrc C Live Hub j l i = false
  | 0, _, _, _ => rfl
  | j + 1, l, h, i => by
    have h1 : ¬ l < j := by omega
    have h2 : l ≠ j := by omega
    simp [knownSrc, h1, h2]

/-! ## Fibers -/

variable {C Hub 𝔵} in
theorem mem_fib {j : ℕ} {Y : Word b → Bool} {x z : Addr b B} :
    z ∈ fib C Hub 𝔵 j Y x ↔ z ∈ 𝔵 ∧ ∀ l ∈ Finset.Ico 1 j, ∀ i ∈ Hub l, i < C.width l →
      C.vals (Y, z) d l i = C.vals (Y, x) d l i := by
  unfold fib
  exact @Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _

theorem self_mem_fib (j : ℕ) (Y : Word b → Bool) {x : Addr b B} (hx : x ∈ 𝔵) :
    x ∈ fib C Hub 𝔵 j Y x :=
  mem_fib.2 ⟨hx, fun _ _ _ _ _ => rfl⟩

theorem fib_anti {j j' : ℕ} (h : j ≤ j') (Y : Word b → Bool) (x : Addr b B) :
    fib C Hub 𝔵 j' Y x ⊆ fib C Hub 𝔵 j Y x := fun z hz => by
  rw [mem_fib] at hz ⊢
  exact ⟨hz.1, fun l hl => hz.2 l (Finset.mem_Ico.2
    ⟨(Finset.mem_Ico.1 hl).1, lt_of_lt_of_le (Finset.mem_Ico.1 hl).2 h⟩)⟩

theorem mem_fib_succ {j : ℕ} (hj : 1 ≤ j) {Y : Word b → Bool} {x z : Addr b B} :
    z ∈ fib C Hub 𝔵 (j + 1) Y x ↔ z ∈ fib C Hub 𝔵 j Y x ∧
      ∀ i ∈ Hub j, i < C.width j → C.vals (Y, z) d j i = C.vals (Y, x) d j i := by
  rw [mem_fib, mem_fib]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, fun l hl => h2 l (Finset.mem_Ico.2
      ⟨(Finset.mem_Ico.1 hl).1, Nat.lt_succ_of_lt (Finset.mem_Ico.1 hl).2⟩)⟩,
      h2 j (Finset.mem_Ico.2 ⟨hj, Nat.lt_succ_self j⟩)⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, fun l hl => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Finset.mem_Ico.1 hl).2 with h | h
    · exact h2 l (Finset.mem_Ico.2 ⟨(Finset.mem_Ico.1 hl).1, h⟩)
    · subst h
      exact h3

/-! ## Gates outside the known sources are constant on the fiber -/

/-- Every gate below layer `j` which is not a known source has on the fiber
the value it has at `x`. -/
def UnkConst (j : ℕ) (Y : Word b → Bool) (x : Addr b B) : Prop :=
  ∀ l, l < j → ∀ i, i < C.width l → knownSrc C Live Hub j l i = false →
    ∀ z ∈ fib C Hub 𝔵 j Y x, C.vals (Y, z) d l i = C.vals (Y, x) d l i

variable {C Live Hub 𝔵} in
theorem pin_const {j : ℕ} {Y : Word b → Bool} {x : Addr b B} (hQ : UnkConst C Live Hub 𝔵 j Y x)
    (p : Pin) (hp : ∀ l i neg, p = Pin.wire l i neg → l < j ∧ i < C.width l)
    (hk : p.known (knownSrc C Live Hub j) = false) {z : Addr b B}
    (hz : z ∈ fib C Hub 𝔵 j Y x) :
    p.val (C.vals (Y, z) d) = p.val (C.vals (Y, x) d) := by
  cases p with
  | const v => rfl
  | wire l i neg =>
    have h := hp l i neg rfl
    simp only [Pin.val]
    rw [hQ l h.1 i h.2 hk z hz]

variable {C Live Hub 𝔵} in
/-- A gate none of whose pins is known is constant on the fiber. -/
theorem unreached_const (hC : C.WF) {j : ℕ} {Y : Word b → Bool} {x : Addr b B}
    (hQ : UnkConst C Live Hub 𝔵 j Y x) (hj1 : 1 ≤ j) (hjd : j < d) {i : ℕ} (hi : i < C.width j)
    (hany : (C.upper j i).pins.any (Pin.known (knownSrc C Live Hub j)) = false) {z : Addr b B}
    (hz : z ∈ fib C Hub 𝔵 j Y x) :
    C.vals (Y, z) d j i = C.vals (Y, x) d j i := by
  rw [vals_gate C hC _ hj1 hjd hi, vals_gate C hC _ hj1 hjd hi]
  congr 1
  funext p
  have hm : (C.upper j i).pins.get p ∈ (C.upper j i).pins := List.get_mem _ _
  refine pin_const hQ _ (fun l i' neg he => hC.wires j hj1 hjd i hi l i' neg (he ▸ hm)) ?_ hz
  have h := List.any_eq_false.1 hany _ hm
  simpa using h

variable {C Live Hub 𝔵} in
theorem unkConst (hC : C.WF)
    (hconst : ∀ i, i < C.width 0 → i ∉ Live → ∀ Y, ∀ x ∈ 𝔵, ∀ x' ∈ 𝔵,
      (C.bottom i).val (Y, x) = (C.bottom i).val (Y, x'))
    (Y : Word b → Bool) {x : Addr b B} (hx : x ∈ 𝔵) :
    ∀ j, j ≤ d → UnkConst C Live Hub 𝔵 j Y x := by
  intro j
  induction j with
  | zero =>
    intro _ l hl
    omega
  | succ j ih =>
    intro hjd l hl i hi hk z hz
    have hQ := ih (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hl with h | h
    · rw [knownSrc_succ_of_lt C Live Hub h] at hk
      exact hQ l h i hi hk z (fib_anti C Hub 𝔵 (Nat.le_succ j) Y x hz)
    · subst h
      by_cases h0 : l = 0
      · subst h0
        rw [knownSrc_succ_zero] at hk
        have hnl : i ∉ Live := by simpa using hk
        rw [vals_bottom C _ (by omega), vals_bottom C _ (by omega)]
        exact hconst i hi hnl Y z (mem_fib.1 hz).1 x hx
      · rw [knownSrc_succ_self C Live Hub h0] at hk
        by_cases hh : i ∈ Hub l
        · exact ((mem_fib_succ C Hub 𝔵 (by omega)).1 hz).2 i hh hi
        · have hany : (C.upper l i).pins.any (Pin.known (knownSrc C Live Hub l)) = false := by
            simpa [hh] using hk
          exact unreached_const hC hQ (by omega) (by omega) hi hany
            (fib_anti C Hub 𝔵 (Nat.le_succ l) Y x hz)

/-! ## States -/

/-- The functions of the known sources below layer `j`, masked to the fiber. -/
def st (j : ℕ) (Y : Word b → Bool) (x : Addr b B) : ℕ → ℕ → Addr b B → Bool := fun l i z =>
  decide (z ∈ fib C Hub 𝔵 j Y x) && (knownSrc C Live Hub j l i && decide (i < C.width l)) &&
    C.vals (Y, z) d l i

/-- The known pins of gate `i` of layer `j`. -/
def knownSet (j i : ℕ) : Finset (Fin (C.upper j i).pins.length) :=
  univ.filter fun p => ((C.upper j i).pins.get p).known (knownSrc C Live Hub j) = true

theorem card_knownSet (j i : ℕ) : (knownSet C Live Hub j i).card = knownPins C Live Hub j i :=
  card_filter_get _ _

variable {C Live Hub 𝔵} in
/-- On the fiber a gate computes the function induced by the functions of its
known pins and the constant values of its other pins. -/
theorem gate_eq_induced (hC : C.WF) {j : ℕ} {Y : Word b → Bool} {x : Addr b B}
    (hQ : UnkConst C Live Hub 𝔵 j Y x) (hj1 : 1 ≤ j) (hjd : j < d) {i : ℕ} (hi : i < C.width j)
    {z : Addr b B} (hz : z ∈ fib C Hub 𝔵 j Y x) :
    C.vals (Y, z) d j i = induced (C.upper j i).rule (knownSet C Live Hub j i)
      (fun p => pinFn (st C Live Hub 𝔵 j Y x) ((C.upper j i).pins.get p))
      (fun p => ((C.upper j i).pins.get p).val (C.vals (Y, x) d)) z := by
  rw [vals_gate C hC _ hj1 hjd hi]
  unfold induced
  congr 1
  funext p
  have hm : (C.upper j i).pins.get p ∈ (C.upper j i).pins := List.get_mem _ _
  by_cases hp : p ∈ knownSet C Live Hub j i
  · simp only [hp, ↓reduceIte]
    have hk : ((C.upper j i).pins.get p).known (knownSrc C Live Hub j) = true :=
      (Finset.mem_filter.1 hp).2
    generalize (C.upper j i).pins.get p = pn at hm hk
    cases pn with
    | const v => simp [Pin.known] at hk
    | wire l i' neg =>
      have hw := hC.wires j hj1 hjd i hi l i' neg hm
      have hk' : knownSrc C Live Hub j l i' = true := hk
      simp [Pin.val, pinFn, st, hz, hw.2, hk']
  · simp only [hp, ↓reduceIte]
    refine pin_const hQ _ (fun l i' neg he => hC.wires j hj1 hjd i hi l i' neg (he ▸ hm)) ?_ hz
    have h : ¬ ((C.upper j i).pins.get p).known (knownSrc C Live Hub j) = true := fun h =>
      hp (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    simpa using h

/-- The table together with a point of the cube. -/
abbrev Om (𝔵 : Finset (Addr b B)) : Type := (Word b → Bool) × {x // x ∈ 𝔵}

/-- The state after the layers below `j`: the fiber and the masked functions of
the known sources. -/
def cstate (j : ℕ) (ω : Om 𝔵) : Finset (Addr b B) × (ℕ → ℕ → Addr b B → Bool) :=
  (fib C Hub 𝔵 j ω.1 ω.2.1, st C Live Hub 𝔵 j ω.1 ω.2.1)

/-- The masked functions of the reached gates of layer `j`. -/
def nf (j : ℕ) (ω : Om 𝔵) : Fin (C.width j) → Addr b B → Bool := fun i z =>
  decide (z ∈ fib C Hub 𝔵 j ω.1 ω.2.1) &&
    (C.upper j i).pins.any (Pin.known (knownSrc C Live Hub j)) && C.vals (ω.1, z) d j i

/-- The values of the hubs of layer `j`. -/
def hb (j : ℕ) (ω : Om 𝔵) : Fin (C.width j) → Bool := fun i =>
  decide ((i : ℕ) ∈ Hub j) && C.vals (ω.1, ω.2.1) d j i

/-! ## The bottom layer -/

variable {C Live} in
theorem base_count (hC : C.WF)
    (hlive : ∀ i ∈ Live, ∃ φ : Addr b B → Bool, ∃ c : Bool, ∀ Y,
      (∀ x ∈ 𝔵, (C.bottom i).val (Y, x) = φ x) ∨ (∀ x ∈ 𝔵, (C.bottom i).val (Y, x) = c)) :
    (Set.range (cstate C Live Hub 𝔵 (0 + 1))).ncard ≤ 2 ^ Live.card := by
  classical
  choose! φ c h using hlive
  have hP : Nat.card ({i // i ∈ Live} → Bool) = 2 ^ Live.card := by
    simp [Nat.card_eq_fintype_card]
  rw [← hP]
  refine ncard_range_le_of_factor _
    (fun ω i => decide (∀ x ∈ 𝔵, (C.bottom i.1).val (ω.1, x) = φ i.1 x)) ?_
  rintro ⟨Y, x, hx⟩ ⟨Y', x', hx'⟩ hβ
  have hf : ∀ Y x, fib C Hub 𝔵 (0 + 1) Y x = 𝔵 := fun Y x => by
    ext z
    rw [mem_fib]
    exact ⟨fun h => h.1, fun h => ⟨h, fun l hl => absurd (Finset.mem_Ico.1 hl) (by omega)⟩⟩
  have hd : 0 < d := lt_of_lt_of_le (by norm_num) hC.two_le
  refine Prod.ext (by simp [cstate, hf]) ?_
  funext l i z
  simp only [cstate, st, hf]
  by_cases hk : knownSrc C Live Hub (0 + 1) l i = true
  · rw [knownSrc_succ_zero] at hk
    obtain ⟨rfl, hiL⟩ : l = 0 ∧ i ∈ Live := by simpa using hk
    have hb := congrFun hβ ⟨i, hiL⟩
    simp only [decide_eq_decide] at hb
    by_cases hz : z ∈ 𝔵
    · have hv : (C.bottom i).val (Y, z) = (C.bottom i).val (Y', z) := by
        by_cases hY : ∀ x ∈ 𝔵, (C.bottom i).val (Y, x) = φ i x
        · rw [hY z hz, hb.1 hY z hz]
        · rw [(h i hiL Y).resolve_left hY z hz,
            (h i hiL Y').resolve_left (fun h' => hY (hb.2 h')) z hz]
      rw [vals_bottom C _ hd, vals_bottom C _ hd, hv]
    · simp [hz]
  · have hk' : knownSrc C Live Hub (0 + 1) l i = false := by simpa using hk
    simp [hk']

/-! ## One layer -/

variable {C Live Hub 𝔵} in
/-- The state, the functions of the reached gates and the hub bits determine the
next state. -/
theorem step_det (hC : C.WF)
    (hconst : ∀ i, i < C.width 0 → i ∉ Live → ∀ Y, ∀ x ∈ 𝔵, ∀ x' ∈ 𝔵,
      (C.bottom i).val (Y, x) = (C.bottom i).val (Y, x'))
    {j : ℕ} (hj1 : 1 ≤ j) (hjd : j < d) (ω ω' : Om 𝔵)
    (hs : cstate C Live Hub 𝔵 j ω = cstate C Live Hub 𝔵 j ω')
    (hn : nf C Live Hub 𝔵 j ω = nf C Live Hub 𝔵 j ω')
    (hh : hb C Hub 𝔵 j ω = hb C Hub 𝔵 j ω') :
    cstate C Live Hub 𝔵 (j + 1) ω = cstate C Live Hub 𝔵 (j + 1) ω' := by
  obtain ⟨Y, x, hx⟩ := ω
  obtain ⟨Y', x', hx'⟩ := ω'
  have h1 : fib C Hub 𝔵 j Y x = fib C Hub 𝔵 j Y' x' := congrArg Prod.fst hs
  have h2 : st C Live Hub 𝔵 j Y x = st C Live Hub 𝔵 j Y' x' := congrArg Prod.snd hs
  have hQ := unkConst (Hub := Hub) hC hconst Y hx j (le_of_lt hjd)
  have hQ' := unkConst (Hub := Hub) hC hconst Y' hx' j (le_of_lt hjd)
  have hreach : ∀ i (hi : i < C.width j),
      (C.upper j i).pins.any (Pin.known (knownSrc C Live Hub j)) = true →
      ∀ z ∈ fib C Hub 𝔵 j Y x, C.vals (Y, z) d j i = C.vals (Y', z) d j i := by
    intro i hi hany z hz
    have h := congrFun (congrFun hn ⟨i, hi⟩) z
    have hz' : z ∈ fib C Hub 𝔵 j Y' x' := h1 ▸ hz
    simpa [nf, hz, hz', hany] using h
  have hfib : fib C Hub 𝔵 (j + 1) Y x = fib C Hub 𝔵 (j + 1) Y' x' := by
    ext z
    rw [mem_fib_succ C Hub 𝔵 hj1, mem_fib_succ C Hub 𝔵 hj1, h1]
    refine and_congr_right fun hz' => ?_
    have hz : z ∈ fib C Hub 𝔵 j Y x := h1 ▸ hz'
    refine forall_congr' fun i => forall_congr' fun hiH => forall_congr' fun hi => ?_
    have hbit : C.vals (Y, x) d j i = C.vals (Y', x') d j i := by
      have h := congrFun hh ⟨i, hi⟩
      simpa [hb, hiH] using h
    by_cases hany : (C.upper j i).pins.any (Pin.known (knownSrc C Live Hub j)) = true
    · rw [hreach i hi hany z hz, hbit]
    · have hany' : (C.upper j i).pins.any (Pin.known (knownSrc C Live Hub j)) = false :=
        Bool.eq_false_of_not_eq_true hany
      exact iff_of_true (unreached_const hC hQ hj1 hjd hi hany' hz)
        (unreached_const hC hQ' hj1 hjd hi hany' hz')
  refine Prod.ext hfib ?_
  change st C Live Hub 𝔵 (j + 1) Y x = st C Live Hub 𝔵 (j + 1) Y' x'
  funext l i z
  unfold st
  rw [hfib]
  by_cases hz' : z ∈ fib C Hub 𝔵 (j + 1) Y' x'
  swap
  · simp [hz']
  by_cases hk : (knownSrc C Live Hub (j + 1) l i && decide (i < C.width l)) = true
  swap
  · rw [Bool.eq_false_of_not_eq_true hk]
    simp
  have hz1' : z ∈ fib C Hub 𝔵 j Y' x' := fib_anti C Hub 𝔵 (Nat.le_succ j) Y' x' hz'
  have hz1 : z ∈ fib C Hub 𝔵 j Y x := h1 ▸ hz1'
  suffices hv : C.vals (Y, z) d l i = C.vals (Y', z) d l i by rw [hv]
  rw [Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨hk, hi⟩ := hk
  rcases lt_trichotomy l j with h | h | h
  · rw [knownSrc_succ_of_lt C Live Hub h] at hk
    have h3 := congrFun (congrFun (congrFun h2 l) i) z
    simpa [st, hz1, hz1', hk, hi] using h3
  · subst h
    rw [knownSrc_succ_self C Live Hub (by omega)] at hk
    exact hreach i hi (Bool.and_eq_true _ _ ▸ hk).2 z hz1
  · rw [knownSrc_of_le C Live Hub (by omega)] at hk
    exact absurd hk (by simp)

variable {C Live Hub 𝔵} in
/-- Given the state, a gate of layer `j` with `t` known pins has at most
`(max 4 q) ^ t` masked functions. -/
theorem nf_count (hC : C.WF) {q : ℕ} (hq : C.GroupOrderLe q)
    (hconst : ∀ i, i < C.width 0 → i ∉ Live → ∀ Y, ∀ x ∈ 𝔵, ∀ x' ∈ 𝔵,
      (C.bottom i).val (Y, x) = (C.bottom i).val (Y, x'))
    {j : ℕ} (hj1 : 1 ≤ j) (hjd : j < d) (ω₀ : Om 𝔵) (i : Fin (C.width j)) :
    ((fun ω => nf C Live Hub 𝔵 j ω i) ''
      {ω | cstate C Live Hub 𝔵 j ω = cstate C Live Hub 𝔵 j ω₀}).ncard ≤
      max 4 q ^ knownPins C Live Hub j i := by
  by_cases hany : (C.upper j i).pins.any (Pin.known (knownSrc C Live Hub j)) = true
  · have hK : 1 ≤ (knownSet C Live Hub j i).card := by
      obtain ⟨p, hp, hpk⟩ := List.any_eq_true.1 hany
      obtain ⟨n, rfl⟩ := List.get_of_mem hp
      exact Finset.card_pos.2 ⟨n, Finset.mem_filter.2 ⟨Finset.mem_univ _, hpk⟩⟩
    rw [← card_knownSet]
    refine le_trans ?_ (induced_count_le (C.upper j i).rule q (hq j hj1 hjd i i.2)
      (knownSet C Live Hub j i)
      (fun p => pinFn (st C Live Hub 𝔵 j ω₀.1 ω₀.2.1) ((C.upper j i).pins.get p)) hK)
    refine le_trans (Set.ncard_le_ncard
      (t := (fun (g : Addr b B → Bool) z => decide (z ∈ fib C Hub 𝔵 j ω₀.1 ω₀.2.1) && g z) ''
        Set.range (induced (C.upper j i).rule (knownSet C Live Hub j i)
          (fun p => pinFn (st C Live Hub 𝔵 j ω₀.1 ω₀.2.1) ((C.upper j i).pins.get p))))
      ?_ (Set.toFinite _)) (Set.ncard_image_le (Set.toFinite _))
    rintro _ ⟨ω, hω, rfl⟩
    refine ⟨_, ⟨fun p => ((C.upper j i).pins.get p).val (C.vals (ω.1, ω.2.1) d), rfl⟩, ?_⟩
    have h1 : fib C Hub 𝔵 j ω.1 ω.2.1 = fib C Hub 𝔵 j ω₀.1 ω₀.2.1 := congrArg Prod.fst hω
    have h2 : st C Live Hub 𝔵 j ω.1 ω.2.1 = st C Live Hub 𝔵 j ω₀.1 ω₀.2.1 :=
      congrArg Prod.snd hω
    funext z
    simp only [nf, hany, Bool.and_true]
    by_cases hz : z ∈ fib C Hub 𝔵 j ω.1 ω.2.1
    · rw [gate_eq_induced hC (unkConst hC hconst ω.1 ω.2.2 j (le_of_lt hjd)) hj1 hjd i.2 hz,
        h2, h1]
    · have hz0 : z ∉ fib C Hub 𝔵 j ω₀.1 ω₀.2.1 := h1 ▸ hz
      simp [hz, hz0]
  · have hany' : (C.upper j i).pins.any (Pin.known (knownSrc C Live Hub j)) = false :=
      Bool.eq_false_of_not_eq_true hany
    refine le_trans (Set.ncard_le_ncard (t := {fun _ => false}) ?_ (Set.finite_singleton _)) ?_
    · rintro _ ⟨ω, -, rfl⟩
      rw [Set.mem_singleton_iff]
      funext z
      simp [nf, hany']
    · rw [Set.ncard_singleton]
      exact Nat.one_le_pow _ _ (lt_of_lt_of_le (by norm_num) (le_max_left 4 q))

/-- The hub bits of layer `j` take at most `2 ^ (number of hubs)` values. -/
theorem hb_count (j : ℕ) :
    (Set.range (hb C Hub 𝔵 j)).ncard ≤ 2 ^ ((Hub j).filter (· < C.width j)).card := by
  have hP : Nat.card ({i // i ∈ (Hub j).filter (· < C.width j)} → Bool) =
      2 ^ ((Hub j).filter (· < C.width j)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  rw [← hP]
  refine ncard_range_le_of_factor _ (fun ω i => C.vals (ω.1, ω.2.1) d j i.1) ?_
  intro ω ω' h
  funext i
  by_cases hi : (i : ℕ) ∈ Hub j
  · have h' := congrFun h ⟨i, Finset.mem_filter.2 ⟨hi, i.2⟩⟩
    simpa [hb, hi] using h'
  · simp [hb, hi]

variable {C Live Hub 𝔵} in
theorem step_count (hC : C.WF) {q : ℕ} (hq : C.GroupOrderLe q)
    (hconst : ∀ i, i < C.width 0 → i ∉ Live → ∀ Y, ∀ x ∈ 𝔵, ∀ x' ∈ 𝔵,
      (C.bottom i).val (Y, x) = (C.bottom i).val (Y, x'))
    {j : ℕ} (hj1 : 1 ≤ j) (hjd : j < d) (N : ℕ)
    (hN : (Set.range (cstate C Live Hub 𝔵 j)).ncard ≤ N) :
    (Set.range (cstate C Live Hub 𝔵 (j + 1))).ncard ≤
      N * (max 4 q ^ (∑ i ∈ Finset.range (C.width j), knownPins C Live Hub j i) *
        2 ^ ((Hub j).filter (· < C.width j)).card) := by
  have hA : (Set.range fun ω => (cstate C Live Hub 𝔵 j ω, nf C Live Hub 𝔵 j ω)).ncard ≤
      N * max 4 q ^ (∑ i ∈ Finset.range (C.width j), knownPins C Live Hub j i) := by
    refine ncard_range_pair_le _ _ _ _ hN fun ω₀ => ?_
    have h := ncard_image_pi_le (nf C Live Hub 𝔵 j)
      {ω | cstate C Live Hub 𝔵 j ω = cstate C Live Hub 𝔵 j ω₀}
      (fun i => max 4 q ^ knownPins C Live Hub j i) (nf_count hC hq hconst hj1 hjd ω₀)
    rwa [Finset.prod_pow_eq_pow_sum,
      Fin.sum_univ_eq_sum_range (fun i => knownPins C Live Hub j i)] at h
  have hB : (Set.range fun ω =>
      ((cstate C Live Hub 𝔵 j ω, nf C Live Hub 𝔵 j ω), hb C Hub 𝔵 j ω)).ncard ≤
      N * max 4 q ^ (∑ i ∈ Finset.range (C.width j), knownPins C Live Hub j i) *
        2 ^ ((Hub j).filter (· < C.width j)).card := by
    refine ncard_range_pair_le _ _ _ _ hA fun ω₀ => ?_
    exact le_trans (Set.ncard_le_ncard (Set.image_subset_range _ _) (Set.toFinite _))
      (hb_count C Hub 𝔵 j)
  rw [← mul_assoc]
  refine le_trans (ncard_range_le_ncard_range _ _ ?_) hB
  intro ω ω' h
  simp only [Prod.mk.injEq] at h
  exact step_det hC hconst hj1 hjd ω ω' h.1.1 h.1.2 h.2

variable {C Live} in
/-- The number of states after the layers below `j`. -/
theorem cstate_count (hC : C.WF) {q : ℕ} (hq : C.GroupOrderLe q)
    (hconst : ∀ i, i < C.width 0 → i ∉ Live → ∀ Y, ∀ x ∈ 𝔵, ∀ x' ∈ 𝔵,
      (C.bottom i).val (Y, x) = (C.bottom i).val (Y, x'))
    (hlive : ∀ i ∈ Live, ∃ φ : Addr b B → Bool, ∃ c : Bool, ∀ Y,
      (∀ x ∈ 𝔵, (C.bottom i).val (Y, x) = φ x) ∨ (∀ x ∈ 𝔵, (C.bottom i).val (Y, x) = c)) :
    ∀ j, 1 ≤ j → j < d → (Set.range (cstate C Live Hub 𝔵 j)).ncard ≤
      2 ^ Live.card * ∏ l ∈ Finset.Ico 1 j,
        (max 4 q ^ (∑ i ∈ Finset.range (C.width l), knownPins C Live Hub l i) *
          2 ^ ((Hub l).filter (· < C.width l)).card) := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    intro _
    simpa using base_count Hub 𝔵 hC hlive
  | succ j hj ih =>
    intro hjd
    rw [Finset.prod_Ico_succ_top hj, ← mul_assoc]
    exact step_count hC hq hconst hj (by omega) _ (ih (by omega))

/-! ## The output gate -/

/-- The number of masked functions of a last rule, given the functions of its
known pins: the other wire pins are unknown constants, and the constant pins
are fixed. -/
theorem out_count {n : ℕ} {X : Type*} [DecidableEq X] (R : Rule n) (K : Finset (Fin n))
    (f : Fin n → X → Bool) (A : Finset X) (isW cst : Fin n → Bool) (Cs : Set (Fin n → Bool))
    (hCs : ∀ c ∈ Cs, ∀ p, isW p = false → c p = cst p) :
    ((fun c z => decide (z ∈ A) && induced R K f c z) '' Cs).ncard ≤
      ruleOpts R (univ.filter fun p => isW p = true).card A.card := by
  cases R with
  | group G inst fin c₀ a S =>
    change _ ≤ Fintype.card G
    refine le_trans ?_ (group_count G c₀ a S K f)
    have hsub : (fun c z => decide (z ∈ A) && induced (Rule.group G inst fin c₀ a S) K f c z) ''
        Cs ⊆ (fun (g : X → Bool) z => decide (z ∈ A) && g z) ''
          Set.range (induced (Rule.group G inst fin c₀ a S) K f) := by
      rintro _ ⟨c, -, rfl⟩
      exact ⟨_, ⟨c, rfl⟩, rfl⟩
    exact le_trans (Set.ncard_le_ncard hsub (Set.Finite.image _ (finite_range_induced _ _ _)))
      (Set.ncard_image_le (finite_range_induced _ _ _))
  | threshold w θ =>
    change _ ≤ A.card + 1
    have hP : Nat.card (Fin (A.card + 1)) = A.card + 1 := by simp
    rw [← hP]
    refine ncard_image_le_of_factor _ _
      (fun c => (⟨(A.filter fun z => θ ≤ (∑ j ∈ K, if f j z = true then w j else 0) +
          ∑ j ∈ Kᶜ, if c j = true then w j else 0).card,
        Nat.lt_succ_of_le (Finset.card_filter_le _ _)⟩ : Fin (A.card + 1))) ?_
    intro c _ c' _ h
    have hcard := Fin.mk.inj h
    have hset : (A.filter fun z => θ ≤ (∑ j ∈ K, if f j z = true then w j else 0) +
          ∑ j ∈ Kᶜ, if c j = true then w j else 0) =
        A.filter fun z => θ ≤ (∑ j ∈ K, if f j z = true then w j else 0) +
          ∑ j ∈ Kᶜ, if c' j = true then w j else 0 := by
      rcases le_total (∑ j ∈ Kᶜ, if c j = true then w j else 0)
        (∑ j ∈ Kᶜ, if c' j = true then w j else 0) with ho | ho
      · refine Finset.eq_of_subset_of_card_le (fun z hz => ?_) hcard.ge
        simp only [Finset.mem_filter] at hz ⊢
        exact ⟨hz.1, by linarith [hz.2]⟩
      · refine (Finset.eq_of_subset_of_card_le (fun z hz => ?_) hcard.le).symm
        simp only [Finset.mem_filter] at hz ⊢
        exact ⟨hz.1, by linarith [hz.2]⟩
    funext z
    by_cases hz : z ∈ A
    · have hiff := congrArg (fun U : Finset X => z ∈ U) hset
      simp only [Finset.mem_filter, hz, true_and, eq_iff_iff] at hiff
      simp only [hz, decide_true, Bool.true_and, induced, Rule.val]
      rw [sum_pins_split, sum_pins_split]
      exact decide_eq_decide.2 hiff
    · simp [hz]
  | symmetric g =>
    change _ ≤ (univ.filter fun p => isW p = true).card + 1
    have hP : Nat.card (Fin ((univ.filter fun p => isW p = true).card + 1)) =
        (univ.filter fun p => isW p = true).card + 1 := by simp
    rw [← hP]
    have hbd : ∀ c : Fin n → Bool,
        (∑ p ∈ Kᶜ.filter (fun p => isW p = true), if c p = true then 1 else 0) <
          (univ.filter fun p => isW p = true).card + 1 := by
      intro c
      refine Nat.lt_succ_of_le ?_
      rw [← Finset.card_filter]
      exact (Finset.card_filter_le _ _).trans
        (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _)))
    refine ncard_image_le_of_factor _ _
      (fun c => (⟨_, hbd c⟩ : Fin ((univ.filter fun p => isW p = true).card + 1))) ?_
    intro c hc c' hc' h
    have h1 := Fin.mk.inj h
    have h2 : (∑ p ∈ Kᶜ, if c p = true then 1 else 0) =
        ∑ p ∈ Kᶜ, if c' p = true then 1 else 0 := by
      rw [← Finset.sum_filter_add_sum_filter_not Kᶜ (fun p => isW p = true),
        ← Finset.sum_filter_add_sum_filter_not Kᶜ (fun p => isW p = true)
          (fun p => if c' p = true then 1 else 0), h1]
      congr 1
      refine Finset.sum_congr rfl fun p hp => ?_
      have hw : isW p = false := by simpa using (Finset.mem_filter.1 hp).2
      rw [hCs c hc p hw, hCs c' hc' p hw]
    funext z
    simp only [induced, Rule.val]
    rw [Finset.card_filter, Finset.card_filter, sum_pins_split, sum_pins_split, h2]

variable {C Live Hub 𝔵} in
/-- Given the final state, the masked output function has at most `outOpts`
values. -/
theorem out_gate_count (hC : C.WF)
    (hconst : ∀ i, i < C.width 0 → i ∉ Live → ∀ Y, ∀ x ∈ 𝔵, ∀ x' ∈ 𝔵,
      (C.bottom i).val (Y, x) = (C.bottom i).val (Y, x'))
    (ω₀ : Om 𝔵) :
    ((fun (ω : Om 𝔵) (x' : Addr b B) =>
        decide (x' ∈ fiber C Hub 𝔵 ω.1 ω.2.1) && C.eval (ω.1, x')) ''
      {ω | cstate C Live Hub 𝔵 (d - 1) ω = cstate C Live Hub 𝔵 (d - 1) ω₀}).ncard ≤
      outOpts C 𝔵 := by
  have hd := hC.two_le
  have hj1 : 1 ≤ d - 1 := by omega
  have hjd : d - 1 < d := by omega
  have hi : 0 < C.width (d - 1) := by
    rw [hC.output]
    exact Nat.one_pos
  have hsub : ((fun (ω : Om 𝔵) (x' : Addr b B) =>
        decide (x' ∈ fiber C Hub 𝔵 ω.1 ω.2.1) && C.eval (ω.1, x')) ''
      {ω | cstate C Live Hub 𝔵 (d - 1) ω = cstate C Live Hub 𝔵 (d - 1) ω₀}) ⊆
      (fun c z => decide (z ∈ fib C Hub 𝔵 (d - 1) ω₀.1 ω₀.2.1) &&
        induced (C.upper (d - 1) 0).rule (knownSet C Live Hub (d - 1) 0)
          (fun p => pinFn (st C Live Hub 𝔵 (d - 1) ω₀.1 ω₀.2.1)
            ((C.upper (d - 1) 0).pins.get p)) c z) ''
        ((fun (ω : Om 𝔵) p => ((C.upper (d - 1) 0).pins.get p).val (C.vals (ω.1, ω.2.1) d)) ''
          {ω | cstate C Live Hub 𝔵 (d - 1) ω = cstate C Live Hub 𝔵 (d - 1) ω₀}) := by
    rintro _ ⟨ω, hω, rfl⟩
    refine ⟨_, ⟨ω, hω, rfl⟩, ?_⟩
    have h1 : fib C Hub 𝔵 (d - 1) ω.1 ω.2.1 = fib C Hub 𝔵 (d - 1) ω₀.1 ω₀.2.1 :=
      congrArg Prod.fst hω
    have h2 : st C Live Hub 𝔵 (d - 1) ω.1 ω.2.1 = st C Live Hub 𝔵 (d - 1) ω₀.1 ω₀.2.1 :=
      congrArg Prod.snd hω
    funext z
    beta_reduce
    rw [fiber_eq]
    by_cases hz : z ∈ fib C Hub 𝔵 (d - 1) ω.1 ω.2.1
    · change _ = (decide (z ∈ fib C Hub 𝔵 (d - 1) ω.1 ω.2.1) && C.vals (ω.1, z) d (d - 1) 0)
      rw [gate_eq_induced hC (unkConst hC hconst ω.1 ω.2.2 (d - 1) (le_of_lt hjd)) hj1 hjd hi hz,
        h2, h1]
    · have hz0 : z ∉ fib C Hub 𝔵 (d - 1) ω₀.1 ω₀.2.1 := h1 ▸ hz
      simp [hz, hz0]
  have hoc := out_count (C.upper (d - 1) 0).rule (knownSet C Live Hub (d - 1) 0)
    (fun p => pinFn (st C Live Hub 𝔵 (d - 1) ω₀.1 ω₀.2.1) ((C.upper (d - 1) 0).pins.get p))
    (fib C Hub 𝔵 (d - 1) ω₀.1 ω₀.2.1)
    (fun p => isWire ((C.upper (d - 1) 0).pins.get p))
    (fun p => ((C.upper (d - 1) 0).pins.get p).val fun _ _ => false)
    ((fun (ω : Om 𝔵) p => ((C.upper (d - 1) 0).pins.get p).val (C.vals (ω.1, ω.2.1) d)) ''
      {ω | cstate C Live Hub 𝔵 (d - 1) ω = cstate C Live Hub 𝔵 (d - 1) ω₀})
    (by
      rintro _ ⟨ω, -, rfl⟩ p hp
      change Pin.val (C.vals (ω.1, ω.2.1) d) ((C.upper (d - 1) 0).pins.get p) =
        Pin.val (fun _ _ => false) ((C.upper (d - 1) 0).pins.get p)
      generalize (C.upper (d - 1) 0).pins.get p = pn at hp ⊢
      cases pn with
      | const v => rfl
      | wire l i neg => simp [isWire] at hp)
  refine le_trans (Set.ncard_le_ncard hsub (Set.toFinite _)) (le_trans hoc ?_)
  rw [outOpts_eq]
  refine ruleOpts_mono _ ?_ (Finset.card_le_card ?_)
  · rw [card_filter_get, outputFanIn_eq]
  · exact fun z hz => (mem_fib.1 hz).1

end CubeCount

open CubeCount in
/-- **The count of circuit descriptions with hubs.** As the table and the point
of the cube vary, the number of pairs (fiber, output function masked to the
fiber) is at most `2` per live bottom gate, times `max 4 q` per known pin of the
layers `1, ..., d - 2`, times `2` per hub, times the output options. -/
theorem cube_count (C : Circuit b B d) (hC : C.WF) (q : ℕ) (hq : C.GroupOrderLe q)
    (𝔵 : Finset (Addr b B)) (Live : Finset ℕ) (Hub : ℕ → Finset ℕ)
    (_hLive : ∀ i ∈ Live, i < C.width 0)
    (hconst : ∀ i, i < C.width 0 → i ∉ Live → ∀ Y, ∀ x ∈ 𝔵, ∀ x' ∈ 𝔵,
      (C.bottom i).val (Y, x) = (C.bottom i).val (Y, x'))
    (hlive : ∀ i ∈ Live, ∃ φ : Addr b B → Bool, ∃ c : Bool, ∀ Y,
      (∀ x ∈ 𝔵, (C.bottom i).val (Y, x) = φ x) ∨ (∀ x ∈ 𝔵, (C.bottom i).val (Y, x) = c)) :
    ∃ P : Finset (Finset (Addr b B) × (Addr b B → Bool)),
      P.card ≤ 2 ^ Live.card * (max 4 q) ^ knownTotal C Live Hub * 2 ^ hubTotal C Hub *
        outOpts C 𝔵 ∧
      ∀ (Y : Word b → Bool), ∀ x ∈ 𝔵,
        (fiber C Hub 𝔵 Y x, fun x' => decide (x' ∈ fiber C Hub 𝔵 Y x) && C.eval (Y, x')) ∈ P := by
  have hd := hC.two_le
  have hN := cstate_count Hub 𝔵 hC hq hconst hlive (d - 1) (by omega) (by omega)
  have hpair := ncard_range_pair_le _
    (fun (ω : Om 𝔵) (x' : Addr b B) =>
      decide (x' ∈ fiber C Hub 𝔵 ω.1 ω.2.1) && C.eval (ω.1, x')) _ _ hN
    (out_gate_count hC hconst)
  have hfin : (Set.range fun ω : Om 𝔵 => (fiber C Hub 𝔵 ω.1 ω.2.1,
      fun x' => decide (x' ∈ fiber C Hub 𝔵 ω.1 ω.2.1) && C.eval (ω.1, x'))).Finite :=
    Set.finite_range _
  refine ⟨hfin.toFinset, ?_, fun Y x hx => hfin.mem_toFinset.2 ⟨(Y, ⟨x, hx⟩), rfl⟩⟩
  rw [← Set.ncard_eq_toFinset_card _ hfin]
  refine le_trans (ncard_range_le_ncard_range _ _ ?_) (le_trans hpair (le_of_eq ?_))
  · intro ω ω' h
    simp only [Prod.mk.injEq] at h
    have h1 : fib C Hub 𝔵 (d - 1) ω.1 ω.2.1 = fib C Hub 𝔵 (d - 1) ω'.1 ω'.2.1 :=
      congrArg Prod.fst h.1
    exact Prod.ext h1 h.2
  · unfold knownTotal hubTotal
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
    ring

end

end SelectiveLookup

end

#print axioms SelectiveLookup.cube_count
