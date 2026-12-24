module
public import WeightedLift

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted
open Finset
open scoped Classical

variable {ι : Type} [Fintype ι]

/-- If a label were missing, the other constant sign would be an exact approximant. -/
theorem attain_of_bdeg_pos {g : Promise (Cube ι)} (h : 0 < bdeg g) (b : Bool) :
    ∃ x, g x = some b := by
  by_contra missing
  apply h.not_ge
  refine minimum (p := fun _ => sgn (!b)) ⟨Deg.const _, fun _ => (abs_sgn _).le, ?_⟩
  intro x w hw
  have ne : w ≠ b := fun e => missing ⟨x, e ▸ hw⟩
  rw [Bool.eq_not_of_ne ne, ← sq, sgn_sq]
  norm_num

def reflectOutput (g : Promise (Cube ι)) : Promise (Cube ι) :=
  fun x => (g x).map Bool.not

def reflectInput (f : Promise (Cube ι)) : Promise (Cube ι) :=
  fun s => f (fun i => !s i)

omit [Fintype ι] in
private theorem reflectOutput_value (g : Promise (Cube ι)) (x : Cube ι) (w : Bool) :
    reflectOutput g x = some w ↔ g x = some (!w) := by
  unfold reflectOutput
  cases g x with
  | none => simp
  | some v => cases v <;> cases w <;> simp

private theorem sign_not (b : Bool) : sgn (!b) = -sgn b := by
  cases b <;> simp [sgn]

theorem bdeg_reflectOutput (g : Promise (Cube ι)) : bdeg (reflectOutput g) = bdeg g := by
  have le (q : Promise (Cube ι)) : bdeg (reflectOutput q) ≤ bdeg q := by
    obtain ⟨p,d,u,v⟩ := optimal (ordinary ι) q
    refine minimum (p := fun x => -p x) ⟨d.neg, fun x => by rw [abs_neg]; exact u x, ?_⟩
    intro x w hw
    have h := v x (!w) ((reflectOutput_value q x w).mp hw)
    rwa [sign_not, neg_mul, ← mul_neg] at h
  have inv : reflectOutput (reflectOutput g) = g := by
    funext x
    unfold reflectOutput
    cases g x <;> simp
  exact le_antisymm (le g) (by simpa only [inv] using le (reflectOutput g))

theorem bdeg_reflectInput (f : Promise (Cube ι)) : bdeg (reflectInput f) = bdeg f := by
  have le (q : Promise (Cube ι)) : bdeg (reflectInput q) ≤ bdeg q := by
    obtain ⟨p,d,u,v⟩ := optimal (ordinary ι) q
    let flip : Cube ι → Cube ι := fun s i => !s i
    have t := d.subst (y := (ordinary ι).coord) (a := 1) flip (by
      intro i
      simpa only [Bits.coord, ordinary, id_eq, bit, flip, sign_not] using
        (Deg.var (x := (ordinary ι).coord) i).neg)
    rw [mul_one] at t
    exact minimum (p := fun s => p (flip s)) ⟨t, fun s => u _, fun s => v (flip s)⟩
  have inv : reflectInput (reflectInput f) = f := by funext s; simp [reflectInput]
  exact le_antisymm (le f) (by simpa only [inv] using le (reflectInput f))

/-- Negating every legal block output and complementing the outer input cancel,
including on inputs where some inner promise is undefined. -/
theorem composition_reflect {J : ι → Type} (f : Promise (Cube ι))
    (g : (i : ι) → Promise (Cube (J i))) :
    composition (reflectInput f) (fun i => reflectOutput (g i)) = composition f g := by
  funext x
  rw [composition]
  split
  · rename_i h
    exact (Spectral.complete_value f (g := g) (x := x) (z := fun i => !h.choose i)
      (fun i => (reflectOutput_value _ _ _).mp (h.choose_spec i))).symm
  · rename_i h
    rw [composition]
    split
    · rename_i e
      apply (h ⟨fun i => !e.choose i, ?_⟩).elim
      intro i
      simp only [reflectOutput, e.choose_spec i, Option.map_some]
    · rfl

variable {N a c : ℕ} {J : Fin N → Type} [∀ i, Fintype (J i)]

private theorem reflected_card (s : Cube (Fin N)) :
    (sites (fun i => !s i)).card = N - (sites s).card := by
  have e : sites (fun i => !s i) = (sites s)ᶜ := by ext i; simp [sites]
  rw [e, card_compl, Fintype.card_fin]

/-- Reflect an opposite pair of layers, retaining the individual inner costs
and the exact degree of the full composition. -/
theorem reflect_layers {b : Bool} (f : Promise (Cube (Fin N)))
    (g : (i : Fin N) → Promise (Cube (J i))) (hac : a < c) (hc : c ≤ N)
    (ha : ∀ s, (sites s).card = a → f s = some b)
    (hC : ∀ s, (sites s).card = c → f s = some (!b)) :
    ∃ (f' : Promise (Cube (Fin N))) (g' : (i : Fin N) → Promise (Cube (J i))) (b' : Bool),
      (∀ i, bdeg (g' i) = bdeg (g i)) ∧
      degree (blocks J) (composition f' g') = degree (blocks J) (composition f g) ∧
      (∀ s, (sites s).card = N-c → f' s = some b') ∧
      (∀ s, (sites s).card = N-a → f' s = some (!b')) := by
  refine ⟨reflectInput f, fun i => reflectOutput (g i), !b, fun i => bdeg_reflectOutput _,
    congrArg (degree (blocks J)) (composition_reflect f g), ?_, ?_⟩
  · intro s hs
    apply hC (fun i => !s i)
    rw [reflected_card, hs, Nat.sub_sub_self hc]
  · intro s hs
    rw [Bool.not_not]
    apply ha (fun i => !s i)
    rw [reflected_card, hs, Nat.sub_sub_self (hac.le.trans hc)]

#check attain_of_bdeg_pos
#print axioms attain_of_bdeg_pos
#check bdeg_reflectOutput
#print axioms bdeg_reflectOutput
#check bdeg_reflectInput
#print axioms bdeg_reflectInput
#check composition_reflect
#print axioms composition_reflect
#check reflect_layers
#print axioms reflect_layers
end PartialComposition.Weighted
