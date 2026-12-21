import Mathlib
import Local
import Upper

/-!
# Standard depth-three circuits are circuits of the permissive model

`Circuit3 m ι` is the usual model: three strictly layered layers of nonzero `MOD_m` gates on
Boolean inputs, in the gate convention of `Circuit4` (`Upper.lean`): parallel wires and wires
from the constant one are allowed and counted.  `Circuit3.exists_toG` shows that every such
circuit is a circuit of the permissive model `GCircuit` of `Local.lean` whose input wires each
read at most one input position, with the same output and the same number of wires.  Hence
every lower bound for `GCircuit` with `Local 1` holds for standard depth-three circuits.
-/

namespace DepthThree

open Finset

/-- A strictly layered circuit of three layers of nonzero `MOD_m` gates on Boolean inputs
indexed by `ι`; the third layer is the single output gate. -/
structure Circuit3 (m : ℕ) (ι : Type) [Fintype ι] where
  β₁ : Type
  β₂ : Type
  [f₁ : Fintype β₁]
  [f₂ : Fintype β₂]
  L₁ : ModLayer m ι β₁
  L₂ : ModLayer m β₁ β₂
  L₃ : ModLayer m β₂ Unit

attribute [instance] Circuit3.f₁ Circuit3.f₂

/-- Output bit. -/
def Circuit3.out {m : ℕ} {ι : Type} [Fintype ι] (C : Circuit3 m ι) (y : ι → Bool) : Bool :=
  C.L₃.eval (C.L₂.eval (C.L₁.eval y)) ()

/-- Number of wires, with multiplicity, constant pins included. -/
def Circuit3.wires {m : ℕ} {ι : Type} [Fintype ι] (C : Circuit3 m ι) : ℕ :=
  C.L₁.wires + C.L₂.wires + C.L₃.wires

/-! ### Circuits of the permissive model with arbitrary finite index types -/

/-- The data of a `GCircuit`, with gates and wires indexed by arbitrary types. -/
structure FCircuit (m : ℕ) (Ω B M IW BW MW : Type) where
  iwDst : IW → B ⊕ M ⊕ Unit
  iwFn : IW → Ω → ZMod m
  bwSrc : BW → B
  bwDst : BW → M ⊕ Unit
  bwFn : BW → ZMod m → ZMod m
  mwSrc : MW → M
  mwFn : MW → ZMod m → ZMod m
  offset : ZMod m
  negate : Bool

namespace FCircuit

variable {m : ℕ} {Ω B M IW BW MW : Type}

open Classical in
/-- Residue of a bottom gate. -/
noncomputable def botRes [Fintype IW] (F : FCircuit m Ω B M IW BW MW) (ω : Ω) (j : B) : ZMod m :=
  ∑ e : IW, if F.iwDst e = Sum.inl j then F.iwFn e ω else 0

open Classical in
/-- Residue of a middle gate. -/
noncomputable def midRes [Fintype IW] [Fintype BW] (F : FCircuit m Ω B M IW BW MW) (ω : Ω)
    (v : M) : ZMod m :=
  (∑ e : IW, if F.iwDst e = Sum.inr (Sum.inl v) then F.iwFn e ω else 0) +
    ∑ e : BW, if F.bwDst e = Sum.inl v then F.bwFn e (F.botRes ω (F.bwSrc e)) else 0

open Classical in
/-- Residue of the top gate, including the offset. -/
noncomputable def topRes [Fintype IW] [Fintype BW] [Fintype MW] (F : FCircuit m Ω B M IW BW MW)
    (ω : Ω) : ZMod m :=
  (∑ e : IW, if F.iwDst e = Sum.inr (Sum.inr ()) then F.iwFn e ω else 0) +
    (∑ e : BW, if F.bwDst e = Sum.inr () then F.bwFn e (F.botRes ω (F.bwSrc e)) else 0) +
    F.offset + ∑ e : MW, F.mwFn e (F.midRes ω (F.mwSrc e))

/-- Number the gates and wires. -/
noncomputable def toG [Fintype B] [Fintype M] [Fintype IW] [Fintype BW] [Fintype MW]
    (F : FCircuit m Ω B M IW BW MW) : GCircuit m Ω where
  nB := Fintype.card B
  nM := Fintype.card M
  nIW := Fintype.card IW
  nBW := Fintype.card BW
  nMW := Fintype.card MW
  iwDst := fun e => Sum.map (Fintype.equivFin B) (Sum.map (Fintype.equivFin M) id)
    (F.iwDst ((Fintype.equivFin IW).symm e))
  iwFn := fun e => F.iwFn ((Fintype.equivFin IW).symm e)
  bwSrc := fun e => Fintype.equivFin B (F.bwSrc ((Fintype.equivFin BW).symm e))
  bwDst := fun e => Sum.map (Fintype.equivFin M) id (F.bwDst ((Fintype.equivFin BW).symm e))
  bwFn := fun e => F.bwFn ((Fintype.equivFin BW).symm e)
  mwSrc := fun e => Fintype.equivFin M (F.mwSrc ((Fintype.equivFin MW).symm e))
  mwFn := fun e => F.mwFn ((Fintype.equivFin MW).symm e)
  offset := F.offset
  negate := F.negate

variable [Fintype B] [Fintype M] [Fintype IW] [Fintype BW] [Fintype MW]

theorem toG_botRes (F : FCircuit m Ω B M IW BW MW) (ω : Ω) (j : B) :
    F.toG.botRes ω (Fintype.equivFin B j) = F.botRes ω j := by
  classical
  unfold GCircuit.botRes FCircuit.botRes
  refine Fintype.sum_equiv (Fintype.equivFin IW).symm _ _ (fun e => ?_)
  refine if_congr ?_ rfl rfl
  show Sum.map (Fintype.equivFin B) (Sum.map (Fintype.equivFin M) id)
    (F.iwDst ((Fintype.equivFin IW).symm e)) = Sum.inl (Fintype.equivFin B j) ↔ _
  generalize F.iwDst ((Fintype.equivFin IW).symm e) = x
  rcases x with b | c | u <;> simp

theorem toG_midRes (F : FCircuit m Ω B M IW BW MW) (ω : Ω) (v : M) :
    F.toG.midRes ω (Fintype.equivFin M v) = F.midRes ω v := by
  classical
  unfold GCircuit.midRes FCircuit.midRes
  congr 1
  · refine Fintype.sum_equiv (Fintype.equivFin IW).symm _ _ (fun e => ?_)
    refine if_congr ?_ rfl rfl
    show Sum.map (Fintype.equivFin B) (Sum.map (Fintype.equivFin M) id)
      (F.iwDst ((Fintype.equivFin IW).symm e)) = Sum.inr (Sum.inl (Fintype.equivFin M v)) ↔ _
    generalize F.iwDst ((Fintype.equivFin IW).symm e) = x
    rcases x with b | c | u <;> simp
  · refine Fintype.sum_equiv (Fintype.equivFin BW).symm _ _ (fun e => ?_)
    refine if_congr ?_ ?_ rfl
    · show Sum.map (Fintype.equivFin M) id (F.bwDst ((Fintype.equivFin BW).symm e)) =
        Sum.inl (Fintype.equivFin M v) ↔ _
      generalize F.bwDst ((Fintype.equivFin BW).symm e) = x
      rcases x with c | u <;> simp
    · show F.bwFn _ (F.toG.botRes ω (Fintype.equivFin B (F.bwSrc _))) = _
      rw [toG_botRes]

theorem toG_topRes (F : FCircuit m Ω B M IW BW MW) (ω : Ω) :
    F.toG.topRes ω = F.topRes ω := by
  classical
  have hA : (∑ e : Fin F.toG.nIW,
      if F.toG.iwDst e = Sum.inr (Sum.inr ()) then F.toG.iwFn e ω else 0) =
      ∑ e : IW, if F.iwDst e = Sum.inr (Sum.inr ()) then F.iwFn e ω else 0 := by
    refine Fintype.sum_equiv (Fintype.equivFin IW).symm _ _ (fun e => ?_)
    refine if_congr ?_ rfl rfl
    show Sum.map (Fintype.equivFin B) (Sum.map (Fintype.equivFin M) id)
      (F.iwDst ((Fintype.equivFin IW).symm e)) = Sum.inr (Sum.inr ()) ↔ _
    generalize F.iwDst ((Fintype.equivFin IW).symm e) = x
    rcases x with b | c | u <;> simp
  have hB : (∑ e : Fin F.toG.nBW,
      if F.toG.bwDst e = Sum.inr () then F.toG.bwFn e (F.toG.botRes ω (F.toG.bwSrc e)) else 0) =
      ∑ e : BW, if F.bwDst e = Sum.inr () then F.bwFn e (F.botRes ω (F.bwSrc e)) else 0 := by
    refine Fintype.sum_equiv (Fintype.equivFin BW).symm _ _ (fun e => ?_)
    refine if_congr ?_ ?_ rfl
    · show Sum.map (Fintype.equivFin M) id (F.bwDst ((Fintype.equivFin BW).symm e)) =
        Sum.inr () ↔ _
      generalize F.bwDst ((Fintype.equivFin BW).symm e) = x
      rcases x with c | u <;> simp
    · show F.bwFn _ (F.toG.botRes ω (Fintype.equivFin B (F.bwSrc _))) = _
      rw [toG_botRes]
  have hS : (∑ e : Fin F.toG.nMW, F.toG.mwFn e (F.toG.midRes ω (F.toG.mwSrc e))) =
      ∑ e : MW, F.mwFn e (F.midRes ω (F.mwSrc e)) := by
    refine Fintype.sum_equiv (Fintype.equivFin MW).symm _ _ (fun e => ?_)
    show F.mwFn _ (F.toG.midRes ω (Fintype.equivFin M (F.mwSrc _))) = _
    rw [toG_midRes]
  unfold GCircuit.topRes GCircuit.topLow FCircuit.topRes
  rw [hA, hB, hS]
  rfl

end FCircuit

/-! ### Sums over wires grouped by their target -/

theorem sum_sigma_fiber {β : Type} [Fintype β] {W : β → Type} [∀ g, Fintype (W g)] {R : Type}
    [AddCommMonoid R] (j : β) (p : (Σ g, W g) → Prop) [DecidablePred p]
    (hp : ∀ x, p x ↔ x.1 = j) (val : (Σ g, W g) → R) :
    (∑ x, if p x then val x else 0) = ∑ c : W j, val ⟨j, c⟩ := by
  classical
  rw [Fintype.sum_sigma, Finset.sum_eq_single j]
  · exact Finset.sum_congr rfl (fun c _ => ite_eq_left ((hp _).2 rfl))
  · intro g _ hg
    exact Finset.sum_eq_zero (fun c _ => ite_eq_right (fun h => hg ((hp _).1 h)))
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem sum_ite_never {α R : Type} [Fintype α] [AddCommMonoid R] (p : α → Prop)
    [DecidablePred p] (hp : ∀ x, ¬ p x) (val : α → R) :
    (∑ x, if p x then val x else 0) = 0 :=
  Finset.sum_eq_zero (fun x _ => ite_eq_right (hp x))

theorem natCast_ne_zero_iff (m x : ℕ) : (x : ZMod m) ≠ 0 ↔ x % m ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]

/-- The value sent along a wire leaving a nonzero `MOD_m` gate. -/
theorem bit_natCast (m x : ℕ) :
    (if (x : ZMod m) = 0 then (0 : ZMod m) else 1) =
      if decide (x % m ≠ 0) = true then 1 else 0 := by
  by_cases h : x % m = 0
  · have h0 : (x : ZMod m) = 0 := not_not.1 (fun h' => (natCast_ne_zero_iff m x).1 h' h)
    simp [h, h0]
  · have h0 : (x : ZMod m) ≠ 0 := (natCast_ne_zero_iff m x).2 h
    simp [h, h0]

/-! ### The translation -/

section Translate

variable {m : ℕ} {ι : Type} [Fintype ι]

/-- Wires leaving the input: the wires into the first layer, and the constant pins of the three
layers. -/
abbrev Circuit3.IW (C : Circuit3 m ι) : Type :=
  (Σ g : C.β₁, Σ a : ι, Fin (C.L₁.mult g a)) ⊕ (Σ g : C.β₁, Fin (C.L₁.pins g)) ⊕
    (Σ g : C.β₂, Fin (C.L₂.pins g)) ⊕ Fin (C.L₃.pins ())

/-- Wires from the first layer to the second. -/
abbrev Circuit3.BW (C : Circuit3 m ι) : Type := Σ g : C.β₂, Σ a : C.β₁, Fin (C.L₂.mult g a)

/-- Wires from the second layer to the output gate. -/
abbrev Circuit3.MW (C : Circuit3 m ι) : Type := Σ a : C.β₂, Fin (C.L₃.mult () a)

/-- A standard circuit as a circuit of the permissive model. -/
def Circuit3.toF (C : Circuit3 m ι) : FCircuit m (ι → Bool) C.β₁ C.β₂ C.IW C.BW C.MW where
  iwDst := Sum.elim (fun x => Sum.inl x.1) (Sum.elim (fun x => Sum.inl x.1)
    (Sum.elim (fun x => Sum.inr (Sum.inl x.1)) (fun _ => Sum.inr (Sum.inr ()))))
  iwFn := Sum.elim (fun x y => if y x.2.1 = true then 1 else 0) (fun _ _ => 1)
  bwSrc := fun x => x.2.1
  bwDst := fun x => Sum.inl x.1
  bwFn := fun _ r => if r = 0 then 0 else 1
  mwSrc := fun x => x.1
  mwFn := fun _ r => if r = 0 then 0 else 1
  offset := 0
  negate := false

theorem Circuit3.toF_botRes (C : Circuit3 m ι) (y : ι → Bool) (g : C.β₁) :
    C.toF.botRes y g =
      (((∑ a, if y a = true then C.L₁.mult g a else 0) + C.L₁.pins g : ℕ) : ZMod m) := by
  classical
  have h1 : (∑ x : Σ g : C.β₁, Σ a : ι, Fin (C.L₁.mult g a),
      if C.toF.iwDst (Sum.inl x) = Sum.inl g then C.toF.iwFn (Sum.inl x) y else 0) =
      ∑ a, if y a = true then (C.L₁.mult g a : ZMod m) else 0 := by
    refine (sum_sigma_fiber g (fun x : Σ g : C.β₁, Σ a : ι, Fin (C.L₁.mult g a) =>
      C.toF.iwDst (Sum.inl x) = Sum.inl g) (fun x => Sum.inl_injective.eq_iff)
      (fun x => C.toF.iwFn (Sum.inl x) y)).trans ?_
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    show (∑ _c : Fin (C.L₁.mult g a), if y a = true then (1 : ZMod m) else 0) = _
    by_cases hy : y a = true <;> simp [hy]
  have h2 : (∑ x : Σ g : C.β₁, Fin (C.L₁.pins g),
      if C.toF.iwDst (Sum.inr (Sum.inl x)) = Sum.inl g then
        C.toF.iwFn (Sum.inr (Sum.inl x)) y else 0) = (C.L₁.pins g : ZMod m) := by
    refine (sum_sigma_fiber g (fun x : Σ g : C.β₁, Fin (C.L₁.pins g) =>
      C.toF.iwDst (Sum.inr (Sum.inl x)) = Sum.inl g) (fun x => Sum.inl_injective.eq_iff)
      (fun x => C.toF.iwFn (Sum.inr (Sum.inl x)) y)).trans ?_
    show (∑ _c : Fin (C.L₁.pins g), (1 : ZMod m)) = _
    simp
  have h3 : (∑ x : Σ g : C.β₂, Fin (C.L₂.pins g),
      if C.toF.iwDst (Sum.inr (Sum.inr (Sum.inl x))) = Sum.inl g then
        C.toF.iwFn (Sum.inr (Sum.inr (Sum.inl x))) y else 0) = 0 :=
    sum_ite_never _ (fun x h => by
      have h' : (Sum.inr (Sum.inl x.1) : C.β₁ ⊕ C.β₂ ⊕ Unit) = Sum.inl g := h
      simp at h') _
  have h4 : (∑ x : Fin (C.L₃.pins ()),
      if C.toF.iwDst (Sum.inr (Sum.inr (Sum.inr x))) = Sum.inl g then
        C.toF.iwFn (Sum.inr (Sum.inr (Sum.inr x))) y else 0) = 0 :=
    sum_ite_never _ (fun x h => by
      have h' : (Sum.inr (Sum.inr ()) : C.β₁ ⊕ C.β₂ ⊕ Unit) = Sum.inl g := h
      simp at h') _
  unfold FCircuit.botRes
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, h1, h2, h3, h4]
  simp only [add_zero, Nat.cast_add, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]

theorem Circuit3.toF_midRes (C : Circuit3 m ι) (y : ι → Bool) (v : C.β₂) :
    C.toF.midRes y v =
      (((∑ a, if C.L₁.eval y a = true then C.L₂.mult v a else 0) + C.L₂.pins v : ℕ) :
        ZMod m) := by
  classical
  have h1 : (∑ x : Σ g : C.β₁, Σ a : ι, Fin (C.L₁.mult g a),
      if C.toF.iwDst (Sum.inl x) = Sum.inr (Sum.inl v) then C.toF.iwFn (Sum.inl x) y else 0) =
      0 :=
    sum_ite_never _ (fun x h => by
      have h' : (Sum.inl x.1 : C.β₁ ⊕ C.β₂ ⊕ Unit) = Sum.inr (Sum.inl v) := h
      simp at h') _
  have h2 : (∑ x : Σ g : C.β₁, Fin (C.L₁.pins g),
      if C.toF.iwDst (Sum.inr (Sum.inl x)) = Sum.inr (Sum.inl v) then
        C.toF.iwFn (Sum.inr (Sum.inl x)) y else 0) = 0 :=
    sum_ite_never _ (fun x h => by
      have h' : (Sum.inl x.1 : C.β₁ ⊕ C.β₂ ⊕ Unit) = Sum.inr (Sum.inl v) := h
      simp at h') _
  have h3 : (∑ x : Σ g : C.β₂, Fin (C.L₂.pins g),
      if C.toF.iwDst (Sum.inr (Sum.inr (Sum.inl x))) = Sum.inr (Sum.inl v) then
        C.toF.iwFn (Sum.inr (Sum.inr (Sum.inl x))) y else 0) = (C.L₂.pins v : ZMod m) := by
    refine (sum_sigma_fiber v (fun x : Σ g : C.β₂, Fin (C.L₂.pins g) =>
      C.toF.iwDst (Sum.inr (Sum.inr (Sum.inl x))) = Sum.inr (Sum.inl v))
      (fun x => (Sum.inr_injective.comp Sum.inl_injective).eq_iff)
      (fun x => C.toF.iwFn (Sum.inr (Sum.inr (Sum.inl x))) y)).trans ?_
    show (∑ _c : Fin (C.L₂.pins v), (1 : ZMod m)) = _
    simp
  have h4 : (∑ x : Fin (C.L₃.pins ()),
      if C.toF.iwDst (Sum.inr (Sum.inr (Sum.inr x))) = Sum.inr (Sum.inl v) then
        C.toF.iwFn (Sum.inr (Sum.inr (Sum.inr x))) y else 0) = 0 :=
    sum_ite_never _ (fun x h => by
      have h' : (Sum.inr (Sum.inr ()) : C.β₁ ⊕ C.β₂ ⊕ Unit) = Sum.inr (Sum.inl v) := h
      simp at h') _
  have h5 : (∑ x : C.BW,
      if C.toF.bwDst x = Sum.inl v then C.toF.bwFn x (C.toF.botRes y (C.toF.bwSrc x)) else 0) =
      ∑ a, if C.L₁.eval y a = true then (C.L₂.mult v a : ZMod m) else 0 := by
    refine (sum_sigma_fiber v (fun x : Σ g : C.β₂, Σ a : C.β₁, Fin (C.L₂.mult g a) =>
      C.toF.bwDst x = Sum.inl v) (fun x => Sum.inl_injective.eq_iff)
      (fun x => C.toF.bwFn x (C.toF.botRes y (C.toF.bwSrc x)))).trans ?_
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    show (∑ _c : Fin (C.L₂.mult v a),
      if C.toF.botRes y a = 0 then (0 : ZMod m) else 1) = _
    rw [C.toF_botRes, bit_natCast]
    unfold ModLayer.eval
    split_ifs <;> simp
  unfold FCircuit.midRes
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, h1, h2, h3, h4, h5]
  simp only [add_zero, zero_add, Nat.cast_add, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
  rw [add_comm]

theorem Circuit3.toF_topRes (C : Circuit3 m ι) (y : ι → Bool) :
    C.toF.topRes y =
      (((∑ a, if C.L₂.eval (C.L₁.eval y) a = true then C.L₃.mult () a else 0) +
        C.L₃.pins () : ℕ) : ZMod m) := by
  classical
  have h1 : (∑ x : Σ g : C.β₁, Σ a : ι, Fin (C.L₁.mult g a),
      if C.toF.iwDst (Sum.inl x) = Sum.inr (Sum.inr ()) then C.toF.iwFn (Sum.inl x) y else 0) =
      0 :=
    sum_ite_never _ (fun x h => by
      have h' : (Sum.inl x.1 : C.β₁ ⊕ C.β₂ ⊕ Unit) = Sum.inr (Sum.inr ()) := h
      simp at h') _
  have h2 : (∑ x : Σ g : C.β₁, Fin (C.L₁.pins g),
      if C.toF.iwDst (Sum.inr (Sum.inl x)) = Sum.inr (Sum.inr ()) then
        C.toF.iwFn (Sum.inr (Sum.inl x)) y else 0) = 0 :=
    sum_ite_never _ (fun x h => by
      have h' : (Sum.inl x.1 : C.β₁ ⊕ C.β₂ ⊕ Unit) = Sum.inr (Sum.inr ()) := h
      simp at h') _
  have h3 : (∑ x : Σ g : C.β₂, Fin (C.L₂.pins g),
      if C.toF.iwDst (Sum.inr (Sum.inr (Sum.inl x))) = Sum.inr (Sum.inr ()) then
        C.toF.iwFn (Sum.inr (Sum.inr (Sum.inl x))) y else 0) = 0 :=
    sum_ite_never _ (fun x h => by
      have h' : (Sum.inr (Sum.inl x.1) : C.β₁ ⊕ C.β₂ ⊕ Unit) = Sum.inr (Sum.inr ()) := h
      simp at h') _
  have h4 : (∑ x : Fin (C.L₃.pins ()),
      if C.toF.iwDst (Sum.inr (Sum.inr (Sum.inr x))) = Sum.inr (Sum.inr ()) then
        C.toF.iwFn (Sum.inr (Sum.inr (Sum.inr x))) y else 0) = (C.L₃.pins () : ZMod m) := by
    have e : ∀ x : Fin (C.L₃.pins ()),
        (if C.toF.iwDst (Sum.inr (Sum.inr (Sum.inr x))) = Sum.inr (Sum.inr ()) then
          C.toF.iwFn (Sum.inr (Sum.inr (Sum.inr x))) y else 0) = 1 :=
      fun x => ite_eq_left rfl
    rw [Finset.sum_congr rfl (fun x _ => e x)]
    simp
  have h5 : (∑ x : C.BW,
      if C.toF.bwDst x = Sum.inr () then C.toF.bwFn x (C.toF.botRes y (C.toF.bwSrc x)) else 0) =
      0 :=
    sum_ite_never _ (fun x h => by
      have h' : (Sum.inl x.1 : C.β₂ ⊕ Unit) = Sum.inr () := h
      simp at h') _
  have h6 : (∑ x : C.MW, C.toF.mwFn x (C.toF.midRes y (C.toF.mwSrc x))) =
      ∑ a, if C.L₂.eval (C.L₁.eval y) a = true then (C.L₃.mult () a : ZMod m) else 0 := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    show (∑ _c : Fin (C.L₃.mult () a),
      if C.toF.midRes y a = 0 then (0 : ZMod m) else 1) = _
    rw [C.toF_midRes, bit_natCast]
    unfold ModLayer.eval
    split_ifs <;> simp
  have h7 : C.toF.offset = 0 := rfl
  unfold FCircuit.topRes
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, h1, h2, h3, h4, h5, h6,
    h7]
  simp only [add_zero, zero_add, Nat.cast_add, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
  rw [add_comm]

theorem Circuit3.card_wires (C : Circuit3 m ι) :
    Fintype.card C.IW + Fintype.card C.BW + Fintype.card C.MW = C.wires := by
  unfold Circuit3.wires ModLayer.wires
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Finset.sum_add_distrib,
    Finset.univ_unique, Finset.sum_singleton]
  have e : (default : Unit) = () := rfl
  rw [e]
  omega

/-- Every standard depth-three circuit is a circuit of the permissive model with 1-local input
wires, the same output and at most as many wires (in fact exactly as many). -/
theorem Circuit3.exists_toG (C : Circuit3 m ι) :
    ∃ Γ : GCircuit m (ι → Bool), Γ.Local 1 ∧ Γ.wires ≤ C.wires ∧ ∀ y, Γ.out y = C.out y := by
  refine ⟨C.toF.toG, ?_, ?_, ?_⟩
  · intro e
    show ∃ P : Finset ι, P.card ≤ 1 ∧ ∀ w w' : ι → Bool, (∀ p ∈ P, w p = w' p) →
      C.toF.iwFn ((Fintype.equivFin C.IW).symm e) w =
        C.toF.iwFn ((Fintype.equivFin C.IW).symm e) w'
    generalize (Fintype.equivFin C.IW).symm e = e'
    rcases e' with x | x
    · refine ⟨{x.2.1}, by simp, fun w w' h => ?_⟩
      show (if w x.2.1 = true then (1 : ZMod m) else 0) = if w' x.2.1 = true then 1 else 0
      rw [h _ (Finset.mem_singleton_self _)]
    · exact ⟨∅, by simp, fun w w' _ => rfl⟩
  · exact le_of_eq C.card_wires
  · intro y
    show xor false (decide (C.toF.toG.topRes y ≠ 0)) = _
    rw [FCircuit.toG_topRes, C.toF_topRes, Bool.false_xor]
    unfold Circuit3.out ModLayer.eval
    exact decide_eq_decide.2 (natCast_ne_zero_iff m _)

end Translate

end DepthThree

#print axioms DepthThree.Circuit3.exists_toG
