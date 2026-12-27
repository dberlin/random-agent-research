module

public import Thm6S_Forms

/-!
# Theorem 6: degree of general affine-input gates

Both address and table variables may occur in every pin. Expand a truth table
as a sum of point indicators and reduce products using `u² = u` on bits.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup.Thm6.AffineXor

open Finset Thm6S
open scoped Classical

noncomputable section

variable {a z M k d e : ℕ}

/-- One arbitrary Boolean rule on at most `k+1` joint affine forms. -/
structure Gate (a M k : ℕ) where
  arity : ℕ
  bound : arity ≤ k + 1
  pin : Fin arity → (Vec a × Vec M →ᵃ[ZMod 2] ZMod 2)
  truth : Vec arity → ZMod 2

/-- The affine layers are composed into the pins. Output addition is XOR. -/
structure Network (a M k : ℕ) where
  size : ℕ
  gate : Fin size → Gate a M k

def Gate.bit (G : Gate a M k) (x : Vec a) (y : Vec M) : ZMod 2 :=
  G.truth fun i => G.pin i (x, y)

def Network.bit (C : Network a M k) (x : Vec a) (y : Vec M) : ZMod 2 :=
  ∑ i, (C.gate i).bit x y

/-- Sums of squarefree monomials, with a joint bound on the two supports. -/
inductive JointDegree (d : ℕ) : (Vec z → Vec M → ZMod 2) → Prop where
  | mono (u : Finset (Fin z)) (v : Finset (Fin M)) (c : ZMod 2)
      (h : u.card + v.card ≤ d) :
      JointDegree d (fun x y => c * (∏ i ∈ u, x i) * ∏ j ∈ v, y j)
  | add {f g} : JointDegree d f → JointDegree d g → JointDegree d (f + g)

namespace JointDegree

variable {f g : Vec z → Vec M → ZMod 2}

theorem const (c : ZMod 2) : JointDegree d (fun _ : Vec z => fun _ : Vec M => c) := by
  simpa using (mono (d := d) (z := z) (M := M) ∅ ∅ c (by simp))

theorem sum {ι : Type*} (s : Finset ι) (F : ι → Vec z → Vec M → ZMod 2)
    (h : ∀ i ∈ s, JointDegree d (F i)) : JointDegree d (∑ i ∈ s, F i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact const 0
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

private theorem union_prod (u v : Finset (Fin z)) (x : Vec z) :
    (∏ i ∈ u ∪ v, x i) = (∏ i ∈ u, x i) * ∏ i ∈ v, x i := by
  by_cases h : ∃ i ∈ u ∩ v, x i = 0
  · obtain ⟨i, hi, hx⟩ := h
    have hu := (mem_inter.mp hi).1
    rw [prod_eq_zero (mem_union_left v hu) hx, prod_eq_zero hu hx, zero_mul]
  · have ho : (∏ i ∈ u ∩ v, x i) = 1 := prod_eq_one fun i hi =>
      (zmod2_cases _).resolve_left (fun hx => h ⟨i, hi, hx⟩)
    rw [← prod_union_inter, ho, mul_one]

theorem mul (hf : JointDegree d f) (hg : JointDegree e g) : JointDegree (d + e) (f * g) := by
  induction hf with
  | add _ _ ih₁ ih₂ => rw [add_mul]; exact ih₁.add ih₂
  | mono u v c h =>
    induction hg with
    | add _ _ ih₁ ih₂ => rw [mul_add]; exact ih₁.add ih₂
    | mono u' v' c' h' =>
      have H := mono (d := d + e) (u ∪ u') (v ∪ v') (c * c') (by
        have := card_union_le u u'
        have := card_union_le v v'
        omega)
      convert H using 1
      funext x y
      simp only [Pi.mul_apply, union_prod]
      ring

theorem prod {ι : Type*} (s : Finset ι) (F : ι → Vec z → Vec M → ZMod 2)
    (h : ∀ i, JointDegree 1 (F i)) : JointDegree s.card (∏ i ∈ s, F i) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact const 1
  | insert i s hi ih =>
    rw [prod_insert hi, card_insert_of_notMem hi, mul_comm]
    exact ih.mul (h i)

private theorem linear (A : Vec z →ₗ[ZMod 2] ZMod 2) (B : Vec M →ₗ[ZMod 2] ZMod 2) :
    JointDegree 1 (fun x y => A x + B y) := by
  have expand {n : ℕ} (D : Vec n →ₗ[ZMod 2] ZMod 2) (x : Vec n) :
      D x = ∑ i, D (Pi.single i 1) * x i := by
    conv_lhs => rw [pi_eq_sum_univ' x, map_sum]
    simp only [map_smul, smul_eq_mul, mul_comm]
  have ha := sum univ (fun i x (_ : Vec M) => A (Pi.single i 1) * x i) (d := 1) (z := z)
    (fun i _ => by simpa using
      (mono (M := M) (d := 1) {i} ∅ (A (Pi.single i 1)) (by simp)))
  have hb := sum univ (fun j (_ : Vec z) y => B (Pi.single j 1) * y j) (d := 1) (M := M)
    (fun j _ => by simpa using
      (mono (z := z) (d := 1) ∅ {j} (B (Pi.single j 1)) (by simp)))
  convert ha.add hb using 1
  funext x y
  rw [expand A x, expand B y]
  simp

private theorem affine (D : Vec z →ᵃ[ZMod 2] Vec a)
    (p : Vec a × Vec M →ᵃ[ZMod 2] ZMod 2) :
    JointDegree 1 (fun x y => p (D x, y)) := by
  let A := (p.linear.comp (LinearMap.inl (ZMod 2) (Vec a) (Vec M))).comp D.linear
  let B := p.linear.comp (LinearMap.inr (ZMod 2) (Vec a) (Vec M))
  convert (linear A B).add (const (p (D 0, 0))) using 1
  funext x y
  change p (D x, y) = p.linear (D.linear x, 0) + p.linear (0, y) + p (D 0, 0)
  have hd : D.linear x + D 0 = D x := by
    simpa only [vadd_eq_add, add_zero] using (D.map_vadd 0 x).symm
  rw [← map_add]
  simpa only [vadd_eq_add, Prod.mk_add_mk, add_zero, zero_add, hd] using
    p.map_vadd (D 0, 0) ((D.linear x, (0 : Vec M)) + ((0 : Vec a), y))

private theorem indicator {r : ℕ} (b t : Vec r) :
    (∏ i, (1 + b i + t i)) = if t = b then 1 else 0 := by
  split_ifs with h
  · subst t
    apply prod_eq_one
    intro i _
    generalize b i = w
    revert w; decide
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    refine prod_eq_zero (mem_univ i) ?_
    have hbit : ∀ u v : ZMod 2, u ≠ v → 1 + v + u = 0 := by decide
    exact hbit _ _ hi

theorem gate (G : Gate a M k) (D : Vec z →ᵃ[ZMod 2] Vec a) :
    JointDegree (k + 1) (fun x y => G.bit (D x) y) := by
  let F := fun (b : Vec G.arity) (i : Fin G.arity) (x : Vec z) (y : Vec M) =>
    1 + b i + G.pin i (D x, y)
  have H (b : Vec G.arity) : JointDegree (k + 1)
      ((fun (_ : Vec z) (_ : Vec M) => G.truth b) * ∏ i, F b i) := by
    have hp := prod univ (F b) fun i => (const (1 + b i)).add (affine D (G.pin i))
    rw [card_univ, Fintype.card_fin] at hp
    have h := (const (d := k + 1 - G.arity) (G.truth b)).mul hp
    rwa [Nat.sub_add_cancel G.bound] at h
  convert sum univ (fun b => (fun (_ : Vec z) (_ : Vec M) => G.truth b) * ∏ i, F b i)
    (fun b _ => H b) using 1
  funext x y
  have h (b : Vec G.arity) := indicator b (fun i => G.pin i (D x, y))
  simp [F, Gate.bit, h]

end JointDegree

/-- Restriction to any affine address chart preserves the joint bound. -/
theorem Network.degree (C : Network a M k) (D : Vec z →ᵃ[ZMod 2] Vec a) :
    JointDegree (k + 1) (fun x y => C.bit (D x) y) := by
  convert JointDegree.sum univ (fun i x y => (C.gate i).bit (D x) y)
    (fun i _ => JointDegree.gate _ _) using 1
  funext x y
  simp [Network.bit]

#print axioms Network.degree

end

end SelectiveLookup.Thm6.AffineXor
