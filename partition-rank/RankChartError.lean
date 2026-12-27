module

public import RankChart
public import RankRecover
public import RankContract
public import RankDiagonal

@[expose] public section
noncomputable section
namespace PartitionRank.Chart
open Classical Finset MvPolynomial Contract

abbrev Axis (k : ℕ) := Option (Fin k)
abbrev P (k : ℕ) (X F : Type*) [Field F] := MvPolynomial (Axis k × X) F

def axes (k : ℕ) := (univ : Finset (Fin k)).toList.map some

def free {k : ℕ} {X F : Type*} [Field F] (i : Fin k) (x : X) : P k X F :=
  MvPolynomial.X (some i,x)

variable {k : ℕ} {J X F : Type*} [Field F] [Fintype X]

def diag (D : (Slot (Fin k) → X) → F) (x : Axis k → X) := D (insertSelector x (x none))

def entry (D : (Slot (Fin k) → X) → F) (z : Fin k → X → P k X F) (a : X) :=
  ∑ y : Fin k → X, MvPolynomial.C (D (put a a y)) * ∏ i, z i (y i)

def row (D : (Slot (Fin k) → X) → F) (z : Fin k → X → P k X F) (x : Axis k → X) :=
  eval 0 ((polynomialDirections (Axis k) X F).mixed (axes k) x (entry D z (x none)))

variable [Fintype J] {E : System k J X F} {allow : (Fin k → Set X) → Prop}
variable (G : Frame E allow) {z : Fin k → X → P k X F}

theorem Frame.at_zero (hz : G.At MvPolynomial.C free z) : (fun i x => eval 0 (z i x)) = G.z := by
  have e : (eval (0 : Axis k × X → F)).comp MvPolynomial.C = RingHom.id F := by ext; simp
  have h := G.natural hz (eval 0)
  rw [e,show (fun (i : Fin k) (x : X) => eval 0 (free i x : P k X F)) = 0 by
    ext; simp [free]] at h
  exact G.unique h G.origin

def Frame.delta (z : Fin k → X → P k X F) (j : Σ i, Option (Fin (G.B i).n)) : P k X F :=
  match j with
  | ⟨i,none⟩ => MvPolynomial.C (G.unitInv i) * ((G.B i).mat (E.M MvPolynomial.C z i)).det - 1
  | ⟨i,some a⟩ => z i ((G.B i).v a) - G.shift MvPolynomial.C free i ((G.B i).v a)

theorem Frame.delta_zero (hz : G.At MvPolynomial.C free z) (j : Σ i, Option (Fin (G.B i).n)) :
    eval 0 (G.delta z j) = 0 := by
  have e : (eval (0 : Axis k × X → F)).comp MvPolynomial.C = RingHom.id F := by ext; simp
  have origin (i : Fin k) (x : X) : eval 0 (z i x) = G.z i x :=
    congrFun (congrFun (G.at_zero hz) i) x
  rcases j with ⟨i,_|a⟩
  · simp only [Frame.delta,map_sub,map_mul,map_one,eval_C,Block.natural_mat,E.natural,e,
      origin,Frame.unitInv,inv_mul_cancel₀ (G.unit i),sub_self]
  · rw [Frame.delta,map_sub,origin]; simp [Frame.shift,free]

theorem Frame.near (hz : G.At MvPolynomial.C free z) (i : Fin k) (x : X) :
    Congruent (G.delta z) (z i x) (G.shift MvPolynomial.C free i x) := by
  by_cases hv : ∃ a, (G.B i).v a = x
  · obtain ⟨a,rfl⟩ := hv
    exact Congruent.generator (j := ⟨i,some a⟩) rfl
  push Not at hv
  have e : z i x = (MvPolynomial.C (G.unitInv i) * ((G.B i).mat (E.M MvPolynomial.C z i)).det) * G.shift MvPolynomial.C free i x := by
    conv => lhs; rw [hz i]
    simp [Block.adjust,hv]
  have h : Congruent (G.delta z) (MvPolynomial.C (G.unitInv i) * ((G.B i).mat (E.M MvPolynomial.C z i)).det) 1 :=
    Congruent.generator (j := ⟨i,none⟩) rfl
  rw [e]
  simpa only [one_mul] using h.mul (Congruent.refl _ (G.shift MvPolynomial.C free i x))

theorem Frame.recover (D : (Slot (Fin k) → X) → F) (x : Axis k → X) :
    row D (G.shift MvPolynomial.C free) x = diag D x := by
  let d := polynomialDirections (Axis k) X F
  have slope (i : Fin k) (a : X) (j : Fin k) (b : X) :
      d.D (some i) a (G.shift MvPolynomial.C free j b) = if i = j ∧ a = b then 1 else 0 := by
    simp [d,polynomialDirections,Frame.shift,free,pderiv_X,Pi.single_apply,eq_comm]
  let w (y : Fin k → X) : P k X F := MvPolynomial.C (D (put (x none) (x none) y))
  have hc (y : Fin k → X) (i : Fin k) (a : X) : d.D (some i) a (w y) = 0 := pderiv_C
  have h := d.extract_sum some (G.shift MvPolynomial.C free) slope univ.toList (Finset.nodup_toList _)
    (fun i => by simp) x w hc
  have eq : put (x none) (x none) (x ∘ some) = insertSelector x (x none) := by
    funext i; rcases i with (_|_|i) <;> rfl
  change eval 0 (d.mixed (univ.toList.map some) x (∑ y, w y * ∏ i, G.shift MvPolynomial.C free i (y i))) = _
  rw [h]
  simp only [w,eq,diag,eval_C]

/-- Clearing each pivot costs one additional scalar generator; the others
are indexed by the actual pivot columns, not all the available labels. -/
theorem Frame.error (hz : G.At MvPolynomial.C free z) (D : (Slot (Fin k) → X) → F) :
    Cost (diag D - row D z) (k * (Fintype.card J + 1) * (2^k-1)) := by
  have diff (x : Axis k → X) :
      Congruent (G.delta z) (entry D z (x none)) (entry D (G.shift MvPolynomial.C free) (x none)) :=
    Congruent.sum univ fun y _ => (Congruent.refl _ _).mul
      (Congruent.prod univ fun i _ => G.near hz i (y i))
  have static (v : Fin k → X → P k X F) : On ({none} : Set (Axis k))
      (fun x => entry D v (x none)) := fun _ _ e => congrArg (entry D v) (e _ rfl)
  have nodup : (axes k).Nodup := List.Nodup.map (fun _ _ h => Option.some.inj h)
    (Finset.nodup_toList _)
  have fresh (i : Axis k) (hi : i ∈ axes k) : i ∉ ({none} : Set (Axis k)) := by
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    simp
  have h := Congruent.mixed_cost (polynomialDirections (Axis k) X F) (eval 0)
    (axes k) nodup (Set.singleton_nonempty none) fresh (static z) (static _)
    (G.delta_zero hz) diff
  have le : Fintype.card (Σ i, Option (Fin (G.B i).n)) ≤ k * (Fintype.card J + 1) := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_option,Fintype.card_fin]
    simpa using sum_le_sum (s := univ) (fun i _ => Nat.add_le_add_right (G.size i) 1)
  have len : (axes k).length = k := by simp [axes]
  rw [len] at h
  have eq : diag D - row D z = -(row D z - row D (G.shift MvPolynomial.C free)) := by
    rw [neg_sub,show row D (G.shift MvPolynomial.C free) = diag D from funext (G.recover D)]
  rw [eq]
  exact h.neg.mono (Nat.mul_le_mul_right _ le)

end PartitionRank.Chart
end
