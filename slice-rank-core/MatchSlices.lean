module

public import MatchTensor
public import MatchUpper

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular.MonomialCover.Design
open Classical Finset

variable {r t b : ℕ} {U G D J F : Type} [Field F] (P : Design r t U G D)
  {R : Set (Pattern (Option (Fin r)))}

/-- Delete one label in every output group. For a basis vector this removes
only one nonzero row. -/
def omitRow (hr : 3 ≤ r) (w : J → F) (z : G) (x : Point r t U G D J) :=
  if (out x).2 = .inl z then 0 else P.weighted hr w x

variable [Fintype U] [Fintype G] [Fintype D] [Fintype J]

theorem omit_bound (hR : R.Nonempty) (cuts : HasCuts R) (hr : 3 ≤ r) (ht : 1 ≤ t)
    (hp : P.Priced b) (w : J → F) {z : G} (hz : z ∈ P.marked) :
    rank hR (P.omitRow hr w z) + 1 ≤ b + fee r t D := by
  obtain ⟨C,B,pay,cost,free⟩ := upper_plan hr ht hp hz
  let T := P.omitRow hr w z
  let residual (x : Point r t U G D J) := if (out x).2 ∈ B then 0 else T x
  let piece (l : B) (x : Point r t U G D J) :=
    if (out x).2 = l.val then P.weighted hr w x else 0
  have eq : T = fun x => residual x + ∑ l : B, piece l x := by
    funext x
    by_cases h : (out x).2 ∈ B
    · rw [sum_eq_single (⟨_,h⟩ : B)]
      · have ne : (out x).2 ≠ .inl z := fun e => free (e ▸ h)
        simp [residual,h,piece,T,omitRow,ne]
      · exact fun l _ ne => ite_eq_right (fun e => ne (Subtype.ext e.symm))
      · simp
    · have ne (l : B) : (out x).2 ≠ l.val := fun e => h (e.symm ▸ l.property)
      simp [residual,h,piece,ne]
  let ι := inputVar (r := r) (t := t) (U := U) (G := G) (D := D) J
  have base : Admits R residual (C.image ι).card := by
    apply admits_supported _ (fun v _ => cuts v.1)
    intro x hx
    have outB : (out x).2 ∉ B := fun h => hx (ite_eq_left h)
    have nz : T x ≠ 0 := by simpa only [residual,ite_eq_right outB] using hx
    have ne : (out x).2 ≠ .inl z := fun h => nz (ite_eq_left h)
    obtain ⟨leftHit,rightHit⟩ := pay (out x).2 (by simp [ne,outB])
    have hit : Hit C (arg x) := by
      by_cases l : arg x = P.left hr (out x).2
      · exact l.symm ▸ leftHit
      by_cases u : P.right (out x).2 = some (arg x)
      · exact rightHit _ u
      exact False.elim (nz (by simp [T,omitRow,ne,weighted,cell,l,u]))
    obtain ⟨i,hi⟩ := hit
    exact ⟨some i,mem_image.mpr ⟨(i, arg x i),hi,rfl⟩⟩
  have rem := admits_sum piece (fun l => P.output_slice cuts hr w l.val)
  have claim : rank hR T ≤ (C.image ι).card + Fintype.card B := by
    rw [eq]
    exact rank_le hR (base.add rem)
  rw [Fintype.card_coe,card_image_of_injective _ ι.injective] at claim
  exact (Nat.add_le_add_right claim 1).trans cost

theorem weighted_upper (hR : R.Nonempty) (cuts : HasCuts R) (hr : 3 ≤ r) (ht : 1 ≤ t)
    (hp : P.Priced b) (w : J → F) (hm : P.marked.Nonempty) :
    rank hR (P.weighted hr w) ≤ b + fee r t D := by
  obtain ⟨z,hz⟩ := hm
  refine le_trans ?_ (P.omit_bound hR cuts hr ht hp w hz)
  have eq : P.weighted hr w = fun x => P.omitRow hr w z x +
      (if (out x).2 = .inl z then P.weighted hr w x else 0) := by
    funext x
    by_cases e : (out x).2 = .inl z <;> simp [omitRow,e]
  apply rank_le hR
  exact eq.symm ▸ (ranked hR (P.omitRow hr w z)).add (P.output_slice cuts hr w (.inl z))

#check omit_bound
#print axioms omit_bound
#check weighted_upper
#print axioms weighted_upper
end SliceCore.Block.Rectangular.MonomialCover.Design
