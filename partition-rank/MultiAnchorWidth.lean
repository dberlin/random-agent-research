module

public import MultiAnchorExact

@[expose] public section
noncomputable section
namespace Anchor.Multi
open Classical Matrix Finset MvPolynomial

variable {I V W : Type} [Fintype I] {F : Type*} [Field F] {n : I → ℕ} {t : ℕ}

def restrict (T : Tensor n W F) (f : V → W) : Tensor n V F :=
  fun p => (T p).submatrix f f

theorem Presents.restrict {T : Tensor n W F} {R : Cell n → Prop} (h : Presents T R t) (f : V → W) :
    Presents (Multi.restrict T f) R t := by
  obtain ⟨w,e⟩ := h
  exact ⟨fun l => {w l with c := (w l).c ∘ f,d := (w l).d ∘ f},fun p hp u v => e p hp _ _⟩

set_option maxHeartbeats 600000 in
theorem BorderAt.restrict {T : Tensor n W F} (h : BorderAt T t) (f : V → W) :
    BorderAt (Multi.restrict T f) t := by
  intro p hp
  let g : Coord n V → Coord n W := fun z => (z.1,f z.2.1,f z.2.2)
  have ren (a : Coord n W → AlgebraicClosure F) : eval a (rename g p) = eval (a ∘ g) p := by
    clear hp
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb => simp only [map_add,ha,hb]
    | mul_X a i ha => simp [ha]
  have e := h (rename g p) (fun w => (ren (words w)).trans
    (hp (fun l => {w l with c := (w l).c ∘ f,d := (w l).d ∘ f})))
  rw [ren] at e
  exact e

/-- Exact witnesses with both private axes literally `Fin r`, rather than
an abstract finite index type of the right cardinality. -/
theorem exact_width (F : Type*) [Field F] {k : ℕ} (hk : 0 < k) (r : ℕ) :
    ∃ (S : Finset ℕ) (n : Fin k → ℕ) (T : Tensor n (Fin r) F), (∑ a ∈ S, 2^a) = r ∧
      T (base n) = 1 ∧ Full T ∧ disjointRank T = r ∧
      essentialRank T = exactCost k S ∧ borderRank T = exactCost k S := by
  obtain ⟨S,hS⟩ := binary r
  obtain ⟨n,Y,f,d,T,w,one,_,dT,bT,eT⟩ := exact_examples F hk hS
  let e := Fintype.equivFinOfCardEq w
  let U := restrict T e.symm
  have one' : U (base n) = 1 := by
    ext i j; simp [U,restrict,one,Matrix.one_apply]
  have box : Boxes U r := by
    have b := disjoint_spec T
    rw [dT] at b
    exact (boxes_iff _).mpr fun z => ((boxes_iff _).mp b z).restrict e.symm
  have full : Full U := ⟨by simp [one'],by rw [Fintype.card_fin]; exact Nat.find_min' _ box⟩
  have upper : essentialRank U ≤ exactCost k S := by
    rw [← eT]; exact Nat.find_min' _ ((essential_spec T).restrict e.symm)
  have lower : exactCost k S ≤ borderRank U := by
    rw [← bT]
    have eq : restrict U e = T := by ext p i j; simp [restrict,U]
    have b := (border_spec U).restrict e
    rw [eq] at b
    exact Nat.find_min' _ b
  exact ⟨S,n,U,hS,one',full,full.eq.trans (Fintype.card_fin _),
    le_antisymm upper (lower.trans (border_le U)),le_antisymm ((border_le U).trans upper) lower⟩

end Anchor.Multi
end
