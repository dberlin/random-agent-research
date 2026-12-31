module

public import ParityCoordinates
public import ParityShort

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.ParityPrice
open Finset LocalRead Signal
open scoped Classical
variable {N : ℕ}

/-- Only unweighted, locally optimal masks enter the test. -/
def minimizers (v : Valid N) (t : ℕ) (l : List ℕ) :=
  {g : Mask (labels N) // readsBit N (t::l) g ∧ (active N g).card = price v (t::l)}

def optimalSlots (v : Valid N) (t : ℕ) (l : List ℕ) :=
  Set.range (fun g : minimizers v t l => coefficients N t l g.val)

private lemma place_minima {ι : Type} (v : Valid N) (large : 16 ≤ depth N) (t : ℕ) (l : List ℕ)
    (S : Finset ι) (g : ι → minimizers v t l) (odd : S.card % 2 = 1)
    (zero : ∀ x, ∏ i ∈ S, slot (N:=N) t l (g i).val x = 1) : neutral v t l := by
  obtain ⟨T,_,small,par,prod⟩ := shorten S (fun i => (g i).val)
  have size : T.card ≤ (univ : Finset (Group N)).card := by
    rw [card_univ,Fintype.card_fin]
    obtain ⟨a,b,_⟩ := group_bound large
    omega
  obtain ⟨U,_,card⟩ := exists_subset_card_eq size
  let e : U ≃ T := Fintype.equivOfCardEq (by simpa using card)
  let f (j : Group N) := if h : j ∈ U then (g (e ⟨j,h⟩).val).val else unit (labels N)
  have atU (j : U) : f j.val = (g (e j).val).val := dite_eq_left j.property
  refine ⟨U,f,by rw [card,par,odd],?_,fun x => ?_⟩
  · intro j hj
    have eq : f j = (g (e ⟨j,hj⟩).val).val := atU ⟨j,hj⟩
    rw [eq]
    exact (g (e ⟨j,hj⟩).val).property
  have placed : ∏ j ∈ U, slot (N:=N) t l (f j) x =
      ∏ i ∈ T, slot (N:=N) t l (g i).val x := by
    rw [← prod_attach,← prod_attach T]
    exact prod_equiv e (by simp) (fun j _ => congrArg (fun m => slot (N:=N) t l m x) (atU j))
  exact placed.trans ((prod (finish t l (first N) x 0 false)).trans (zero x))

theorem neutral_iff (v : Valid N) (large : 16 ≤ depth N) (t : ℕ) (l : List ℕ) :
    neutral v t l ↔ 0 ∈ affineSpan (ZMod 2) (optimalSlots v t l) := by
  constructor
  · rintro ⟨S,f,odd,good,h⟩
    let p (j : S) := coefficients N t l (f j.val)
    have sub : Set.range p ⊆ optimalSlots v t l := by
      rintro _ ⟨j,rfl⟩
      exact ⟨⟨f j.val,good _ j.property⟩,rfl⟩
    apply affineSpan_mono (ZMod 2) sub
    refine (affine_zero p).mpr ⟨S.attach,by rw [card_attach]; exact odd,?_⟩
    apply (sum_coordinates (N:=N) t l S.attach (fun j => f j.val)).mpr
    intro x
    have eq := h x
    rw [← prod_attach S] at eq
    exact eq
  intro h
  obtain ⟨S,odd,z⟩ := (affine_zero (fun g : minimizers v t l => coefficients N t l g.val)).mp h
  exact place_minima v large t l S id odd
    ((sum_coordinates (N:=N) t l S (fun g => g.val)).mp z)

end PartialComposition.Secret.Linear.ParityPrice
