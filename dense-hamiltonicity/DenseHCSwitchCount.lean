module

public import DenseHCDensity
public import Mathlib.Data.Finset.Card

@[expose] public section

namespace DenseHC

variable {V I B : Type} [Fintype V]

theorem margin_gain {p q : V → Prop} (h : Nat.card {v // p v} = Nat.card {v // q v})
    {j : V} (hp : p j) (hq : ¬ q j) : ∃ k, ¬p k ∧ q k := by
  classical
  by_contra hn
  let s := Finset.univ.filter p
  let t := Finset.univ.filter q
  have sub : t ⊆ s := by
    intro i hi
    obtain ⟨hi,hqi⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hi,Classical.byContradiction fun hni => hn ⟨i,hni,hqi⟩⟩
  have strict : t ⊂ s := ⟨sub,fun eq => hq (Finset.mem_filter.mp
    (eq (Finset.mem_filter.mpr ⟨Finset.mem_univ j,hp⟩))).2⟩
  have eq : s.card = t.card := by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype] using h
  exact (Finset.card_lt_card strict).ne eq.symm

theorem SameDegrees.two_losses {G H : DGraph V} (h : SameDegrees G H)
    {i j : V} (hg : G i j) (hh : ¬H i j) :
    ∃ e : Bool ↪ (V × V), ∀ d, G (e d).1 (e d).2 ∧ ¬H (e d).1 (e d).2 := by
  obtain ⟨k,hn,hk⟩ := margin_gain (h i).1 hg hh
  obtain ⟨l,hl,he⟩ := margin_gain (h k).2.symm hk hn
  have ne : j ≠ k := fun eq => hn (eq ▸ hg)
  let f := fun b : Bool => if b then (l,k) else (i,j)
  have inj : Function.Injective f := by
    intro b c hb
    cases b <;> cases c <;> simp [f,ne,ne.symm] at hb ⊢
  refine ⟨⟨f,inj⟩,?_⟩
  rintro (_|_)
  · exact ⟨hg,hh⟩
  · exact ⟨he,hl⟩

theorem SameDegrees.changed {x y : V × V → Bool} (h : SameDegrees (graphOf x) (graphOf y))
    {e : V × V} (he : x e ≠ y e) : ∃ f : Bool ↪ (V × V), ∀ b, x (f b) = true ∧ y (f b) ≠ true := by
  obtain ⟨i,j⟩ := e
  by_cases hx : x (i,j) = true
  · exact h.two_losses (i := i) (j := j) hx (fun hy => he (hx.trans (Eq.symm hy)))
  · have hy : y (i,j) = true := by
      cases eq : y (i,j) with
      | false => exact False.elim (he ((Bool.eq_false_iff.mpr hx).trans eq.symm))
      | true => rfl
    obtain ⟨k,hk,hk'⟩ := margin_gain (h i).1.symm (j := j) hy hx
    exact h.two_losses (i := i) (j := k) hk' hk

variable [Fintype I] [Fintype B] [Nontrivial I]

theorem SignedReduction.sharp_density {u : Bool} (r : SignedReduction I B V u)
    (words : I ↪ (B → Bool)) (z : I × B → Bool) :
    2 * (Fintype.card I * Fintype.card B) ≤ volume (graphOf (r.p z)) := by
  classical
  let y := fun a b => if b = a then !(z b) else z b
  have ex (a : I × B) : ∃ f : Bool ↪ (V × V), ∀ b, r.p z (f b) = true ∧ r.p (y a) (f b) ≠ true := by
    obtain ⟨e,he⟩ := r.signed.sensitive words (F := fun x => Hamiltonian (graphOf x)) r.correct a
    have h : SameDegrees (graphOf (r.p z)) (graphOf (r.p (y a))) := fun i =>
      ⟨((r.fixed z i).1).trans (r.fixed (y a) i).1.symm,
        ((r.fixed z i).2).trans (r.fixed (y a) i).2.symm⟩
    exact h.changed (he z (y a) (by simp [y]))
  let f := fun a => Classical.choose (ex a)
  have hf (a b) : r.p z (f a b) = true ∧ r.p (y a) (f a b) ≠ true := Classical.choose_spec (ex a) b
  let pos : Bool × I × B → {e // r.p z e = true} := fun p => ⟨f p.2 p.1,(hf p.2 p.1).1⟩
  have hinj : Function.Injective pos := by
    rintro ⟨d,a⟩ ⟨e,b⟩ he
    have hp : f a d = f b e := congrArg Subtype.val he
    obtain ⟨c,g,hg⟩ := r.signed (f a d)
    have key (i : I × B) (l : Bool) (eq : f i l = f a d) : i = c := by
      obtain ⟨ht,hn⟩ := hf i l
      rw [eq,hg] at ht hn
      by_contra ne
      have hci : c ≠ i := fun h => ne h.symm
      exact hn (by simpa [y,hci] using ht)
    have ha := (key a d rfl).trans (key b e hp.symm).symm
    subst b
    exact Prod.ext ((f a).injective hp) rfl
  rw [volume_matrix]
  simpa only [Fintype.card_prod,Fintype.card_bool] using Fintype.card_le_of_injective pos hinj

end DenseHC
