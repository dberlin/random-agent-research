module

public import FormulaComposition.EntropyCoding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace FormulaComposition.Entropy
open Finset Real FormulaComposition.Count
open scoped Classical
noncomputable section

variable {Ω α β γ δ : Type} {s : Finset Ω} {f : Ω → α} {g : Ω → β} {k : Ω → γ} {l : Ω → δ}
    {r t : ℝ}

def cost (s : Finset Ω) (f : Ω → α) (g : Ω → β) := H s (join f g) - H s f

theorem equiv_H (h : Knows s f g) (h' : Knows s g f) : H s f = H s g :=
  le_antisymm h'.le h.le

theorem cost_join (s : Finset Ω) (f : Ω → α) (g : Ω → β) (k : Ω → γ) :
    cost s f (join g k) = cost s f g + cost s (join f g) k := by
  unfold cost
  have h : H s (join f (join g k)) = H s (join (join f g) k) := by
    apply equiv_H <;> intro x _ y _ <;> simp [join,and_assoc]
  linarith

theorem cost_nonneg (s : Finset Ω) (f : Ω → α) (g : Ω → β) : 0 ≤ cost s f g :=
  sub_nonneg.mpr (Knows.le (fun _ _ _ _ h => congrArg Prod.fst h))

theorem cost_self (s : Finset Ω) (f : Ω → α) : cost s f f = 0 := by
  have h : Knows s f (join f f) := fun _ _ _ _ h => Prod.ext h h
  exact le_antisymm (sub_nonpos.mpr h.le) (cost_nonneg _ _ _)

theorem cost_lt (s : Finset Ω) (f : Ω → α) (g : Ω → β) : cost s f g ≤ H s g := by
  unfold cost; linarith [subadd s f g]

theorem cost_mono (h : Knows s f g) (k : Ω → γ) : cost s f k ≤ cost s g k := by
  have hf : Knows s (join g k) g := fun _ _ _ _ he => congrArg Prod.fst he
  have hi : Knows s (join f (join g k)) (join f k) := by
    intro x _ y _; simp [join]; grind
  unfold cost; linarith [shared h hf,hi.le]

theorem cost_out (h : Knows s (join f g) k) : cost s f k ≤ cost s f g := by
  have hl : Knows s (join f g) f := fun _ _ _ _ he => congrArg Prod.fst he
  unfold cost; linarith [(hl.both h).le]

theorem cost_add (s : Finset Ω) (f : Ω → α) (g : Ω → β) (k : Ω → γ) :
    cost s f (join g k) ≤ cost s f g + cost s f k := by
  rw [cost_join]
  exact add_le_add le_rfl (cost_mono (fun _ _ _ _ he => congrArg Prod.fst he) _)

theorem cost_rect (s : Finset Ω) (f : Ω → α) (g : Ω → β) (k : Ω → γ) :
    H s (join f g) + H s k ≤ H s f + cost s f k + H s g + cost s g k := by
  have hf : Knows s (join f k) k := fun _ _ _ _ he => congrArg Prod.snd he
  have hg : Knows s (join g k) k := fun _ _ _ _ he => congrArg Prod.snd he
  have hi : Knows s (join (join f k) (join g k)) (join f g) :=
    fun _ _ _ _ he => Prod.ext (congrArg (fun a => a.1.1) he) (congrArg (fun a => a.2.1) he)
  unfold cost; linarith [hi.le,shared hf hg]

theorem cost_pair (h : Knows s (join k l) id) (f : Ω → α) (g : Ω → β) :
    total s + H s k ≤ H s f + cost s f k + H s g + cost s g k + cost s (join f g) l := by
  have hi : Knows s (join (join f g) (join k l)) id :=
    fun x hx y hy he => h x hx y hy (congrArg Prod.snd he)
  have ho := cost_mono (s := s) (f := join (join f g) k) (g := join f g)
    (fun _ _ _ _ he => congrArg Prod.fst he) l
  have hk : H s (join (join f g) k) + H s k ≤ H s f + cost s f k + H s g + cost s g k := by
    have hf : Knows s (join f k) k := fun _ _ _ _ he => congrArg Prod.snd he
    have hg : Knows s (join g k) k := fun _ _ _ _ he => congrArg Prod.snd he
    have hh : Knows s (join (join f k) (join g k)) (join (join f g) k) := by
      intro x _ y _; simp [join]; grind
    unfold cost; linarith [hh.le,shared hf hg]
  have hj := cost_join s (join f g) k l
  unfold cost at *; linarith [hi.inj]

theorem cost_total (h : Knows s (join k l) id) (f : Ω → α) :
    total s ≤ H s f + cost s f k + cost s f l := by
  have hi : Knows s (join f (join k l)) id :=
    fun x hx y hy he => h x hx y hy (congrArg Prod.snd he)
  have hh := cost_add s f k l
  unfold cost at *; linarith [hi.inj]

theorem cost_chain (s : Finset Ω) (f : Ω → α) (g : Ω → β) (k : Ω → γ) :
    cost s f k ≤ cost s f g + cost s g k := by
  have hi : Knows s (join f (join g k)) k := fun _ _ _ _ he => congrArg (fun a => a.2.2) he
  refine (cost_out hi).trans ?_
  rw [cost_join]
  exact add_le_add le_rfl (cost_mono (fun _ _ _ _ he => congrArg Prod.snd he) _)

end
end FormulaComposition.Entropy

#print axioms FormulaComposition.Entropy.cost_pair
