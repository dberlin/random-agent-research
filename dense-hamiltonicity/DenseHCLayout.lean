module

public import DenseHCDecoder

@[expose] public section

namespace DenseHC
open Sum Masks

/-- Whole rectangular address space. Choosing a power-of-two subset of
    the matching colors makes this possible without a validity circuit. -/
structure Layout (I B M T R : Type) where
  addr : I ≃ M × M × T
  cells : Packing T B R

namespace Layout
variable {I B M T R X : Type} (l : Layout I B M T R)

def pack : Packing I B (M × R) where
  left i h := ((l.addr i).1,l.cells.left (l.addr i).2.2 h)
  right i h := ((l.addr i).2.1,l.cells.right (l.addr i).2.2 h)
  recover := by
    intro i j h k hl hr
    have h1 := congrArg Prod.fst hl
    have h2 := congrArg Prod.fst hr
    have e := l.cells.recover (congrArg Prod.snd hl) (congrArg Prod.snd hr)
    have h3 := congrArg Prod.fst e
    have h4 := congrArg Prod.snd e
    exact Prod.ext (l.addr.injective (Prod.ext h1 (Prod.ext h2 h3))) h4
  induced := by
    intro i j h k d hl hr
    exact l.cells.induced (congrArg Prod.snd hl) (congrArg Prod.snd hr)

abbrev Flag (M T : Type) := M ⊕ M ⊕ T
abbrev Arm (M T R : Type) := Flag M T ⊕ Packing.Side (M × R)

def flag (i : I) : Flag M T → Prop
  | inl m => m = (l.addr i).1
  | inr (inl m) => m = (l.addr i).2.1
  | inr (inr t) => t = (l.addr i).2.2

theorem flag_diff (i j : I) : (∃ f, l.flag i f ∧ ¬l.flag j f) ↔ i ≠ j := by
  constructor
  · rintro ⟨_,h,g⟩ rfl
    exact g h
  · intro ne
    by_contra h
    have sub (f) (hi : l.flag i f) : l.flag j f := Classical.byContradiction fun hn => h ⟨f,hi,hn⟩
    exact ne (l.addr.injective (Prod.ext (sub (inl (l.addr i).1) rfl)
      (Prod.ext (sub (inr (inl (l.addr i).2.1)) rfl) (sub (inr (inr (l.addr i).2.2)) rfl))))

def output (a : Arm M T R → X) : Packing.Side (M × R) → X × Bool
  | inl u => (a (inr (inl u)),true)
  | inr v => (a (inr (inr v)),false)

def Represents (x : X → Bool) (a : Arm M T R → X) (z : B → Bool) (i : I) : Prop :=
  (∀ f, x (a (inl f)) = true ↔ l.flag i f) ∧
  (∀ s, Lit x (output a s) ↔ l.pack.select i z s)

def Read (x : X → Bool) (a : Arm M T R → X) (zero : X) (word : B → X) : Prop :=
  Matches l.cells.left x (fun m => a (inl (inl m))) (fun t => a (inl (inr (inr t))))
    (fun _ => zero) (fun u => a (inr (inl u))) ∧
  Matches l.cells.right x (fun m => a (inl (inr (inl m)))) (fun t => a (inl (inr (inr t))))
    word (fun u => a (inr (inr u)))

theorem read_iff (x : X → Bool) (a : Arm M T R → X) {zero : X} (hz : x zero = false)
    (word : B → X) : l.Read x a zero word ↔ ∃ i, l.Represents x a (x ∘ word) i := by
  constructor
  · rintro ⟨⟨m,t,hm,ht,hl⟩,⟨n,u,hn,hu,hr⟩⟩
    have he := (hu t).mp ((ht t).mpr rfl)
    subst u
    refine ⟨l.addr.symm (m,n,t),?_,?_⟩
    · rintro (k|(k|k)) <;> simp only [flag,Equiv.apply_symm_apply]
      · exact hm k
      · exact hn k
      · exact ht k
    · rintro (v|v)
      · simpa only [output,Lit,Packing.select,Packing.A,pack,Equiv.apply_symm_apply,hz] using hl v
      · simp only [output,Lit,Packing.select,Packing.R,pack,Equiv.apply_symm_apply,Function.comp_apply]
        rw [← hr v]
        cases x (a (inr (inr v))) <;> simp
  · rintro ⟨i,hf,ho⟩
    refine ⟨⟨(l.addr i).1,(l.addr i).2.2,fun m => hf (inl m),fun t => hf (inr (inr t)),?_⟩,
      ⟨(l.addr i).2.1,(l.addr i).2.2,fun m => hf (inr (inl m)),fun t => hf (inr (inr t)),?_⟩⟩
    · intro v
      simpa only [output,Lit,Packing.select,Packing.A,pack,hz] using ho (inl v)
    · intro v
      have h := ho (inr v)
      simp only [output,Lit,Packing.select,Packing.R,pack,Function.comp_apply] at h
      cases he : x (a (inr (inr v))) <;> simp [he] at h ⊢ <;> exact h

noncomputable def writeArm (i : I) (z : B → Bool) : Arm M T R → Bool := by
  classical
  exact Sum.elim (fun f => decide (l.flag i f)) (Sum.elim
    (fun u => decide (l.pack.select i z (inl u))) (fun v => !decide (l.pack.select i z (inr v))))

theorem written (i : I) (z : B → Bool) : l.Represents (l.writeArm i z) id z i := by
  constructor
  · intro f
    simp [writeArm]
  · rintro (u|v) <;> simp [Lit,output,writeArm]

variable [Fintype M] [Fintype T] [Fintype B] [Fintype R]

theorem read_encoded (a : Arm M T R → X) (zero : X) (word : B → X) :
    Encoded (fun x => l.Read x a zero word) (decodeCost M T R B + decodeCost M T R B) :=
  (decode l.cells.left l.cells.left_inj (fun m => a (inl (inl m))) (fun t => a (inl (inr (inr t))))
    (fun _ => zero) (fun u => a (inr (inl u)))).combine
  (decode l.cells.right l.cells.right_inj (fun m => a (inl (inr (inl m)))) (fun t => a (inl (inr (inr t))))
    word (fun u => a (inr (inr u))))

end Layout
end DenseHC
