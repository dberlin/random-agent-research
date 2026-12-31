module

public import BasisOffset

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.RowBasis.Rows
open LocalRead Signal
variable {N : ℕ} {v : Valid N} (R : Rows v)

/-- A single translation of each place works for every live history.
    Therefore agreement at any subset of places survives simultaneously. -/
def shift : (l : List ℕ) → Place N l → Bool
  | [], _ => false
  | _::l, p => halfBit v p.2 (R.offset l p.1 (shift l p.1)) 0

theorem realize (large : 16 ≤ depth N) (l : List ℕ) (fit : Fits N l)
    (chain : l.IsChain (fun t u => 2*u+1 ≤ 3*t)) (b : Bool) (f : Place N l → Bool)
    (h : Live v l b f) (a : Place N l → ℕ) :
    ∃ c : Choices N l, colorAt N l c = b ∧
      ∀ p, R.key l c p = node N l p (f p ^^ R.shift l p) 0 (a p) := by
  induction l with
  | nil =>
    refine ⟨b,rfl,fun p => ?_⟩
    change b.toNat = (f p ^^ false).toNat
    rw [h p,Bool.xor_false]
  | cons t l ih =>
    obtain ⟨g,live,step⟩ := h
    simp only [Next] at step
    choose x r eq using step
    have room := label_room large fit.tail.1 chain.tail
    choose y hy using fun p => R.transport room p (g p) (R.shift l p) (x p)
    obtain ⟨c,color,keys⟩ := ih fit.tail.1 chain.tail g live y
    let : NeZero (weight (bits N) l) := ⟨by rw [weight_dyadic]; positivity⟩
    let : NeZero (Fintype.card (Letter t) / 2) := ⟨by
      rw [Fintype.card_fin]
      exact (Nat.div_pos (Nat.le_self_pow (by omega) 2) (by decide)).ne'⟩
    let d (p : Place N l) : Fin (weight (bits N) l) × Digit N t :=
      (Fin.ofNat _ 0,Fin.ofNat _ (r p),fun j => Fin.ofNat _ (a (p,j)))
    refine ⟨(c,d),color,?_⟩
    rintro ⟨p,j⟩
    have bit : halfBit v j (R.restore (R.key l c p)) (r p) = (f (p,j) ^^ R.shift (t::l) (p,j)) := by
      rw [keys p,hy p,eq p j]
      exact (congrArg (halfBit v j _) (Nat.xor_zero (r p)).symm).trans (half_add v j _ _ _ _)
    change assemble v t l j (R.restore (R.key l c p)) (d p).1.val (d p).2.1.val ((d p).2.2 j).val = _
    rw [← bit]
    simp only [d,node,assemble,finish,halfBit,Fin.ofNat_val_eq_self]

end PartialComposition.Secret.Linear.RowBasis.Rows
