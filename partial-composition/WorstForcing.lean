module

public import WorstRecord
public import WorstStep

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.Worst
open LocalRead Signal
variable {N : ℕ} {X : Board N} {l : List ℕ} {t : ℕ}

def Forces (h : Separated X) (l : List ℕ) (P : Place N l → Moves) : Prop :=
  ∀ u v : Choices N l, (∀ p, ∃ b c a, (key h l u p ^^^ key h l v p) = diff N l b c a ∧ P p b c a) →
    colorAt N l u = colorAt N l v

private lemma digit_pair (h : Separated X) (P : Group N → Moves)
    {x y : ℕ} (hx : x < 2^labels N) (hy : y < 2^labels N) {b c : Bool} {a : ℕ}
    (eq : x ^^^ y = diff N l b c a) (ok : parent X l P b c a) :
    ∃ (u v : Rank N) (e : Bool) (d : Group N → ℕ), ∀ j,
      P j ((directory h x u).val j ^^ (directory h y v).val j) e (d j) := by
  obtain ⟨z,e,hz,f⟩ := ok
  rw [← eq] at hz
  obtain ⟨u,v,pair⟩ := rank_pair h hx hy z hz
  choose d hd using (show ∀ j, ∃ m, P j (z j) e m from f)
  refine ⟨u,v,e,d,fun j => ?_⟩
  rw [pair]; exact hd j

lemma force_parent (h : Separated X) (r : Room N l) {P : Place N (t::l) → Moves}
    (given : Forces h (t::l) P) :
    Forces h l (fun p => parent X l (fun j => P (p,j))) := by
  intro x y pairs
  choose b c a eq valid using pairs
  choose u v e d ok using fun p => digit_pair h (fun j => P (p,j))
    ((key_bound h l x p).trans r) ((key_bound h l y p).trans r) (eq p) (valid p)
  let : NeZero (weight (bits N) l) := ⟨by rw [weight_dyadic]; positivity⟩
  let : NeZero (Fintype.card (Letter t) / 2) := ⟨by
    rw [Fintype.card_fin]
    exact (Nat.div_pos (Nat.le_self_pow (by omega) 2) (by decide)).ne'⟩
  let A : Choices N (t::l) := (x,fun p => (Fin.ofNat _ 0,u p,fun _ => Fin.ofNat _ 0))
  let B : Choices N (t::l) := (y,fun p => (Fin.ofNat _ (e p).toNat,v p,fun j => Fin.ofNat _ (d p j)))
  apply given A B
  rintro ⟨p,j⟩
  refine ⟨_,e p,d p j,?_,ok p j⟩
  have pack := pack_pair t l j (d p j) ((directory h (key h l x p) (u p)).val j)
    ((directory h (key h l y p) (v p)).val j) (e p)
  simpa only [key,A,B,finish,Fin.ofNat_val_eq_self] using pack

end PartialComposition.Secret.Linear.Worst
