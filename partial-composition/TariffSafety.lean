module

public import TariffSpace

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.ParityPrice.Tariff
open LocalRead
variable {N : ℕ} {l : List ℕ} {p : Table N}

/-- The data path has a k-bit finite field and one infinity flag. The
    assertion includes losing candidates *before* minimum selection. -/
def Safe (N : ℕ) : List ℕ → Table N → Prop
  | [],p => Bounded N p ∧ FitsCost N (output N p)
  | t::l,p =>
    let C := scatter N t l p
    Bounded N p ∧ weightBits (bits N) l ≤ labels N ∧ 2*t+24+bits N ≤ labels N ∧
    Bounded N C ∧ (∀ j ≤ groups N, Bounded N (row C j)) ∧
    (∀ j < groups N, ∀ s u, FitsCost N (C u + row C j (shift s u))) ∧
    Safe N l (advance N (bank N) t l p)

private lemma safe_aux (large : 16 ≤ depth N) (fit : Fits N l) {b : ℕ} (h : Bounded b p)
    (le : groups N ^ l.length * b ≤ N) : Safe N l p := by
  have k : 1 ≤ groups N := Nat.two_pow_pos _
  induction l generalizing p b with
  | nil =>
    have bn : b ≤ N := by simpa using le
    have hN : Bounded N p := fun u => (h u).monotone bn
    rw [Safe]
    refine ⟨hN,min_bound fun u => ?_⟩
    split
    · exact hN _
    · exact Or.inl rfl
  | cons t l ih =>
    rw [List.length_cons,pow_succ,mul_assoc] at le
    have gn : groups N * b ≤ N := (Nat.le_mul_of_pos_left _ (Nat.pow_pos k)).trans le
    have hN : Bounded N p := fun u => (h u).monotone ((Nat.le_mul_of_pos_left b k).trans gn)
    have lim := widths large fit
    have a := scatter_bound (t:=t) (l:=l) h
    have next := next_bound (t:=t) (l:=l) h
    rw [Safe]
    refine ⟨hN,lim.2.1,lim.2.2.1,scatter_bound hN,fun j hj u => ?_,fun j hj s u => ?_,?_⟩
    · exact (row_bound a j u).monotone ((Nat.mul_le_mul_right b hj).trans gn)
    · exact (candidate_bound a j s u).monotone ((Nat.mul_le_mul_right b hj).trans gn)
    · exact ih fit.tail.1 next le

/-- The concrete plan and all candidate arithmetic fit before truncation. -/
theorem safe (large : 16 ≤ depth N) : labels N ≤ groups N ∧ groups N < 2^groups N ∧
    N < 2^groups N ∧ Safe N (plan N) (start N) := by
  obtain ⟨a,k,_⟩ := group_bound large
  have hw : N < 2^groups N :=
    ((Nat.le_self_pow (by decide : 8 ≠ 0) N).trans (label_bound N)).trans_lt
      (Nat.pow_lt_pow_right (by decide) (by omega))
  have hf : Fits N (plan N) := (plan_spec large).2.2.2.2.2.1.le
  have kn : groups N ≤ N := (Nat.le_mul_of_pos_left _ (by decide : 0 < 2^51)).trans (scale large).1
  exact ⟨(valid large).le,kn.trans_lt hw,hw,safe_aux large hf (initial_bound N)
    (by rw [mul_one]; exact paths large)⟩

end PartialComposition.Secret.Linear.ParityPrice.Tariff
