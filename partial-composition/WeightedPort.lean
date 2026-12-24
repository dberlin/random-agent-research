module
public import WeightedRadical

@[expose] public section
namespace PartialComposition.Weighted.Port
noncomputable section

def energy (t a b c d : ℝ) := a^2 + b^2 + (1 - t^2) * (c^2 + d^2)

def link (t a b c d x y z u : ℝ) := a*x + b*y + (1 - t^2) * (c*z + d*u)

theorem energy_D (t a b c d : ℝ) :
    energy t (-t*b - (1-t^2)*d) (-t*a - (1-t^2)*c) (-b + t*d) (-a + t*c) =
      energy t a b c d := by
  unfold energy
  ring

theorem link_D_xi (t a b c d : ℝ) :
    link t (-t*b - (1-t^2)*d) (-t*a - (1-t^2)*c) (-b + t*d) (-a + t*c) 1 t 0 1 =
      -link t a b c d 1 t 0 1 := by
  unfold link
  ring

theorem link_D_eta (t a b c d : ℝ) :
    link t (-t*b - (1-t^2)*d) (-t*a - (1-t^2)*c) (-b + t*d) (-a + t*c) (-t) 1 (-1) 0 =
      link t a b c d (-t) 1 (-1) 0 := by
  unfold link
  ring

variable {I Ω : Type} {w : I → ℕ} {x : I → Ω → ℝ} {r j : ℕ} {t a b c d : Ω → ℝ}

private theorem budget_pair (ht : Budget w x r t) (ha : Budget w x j a)
    (hc : c = 0 ∨ (r ≤ j ∧ Budget w x (j-r) c)) :
    Budget w x (j+r) (fun z => -t z * a z - (1 - t z ^ 2) * c z) ∧
    Budget w x j (fun z => -a z + t z * c z) := by
  have hta := (ht.neg.mul ha).mono (show r+j ≤ j+r by omega)
  rcases hc with rfl | ⟨hr, hc⟩
  · simp only [Pi.zero_apply, mul_zero, sub_zero, add_zero]
    exact ⟨hta, ha.neg⟩
  · have hs : Budget w x (r+r) (fun z => t z ^ 2) := by
      simpa only [sq] using ht.mul ht
    exact ⟨hta.sub (((Budget.constant 1).sub hs |>.mul hc).mono (by omega)),
      ha.neg.add ((ht.mul hc).mono (by omega))⟩

/-- A hidden component must vanish when its delay exceeds the current budget. -/
theorem budget_D (ht : Budget w x r t) (ha : Budget w x j a) (hb : Budget w x j b)
    (hc : c = 0 ∨ (r ≤ j ∧ Budget w x (j-r) c))
    (hd : d = 0 ∨ (r ≤ j ∧ Budget w x (j-r) d)) :
    Budget w x (j+r) (fun z => -t z * b z - (1 - t z ^ 2) * d z) ∧
    Budget w x (j+r) (fun z => -t z * a z - (1 - t z ^ 2) * c z) ∧
    Budget w x j (fun z => -b z + t z * d z) ∧
    Budget w x j (fun z => -a z + t z * c z) := by
  obtain ⟨ha', hc'⟩ := budget_pair ht hb hd
  obtain ⟨hb', hd'⟩ := budget_pair ht ha hc
  exact ⟨ha', hb', hc', hd'⟩

#check energy_D
#print axioms energy_D
#check link_D_xi
#print axioms link_D_xi
#check link_D_eta
#print axioms link_D_eta
#check budget_D
#print axioms budget_D
end
end PartialComposition.Weighted.Port
