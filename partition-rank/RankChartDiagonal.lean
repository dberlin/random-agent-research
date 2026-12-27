module

public import RankChartRows

@[expose] public section
noncomputable section
namespace PartitionRank.Chart
open Classical Finset Contract GraphWitness

variable {k p : ℕ} {X E F : Type*} [Field F] [Fintype X] [Fintype E]
variable {l r : E → Axis k} {D : (Slot (Fin k) → X) → F}

def price (k m : ℕ) := k * 2 * (2^k-1) + ((k+1) * (k*(k+2)) + 4^m)

def extend (A : Fin k → Set X) : Axis k → Set X := fun i => Option.elim i ∅ A

omit [Fintype E] in
theorem diagonal_matrix (zero : ∀ A : Axis k → Set X, Admissible l r A →
    ∀ x, Accepts A x → ∀ a ∈ A none, a ≠ x none → D (insertSelector x a) = 0)
    (A : Axis k → Set X) (ha : Admissible l r A) (v : Fin k → X → F)
    (hv : System.Supported (A ∘ some) v) (a : X) (ha' : a ∈ A none)
    (b : X) (hb : b ∈ A none) (ne : a ≠ b) : matrix (RingHom.id F) v D a b = 0 := by
  apply sum_eq_zero
  intro y _
  by_cases h : ∀ i, y i ∈ A (some i)
  · let x : Axis k → X := insertSelector y b
    have hx : Accepts A x := by rintro (_|i); exact hb; exact h i
    have eq : put a b y = insertSelector x a := by funext i; rcases i with (_|_|i) <;> rfl
    rw [eq,zero A ha x hx a ha' ne,map_zero,zero_mul]
  · push Not at h
    obtain ⟨i,hi⟩ := h
    rw [prod_eq_zero (mem_univ i) (hv i _ hi),mul_zero]

/-- Exact diagonal recovery. The off-diagonal condition is required only
inside admissible boxes, on the square on the row side. -/
theorem diagonal [Infinite F] [Nontrivial (Axis k)] (hd : Cost D p)
    (zero : ∀ A : Axis k → Set X, Admissible l r A →
      ∀ x, Accepts A x → ∀ a ∈ A none, a ≠ x none → D (insertSelector x a) = 0) :
    Completes l r (diag D) (price k (Fintype.card E) * p) := by
  by_cases hp : p = 0
  · rw [hd.eq_zero hp]
    exact ⟨0,Cost.zero.mono (Nat.zero_le _),fun _ _ => rfl⟩
  cases isEmpty_or_nonempty X with
  | inl h => exact ⟨0,Cost.zero.mono (Nat.zero_le _),fun x _ => isEmptyElim (x none)⟩
  | inr h =>
    obtain ⟨J,instJ,s,a,card,hs,sol⟩ := equations h.some hd
    let S : System k J X F := ⟨s,hs,a⟩
    let allow (C : Fin k → Set X) := Admissible l r (extend C)
    have empty : allow (fun _ => ∅) := by
      have eq : extend (fun _ : Fin k => (∅ : Set X)) = fun _ => ∅ := by
        funext i; cases i <;> rfl
      intro e; rw [eq]; simp
    have mono (A : Fin k → Set X) (ok : allow A) (B : Fin k → Set X) (sub : ∀ i, B i ⊆ A i) :
        allow B := by
      have he (i : Axis k) : extend B i ⊆ extend A i := by
        cases i with
        | none => exact Set.Subset.rfl
        | some i => exact sub i
      exact fun e => (ok e).mono (he _) (he _)
    obtain ⟨G⟩ := frame S allow empty mono
    obtain ⟨z,hz⟩ := G.exists_at MvPolynomial.C (free (X := X) (F := F))
    apply Completes.mono (diagonal_completion (p := p) none G.L (G.error hz D) ?_)
    · have le : Fintype.card J + 1 ≤ 2*p := by omega
      unfold price
      rw [Fintype.card_option,Fintype.card_fin,Nat.add_mul _ _ p,Nat.add_mul _ _ p]
      apply Nat.add_le_add
      · exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left k le)).trans_eq (by ring)
      · refine Nat.add_le_add ?_ le_rfl
        exact (Nat.mul_le_mul_left _ (G.card.trans (Nat.mul_le_mul_left _ card))).trans_eq
          (by ring)
    · intro A ha fresh
      have old (i : Axis k) (x : X) (hx : x ∈ extend G.C i) : x ∈ G.L := by
        cases i with
        | none => exact False.elim hx
        | some i => exact G.grow i x hx
      let B := fun i => extend G.C i ∪ A i
      have hb : Admissible l r B := adjoin_fresh G.ok ha old fresh
      have ok : allow (fun i => G.C i ∪ A (some i)) := by
        have sub (i : Axis k) : extend (fun j => G.C j ∪ A (some j)) i ⊆ B i := by
          cases i with
          | none => exact Set.empty_subset _
          | some i => exact Set.Subset.rfl
        exact fun e => (hb e).mono (sub _) (sub _)
      obtain ⟨v,hv,supp,active⟩ := G.specialize_rows hz D A ok
      have solved (j : J) :
          ∑ y, RingHom.id F (a j y) * ∏ i ∈ s j, v i (y i) = 0 := hv j
      refine ⟨_,sol F (RingHom.id F) v (fun j => Eq.trans
        (sum_congr Center.univ_eq (fun _ _ => rfl)) (solved j)),?_,?_⟩
      · intro a ha' b hb' ne
        exact diagonal_matrix zero B hb v supp a (Or.inr ha') b (Or.inr hb') ne
      · intro x hx hne
        exact active x hx fun e => hne (by rw [Pi.sub_apply,e,sub_zero])

end PartitionRank.Chart
end
