module
public import ParitySplit
public import ParityRow

@[expose] public section
namespace PartialComposition.Secret.Linear.ParityPrice
open Finset LocalRead
open scoped Classical
noncomputable section
variable {N t : ℕ} {l : List ℕ}

private theorem regroup (v : Valid N) (f : Place N l → Group N → Mask (labels N))
    (a : Choices N l) (b : Place N l → Draw N t l) :
    (∏ p ∈ sites N (t::l), (f p.1 p.2).val (keyAt v (t::l) (a,b) p)) =
      ∏ p ∈ sites N l, row v t l (f p) (keyAt v l a p) (b p) := by
  change (∏ p ∈ (sites N l) ×ˢ (univ : Finset (Group N)),
    (f p.1 p.2).val (keyAt v (t::l) (a,b) p)) = _
  rw [prod_product]
  exact prod_congr rfl fun p _ => prod_congr rfl fun j _ =>
    congrArg (f p j).val (assemble_eq v j (keyAt v l a p) (b p)).symm

private theorem charge (c : Place N l → Group N → ℕ) :
    (∑ p ∈ sites N (t::l), c p.1 p.2) = ∑ p ∈ sites N l, ∑ j, c p j := by
  exact sum_product (sites N l) univ (fun p => c p.1 p.2)

private theorem signs {X : Type} (S : Finset X) (r : X → ℝ) (h : ∀ x, r x * r x = 1) :
    (∏ x ∈ S, r x) * (∏ x ∈ S, r x) = 1 := by simp only [← prod_mul_distrib, h, prod_const_one]

/-- In a global parity witness, each parent's row product is independent of
    its own draw. Normalizing at zero yields a character of its old address. -/
theorem peel (v : Valid N) (t : ℕ) (l : List ℕ) (P : Price N) (d : ℕ) :
    witness v (t::l) P d ↔ witness v l (step v t l P) d := by
  constructor
  · rintro ⟨F,C,s,paid,size,ss,answer⟩
    let f (p : Place N l) (j : Group N) := F (p,j)
    let c (p : Place N l) (j : Group N) := C (p,j)
    have global (a : Choices N l) (b : Place N l → Draw N t l) :
        (∏ p ∈ sites N l, row v t l (f p) (keyAt v l a p) (b p)) = s * sgn (colorAt N l a) :=
      (regroup v f a b).symm.trans (answer (a,b))
    obtain ⟨b⟩ := draws N t l
    let a := unpack N l ⟨0,by rw [termCount_dyadic]; positivity⟩
    have localize (p : Place N l) := reduce_row v (f p) (keyAt v l a p) b
      (separate (sites N l) (fun q z => row v t l (f q) (keyAt v l a q) z)
        (fun _ _ => row_sq _ _ _ _) b (fun z => (global a z).trans (global a (fun _ => b)).symm)
        p (mem_sites l p))
    choose g r square eq using localize
    let R := ∏ p ∈ sites N l, r p
    have rr : R * R = 1 := signs _ r square
    refine ⟨g,fun p => ∑ j, c p j,R*s,?_,?_,?_,?_⟩
    · exact fun p => ⟨f p,c p,r p,fun j => paid (p,j),rfl,square p,eq p⟩
    · exact (charge (t:=t) c).symm.le.trans size
    · rw [mul_mul_mul_comm,rr,ss,one_mul]
    · intro x
      have h := global x (fun _ => b)
      simp_rw [eq, prod_mul_distrib] at h
      rw [mul_assoc, ← h, ← mul_assoc, rr, one_mul]
  · rintro ⟨g,c,s,paid,size,ss,answer⟩
    unfold step at paid
    choose f w r ok sum square eq using paid
    let R := ∏ p ∈ sites N l, r p
    have rr : R * R = 1 := signs _ r square
    refine ⟨fun p => f p.1 p.2,fun p => w p.1 p.2,R*s,fun p => ok p.1 p.2,?_,?_,?_⟩
    · exact (charge (t:=t) w).le.trans ((sum_congr rfl fun p _ => sum p).le.trans size)
    · rw [mul_mul_mul_comm,rr,ss,one_mul]
    · rintro ⟨a,b⟩
      refine (regroup v f a b).trans ?_
      simp_rw [eq, prod_mul_distrib, answer, mul_assoc]
      rfl

private theorem root (v : Valid N) (P : Price N) (d : ℕ) : witness v [] P d ↔ solve v [] P d := by
  constructor
  · rintro ⟨f,c,s,paid,size,_,answer⟩
    have base (b : Bool) : (f ()).val b.toNat = s * sgn b := by
      have h := answer b
      change (∏ p ∈ ({()} : Finset Unit), (f p).val b.toNat) = _ at h
      exact (prod_singleton _ _).symm.trans h
    refine ⟨f (),c (),paid (), (sum_singleton c ()).symm.le.trans size,?_⟩
    have h := base false
    have g := base true
    simp [sgn, Mask.zero] at h g
    linarith
  · rintro ⟨f,c,paid,size,neg⟩
    refine ⟨fun _ => f,fun _ => c,-1,fun _ => paid,?_,by norm_num,?_⟩
    · exact (sum_singleton (fun _ : Unit => c) ()).le.trans size
    · intro b
      change Bool at b
      refine (prod_singleton (fun _ : Unit => f.val b.toNat) ()).trans ?_
      change _ = -1 * sgn b
      cases b <;> simp [sgn, Mask.zero, neg]

theorem solve_iff (v : Valid N) (l : List ℕ) (P : Price N) (d : ℕ) :
    solve v l P d ↔ witness v l P d := by
  induction l generalizing P with
  | nil => exact (root v P d).symm
  | cons t l ih => exact (ih (step v t l P)).trans (peel v t l P d).symm

#check peel
#print axioms peel
#check solve_iff
#print axioms solve_iff
end
end PartialComposition.Secret.Linear.ParityPrice
