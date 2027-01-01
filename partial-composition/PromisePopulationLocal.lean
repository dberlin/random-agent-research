module

public import PromisePopulationFloor

@[expose] public section
noncomputable section
namespace PartialComposition.Population
open Finset PriceDensity Spectral BinExtraction Weighted ParityReset
open scoped Classical
variable {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]
    {g : ∀ i, Promise (Cube (J i))} {D j h : ℕ}

def fee (D h j : ℕ) := 8^2 * charge * allowance D h j

def efficient (D h j : ℕ) (w : I → ℕ) (K : Kernel (Group J D w j)) :=
  ∀ d, d ≤ D → ∀ p, Deg (blocks (Group J D w j)).coord d p →
  ∃ k, Budget w bit k (fun z => act K p (restrictSigns z)) ∧
    8^2*k ≤ rate 8*d + fee D h j

lemma direct (both : ∀ i, Unbounded.Nonconstant (g i))
    (small : ∀ i : Band D (actual g) j, actual g i.val ≤ 64*charge)
    (c : Band D (actual g) j → Fin h) :
    ∃ K : Kernel (Group J D (actual g) j), floorAt (localInner g D j) D j c K ∧
      efficient D h j (actual g) K := by
  choose a ha using (show ∀ i b, ∃ y, g i y = some b from both)
  let u (z : Cube (Band D (actual g) j)) : Blocks (Group J D (actual g) j) := fun i => a i.val (z i)
  let K : Kernel (Group J D (actual g) j) := fun z x => if u z = x then 1 else 0
  have eval (p : Blocks (Group J D (actual g) j) → ℝ) (z) : act K p z = p (u z) := by
    simp [act,K]
  refine ⟨K,ordinary_floor ⟨?_⟩ c,?_⟩
  · intro p _ _ z v b l
    rw [eval]
    exact (sub_le_self _ (by unfold toll; positivity)).trans (l _ (fun i => ha _ _))
  intro d _ p hp
  simp_rw [eval]
  have m := budget_subst (w:=actual g) (k:=64*charge) hp (fun z => u (restrictSigns z)) (by
    intro i
    exact unary i.1.val (small i.1) (fun b => bit i.2 (a i.1.val b)))
  refine ⟨_,m,le_trans ?_ (Nat.le_add_right _ _)⟩
  exact le_of_eq (by unfold rate; ring)

lemma endpoint (both : ∀ i, Unbounded.Nonconstant (g i)) (c : Band D (actual g) (topBin D) → Fin h) :
    ∃ K : Kernel (Group J D (actual g) (topBin D)), floorAt (localInner g D (topBin D)) D (topBin D) c K ∧
      efficient D h (topBin D) (actual g) K := by
  let P := samples (j:=topBin D) g D (Nat.succ_pos _) (fun i => Unbounded.bdeg_pos (both i))
  let K : Kernel (Group J D (actual g) (topBin D)) := fun z x => column P 0 x z
  have eval (p : Blocks (Group J D (actual g) (topBin D)) → ℝ) : act K p = slice P 0 p :=
    funext fun z => (slice_expand P 0 p z).symm
  refine ⟨K,ordinary_floor (safe_avg P ?_) c,?_⟩
  · intro p hp cap z
    rw [eval,Nat.sub_self]
    have e := deviation P (n:=2^topBin D) (by positivity) le_rfl p hp cap z
    have hz : D / 2^topBin D = 0 := depth_bound le_rfl
    rwa [hz] at e
  intro d _ p _
  rw [eval]
  have b := budget_subst (w:=actual g) (k:=univ.sup (actual g)) (slice_degree P 0 p)
    (restrictSigns (D:=D) (w:=actual g) (j:=topBin D))
    (fun i => (Budget.var i.val).mono (le_sup (f:=actual g) (mem_univ i.val)))
  exact ⟨_,b,by simp⟩

lemma local_price {d n : ℕ} (vb : 2^j ≤ 64*n) :
    8^2*(min (depth D j) (max (threshold D h j) (d/n)) * (2^j*charge)) ≤ rate 8*d + fee D h j := by
  rcases le_total (d/n) (threshold D h j) with a|a
  · rw [max_eq_left a]
    apply le_trans _ (Nat.le_add_left _ _)
    unfold fee allowance
    exact le_of_eq (by ring)
  rw [max_eq_right a]
  apply le_trans _ (Nat.le_add_right _ _)
  calc
    _ ≤ 8^2*((d/n) * (64*n*charge)) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul (min_le_right ..) (Nat.mul_le_mul_right _ vb))
    _ = rate 8*(n*(d/n)) := by unfold rate; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_div_le ..)

theorem transfer (both : ∀ i, Unbounded.Nonconstant (g i)) (dp : 0 < D)
    (jle : j ≤ topBin D) (c : Band D (actual g) j → Fin h) :
    ∃ K : Kernel (Group J D (actual g) j), floorAt (localInner g D j) D j c K ∧
      efficient D h j (actual g) K := by
  rcases jle.eq_or_lt with rfl|lt
  · exact endpoint both c
  have used : BinExtraction.depth D j ≠ 0 := (Nat.div_pos
    ((Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt_succ lt)).trans
      (Nat.pow_log_le_self 2 dp.ne')) (by positivity)).ne'
  by_cases wide : 32 ≤ 2^j
  case neg => exact direct both (fun i => (wire_cap i.property used).trans (Nat.mul_le_mul_right _ (by omega))) c
  have hj : 0 < j := Nat.pos_of_ne_zero (by intro e; rw [e,pow_zero] at wide; omega)
  let n := 2^j/32
  have hn : 0 < n := Nat.div_pos wide (by decide)
  have vb : 2^j ≤ 64*n := by
    have l : 2^j < 32*(n+1) := Nat.lt_mul_div_succ _ (by decide)
    omega
  let P := samples g D hj (fun i => Unbounded.bdeg_pos (both i))
  obtain ⟨K,safe,l⟩ := floor_tail P c dp lt hj hn (Nat.mul_div_le ..)
  refine ⟨K,safe,?_⟩
  intro d _ p hp
  have b := budget_subst (w:=actual g) (k:=2^j*charge) (l d p hp)
    (restrictSigns (D:=D) (w:=actual g) (j:=j))
    (fun i => (Budget.var i.val).mono (wire_cap i.property used))
  exact ⟨_,b,local_price vb⟩

end PartialComposition.Population
