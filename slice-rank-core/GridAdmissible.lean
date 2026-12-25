module

public import GridFinishNormal
public import CornerPair

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.GridTest
open Classical Finset

variable {m n t q : ℕ} {K J : Type} [Field K] [Fintype J] [LinearOrder J]

/-- The product of the two smallest positive indices is at most `q`. -/
def ShortPair (q : ℕ) (x : Positions m n) : Prop :=
  ∃ i j, i ≠ j ∧ ((x i).val + 1) * ((x j).val + 1) ≤ q

theorem short_pivot {G : System (univ : Finset (Fin m)) (Fin n) K t}
    {e : Positions m n ≃ J} (hm : 2 ≤ m) (size : t ≤ q) (fixed : ∀ j, (G.D j).card + 2 ≤ m)
    (down : Down positionIndex (pivots G e)) {x} (hx : x ∈ pivots G e) : ShortPair q x := by
  obtain ⟨a,_,first⟩ := exists_min_image univ x ⟨⟨0,by omega⟩,mem_univ _⟩
  have many : (univ.erase a).Nonempty := by
    rw [← card_pos,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  obtain ⟨b,hb,second⟩ := exists_min_image _ x many
  have ne := (mem_erase.mp hb).1.symm
  refine ⟨a,b,ne,(Corner.Locate.pivot_pair_bound fixed down x hx a b ne ?_).trans size⟩
  exact fun k ka _ => max_le (first k (mem_univ _)) (second k (mem_erase.mpr ⟨ka,mem_univ _⟩))

private theorem short_low {x : Positions 4 n} (h : ShortPair q x) (σ : Equiv.Perm (Fin 4))
    (a : q ≤ (x (σ 2)).val) (b : q ≤ (x (σ 3)).val) :
    (x (σ 0)).val < q ∧ (x (σ 1)).val < q := by
  obtain ⟨i,j,ne,prod⟩ := h
  have hi : (x i).val < q := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans prod
  have hj : (x j).val < q := (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans prod
  have low (u : Fin 4) (hu : (x u).val < q) : u = σ 0 ∨ u = σ 1 := by
    have h₂ : σ.symm u ≠ 2 := fun eq => hu.not_ge (by rwa [← eq,Equiv.apply_symm_apply] at a)
    have h₃ : σ.symm u ≠ 3 := fun eq => hu.not_ge (by rwa [← eq,Equiv.apply_symm_apply] at b)
    have : σ.symm u = 0 ∨ σ.symm u = 1 := by omega
    simpa only [Equiv.apply_symm_apply] using this.imp (congrArg σ) (congrArg σ)
  rcases low i hi with rfl | rfl <;> rcases low j hj with rfl | rfl <;> first | exact ⟨hi,hj⟩ | exact ⟨hj,hi⟩ | exact (ne rfl).elim

def Admissible (q : ℕ) (x : Positions 4 n) : Prop :=
  ShortPair q x ∧ Tail (2*q*Nat.sqrt q) (2*q*q) x

/-- Unlike `boundary_normal`, the point is prescribed, and adding its
point mass need not preserve downward closure. The exceptional fibre is
excluded only when proving the next support bound. -/
theorem admissible_normal {G : System (univ : Finset (Fin 4)) (Fin n) K t}
    {e : Positions 4 n ≃ J} (size : t < q) (fixed : ∀ j, (G.D j).card + 2 ≤ 4)
    (down : Down positionIndex (pivots G e)) {z} (miss : z ∉ pivots G e) (adm : Admissible q z) :
    ∃ f : Table (Fin 4) (Fin n) K, f z = 1 ∧
      (∀ v ∈ G.space, (∑ x, f x * v x) = 0) ∧
      (∀ x, f x ≠ 0 → Admissible q x ∧ (x = z ∨ x ∈ pivots G e ∧ e x < e z)) ∧
      ∀ S : Finset (Fin 4), (fullCut f S).rank ≤ if S.card = 2 then 74*q*q else 2*q*q := by
  obtain ⟨f,⟨one,zero,supp⟩,_⟩ := normal_at miss
  have only (x) (hx : f x ≠ 0) (bad : x ∉ pivots G e) : x = z :=
    (supp x hx).resolve_right fun h => bad h.1
  have short (x) (hx : f x ≠ 0) : ShortPair q x := by
    rcases supp x hx with rfl | h
    · exact adm.1
    exact short_pivot (by decide) size.le fixed down h.1
  have near : Near (pivots G e) f q :=
    ⟨by intro x hx y hy; exact (only x hx.1 hx.2).trans (only y hy.1 hy.2).symm,
      fun x hx => short_low (short x hx)⟩
  have hq : 0 < q := by omega
  have hs := Nat.sqrt_pos.mpr hq
  have kill : KillsProper G f := fun j _ u hu => zero _ (G.term j u hu)
  obtain ⟨tail,ranks⟩ := support_tail hq size.le fixed down kill near
    (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2*q) : Nat.sqrt q ≤ 2*q*Nat.sqrt q)
    (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2*q) : q ≤ 2*q*q)
    (by nlinarith [Nat.mul_lt_mul_of_pos_right size hs])
    (by nlinarith [Nat.mul_lt_mul_of_pos_right size hq])
    (fun x hx bad => (only x hx bad).symm ▸ adm.2)
  exact ⟨f,one,zero,fun x hx => ⟨⟨short x hx,tail x hx⟩,supp x hx⟩,ranks⟩

/-- The new point for an arbitrary failed target, not an assumed
admissible point. Downward closure is required only after augmentation. -/
theorem fresh_four {G : System (univ : Finset (Fin 4)) (Fin n) K t}
    {e : Positions 4 n ≃ J} (size : t < q) (fixed : ∀ j, (G.D j).card + 2 ≤ 4)
    (T : Table (Fin 4) (Fin n) K) (fail : T ∉ G.space)
    (down : Down positionIndex (pivots (G.pencil T (on_univ T)) e)) :
    ∃ z, (∀ x, x ∈ pivots (G.pencil T (on_univ T)) e ∧ x ∉ pivots G e ↔ x = z) ∧
      Admissible q z ∧ ∃ f : Table (Fin 4) (Fin n) K,
        (∀ v ∈ G.space, (∑ x, f x * v x) = 0) ∧ (∑ x, f x * T x) = 1 ∧
        (∀ x, f x ≠ 0 → Admissible q x) ∧
        ∀ S : Finset (Fin 4), (fullCut f S).rank ≤ if S.card = 2 then 74*q*q else 2*q*q := by
  obtain ⟨z,fresh,f,kill,supp,zero,one,hz⟩ := fresh_separator G e T fail
  have fix := pencil_fixed (by decide) fixed T
  have pair (x) (hx : f x ≠ 0) := short_pivot (by decide) (Nat.succ_le_of_lt size) fix down (supp x hx)
  have near : Near (pivots (G.pencil T (on_univ T)) e) f q :=
    ⟨fun _ h => (h.2 (supp _ h.1)).elim,fun x hx => short_low (pair x hx)⟩
  have hq : 0 < q := by omega
  obtain ⟨tail,ranks⟩ := support_tail hq (Nat.succ_le_of_lt size) fix down kill near
    (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2*q) : Nat.sqrt q ≤ 2*q*Nat.sqrt q)
    (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2*q) : q ≤ 2*q*q)
    (by simpa only [mul_assoc,mul_comm,mul_left_comm] using
      Nat.mul_le_mul_right (2*Nat.sqrt q) (Nat.succ_le_of_lt size))
    (by simpa only [mul_assoc,mul_comm,mul_left_comm] using
      Nat.mul_le_mul_right (2*q) (Nat.succ_le_of_lt size))
    (fun x hx bad => (bad (supp x hx)).elim)
  exact ⟨z,fresh,⟨pair z hz,tail z hz⟩,f,zero,one,fun x hx => ⟨pair x hx,tail x hx⟩,ranks⟩

#check fresh_four
#print axioms fresh_four
#check short_pivot
#print axioms short_pivot
#check admissible_normal
#print axioms admissible_normal
end SliceCore.Block.Joint.GridTest
