module

public import RankIterate

@[expose] public section
noncomputable section
namespace PartitionRank.Release
open Classical Finset Chart GraphWitness Contract

universe u
variable {k p M : ℕ} {E X : Type*} {F : Type u} [Field F] [Fintype X]
  {l r : E → Axis k} {A : ℕ → ℕ}

def fieldSize (k M : ℕ) := (needs k k (2^k) M).1 + k + 1 + k * (needs k k (2^k) M).2

def diagonalLoss (k : ℕ) := charges k k (2^k) + (k+1) * (2*k+1)

omit [Fintype X] in
theorem restore_error [Nontrivial (Axis k)] {T U : Tensor k X F} {a b : ℕ}
    (L : Finset X) (h : Cost (T-U) a) (small : ∀ B, Admissible l r B → Free L B → Fits U B b) :
    ∃ W, Cost W (a + (k+1)*L.card) ∧ BoxBound l r (T-W) b := by
  let Y : Box k X := fun _ => {x | x ∉ L}
  let S : Finset (Axis k × X) := univ ×ˢ L
  have hit (x : Axis k → X) (_ : Valid l r x) (hn : (U-pad Y U) x ≠ 0) :
      ∃ z ∈ S, x z.1 = z.2 := by
    have h : ¬ ∀ i, x i ∉ L := by
      intro hx; apply hn; rw [Pi.sub_apply,pad,ite_eq_left (show Accepts Y x from hx),sub_self]
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact ⟨(i,x i),mem_product.mpr ⟨mem_univ _,hi⟩,rfl⟩
  obtain ⟨V,hv,e⟩ := restore _ S hit
  have c : S.card = (k+1)*L.card := by simp [S,Axis]
  rw [c] at hv
  refine ⟨T-U+V,h.add hv,?_⟩
  intro B hb
  have small' := Fits.pad (A := Y) (B := B) (small (fun j => Y j ∩ B j)
    (fun j => (hb j).mono Set.inter_subset_right Set.inter_subset_right) (fun _ _ h => h.1))
  obtain ⟨R,hr,eq⟩ := small'
  refine ⟨R,hr,fun x hx => ?_⟩
  rw [eq _ hx,Pi.sub_apply,Pi.add_apply,Pi.sub_apply,e _ (hb.valid hx),Pi.sub_apply]
  abel

theorem approximate [Fintype F] [Nontrivial (Axis k)] (cy : Analytic.{u} A X) (o : X)
    (hk : 1 ≤ k) (hm : 0 < M) (size : fieldSize k M ≤ Fintype.card F) (hp : 0 < p)
    {D : (Slot (Fin k) → X) → F} (hd : Cost D p)
    (zero : ∀ B, Admissible l r B → ∀ x, Accepts B x → ∀ a ∈ B none,
      a ≠ x none → D (insertSelector x a) = 0) :
    ∃ W, Cost W (diagonalLoss k * p) ∧ BoxBound l r (diag D - W) (A (k+1) * (2*(p/M))) := by
  unfold fieldSize at size
  obtain ⟨J,inst,S,L,count,le,cap⟩ := Chart.hamming (by omega : k < Fintype.card F) o hd zero
  let N := (needs k k (2^k) M).2
  have hn : 0 < N := needs_pos _ _ _ _ hm
  have inv : Uniform l r S L univ [] (diag D) (p/N) := by
    intro B hb fr z hz sol
    let P := Weight.active (diagonalTable D) z (B none)
    have bound : P.card ≤ p/N := by
      have d := cap B hb fr z hz sol
      have h : k*N ≤ Fintype.card F - k := by unfold N; omega
      apply (Nat.le_div_iff_mul_le hn).mpr
      apply Nat.le_of_mul_le_mul_left _ hk
      rw [mul_left_comm]
      exact (Nat.mul_le_mul_left _ h).trans d
    refine ⟨P,bound,fun a ha ne => ?_⟩
    rw [part_full]
    have eq : (fun b y => diag D (insertSelector y b)) = diagonalTable D := by
      funext b y; unfold Chart.diag diagonalTable; congr 1; funext j; rcases j with (_|_|j) <;> rfl
    rw [eq]; exact by_contra fun h => ne (Weight.active_iff.mpr ⟨ha,h⟩)
  have input : N * (p/N) ≤ p := Nat.mul_div_le _ _
  obtain ⟨U,Q,c,t,cost,price,nd,all,light⟩ := iterate o hp hm count (by simp : (univ : Finset (Fin k)).card = k)
    (fun _ => subset_univ _) (by simp : ([] : List (Fin k)).Nodup) (by simp) (by omega) input inv
  obtain ⟨W,hw,bound⟩ := restore_error Q cost (fun B hb fr => (light B hb fr).fit cy hk nd all)
  refine ⟨W,hw.mono (price.trans ?_),bound⟩
  rw [diagonalLoss,add_mul _ _ p,mul_assoc (k+1)]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _

end PartitionRank.Release
end
