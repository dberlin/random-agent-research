module

public import Lower
public import Streaming
public import ExactBlock
public import Residual

@[expose] public section
namespace Noise
noncomputable section
open Finset
open scoped Classical

/-- Polynomial overhead for storing the stack of summaries. -/
def overhead (n s : ℕ) : ℕ :=
  let p := circuitBits n s
  (n+1) * (residualCost n p + p + n + 4)

theorem upper_bound {n K g s : ℕ} (hg : 1 ≤ g) (hK : g ≤ K)
    (V : Type) [Fintype V] (hv : Fintype.card V = n)
    (order : List (Cube V)) (hd : order.Nodup) (hc : order.toFinset = univ) :
    ∃ (S : Type) (_ : Fintype S) (M : Machine (Cube V) S),
      Fintype.card S ≤ 2^(overhead n s * scale K g) ∧
      Solves (circuits V s) K g (M.run order) := by
  let p := circuitBits n s
  have hX : Fintype.card (Cube V) = 2^n := by simp [Cube,hv]
  have hH : (circuits V s).card ≤ 2^p := by
    simpa only [hv] using card_circuits_le V s
  have hp : 1 ≤ scale K g := le_min (hg.trans hK)
    (Nat.one_le_pow _ _ (Nat.one_le_div_iff hg |>.mpr hK))
  have aux : ∃ b, Nonempty (Block (circuits V s) n K g b) ∧
      b+1 ≤ (residualCost n p + p + n + 4) * scale K g := by
    rcases le_total K ((K/g)^2) with e|e
    · have eq : scale K g = K := min_eq_left e
      refine ⟨_,⟨exactBlock hX.le hH hg⟩,?_⟩
      rw [eq]
      have h1 := Nat.mul_le_mul_left p (hg.trans hK)
      have h2 := Nat.zero_le (residualCost n p * K)
      nlinarith
    · have eq : scale K g = (K/g)^2 := min_eq_right e
      refine ⟨_,residualBlock (circuits V s) (circuits_nonempty V s) hH hX.le hg hK,?_⟩
      rw [← eq]
      have h1 := Nat.mul_le_mul_right (scale K g)
        (show residualCost n p + 1 ≤ residualCost n p + p + n + 4 by omega)
      rw [add_mul,one_mul] at h1
      omega
  obtain ⟨b,⟨A⟩,hb⟩ := aux
  have eq (d e : DecidableEq (Cube V)) : @List.toFinset _ d order = @List.toFinset _ e order := by
    rw [Subsingleton.elim d e]
  obtain ⟨S,fin,M,sz,sol⟩ := A.streaming hX order hd ((eq _ _).trans hc)
  refine ⟨S,fin,M,sz.trans (Nat.pow_le_pow_right (by decide) ?_),sol⟩
  rw [overhead, mul_assoc]
  exact Nat.mul_le_mul_left _ hb

/-- Every listing of the prefix followed by every listing of its complement.
    Lexicographic order with the high coordinates first is one such listing. -/
def CutOrder {t q a d : ℕ} (l r : List (Point t q a d)) : Prop :=
  (l ++ r).Nodup ∧ (l ++ r).toFinset = univ ∧
    l.toFinset = front t q a d ∧ ∀ u ∈ r, u ∉ front t q a d

theorem cut_exists (t q a d : ℕ) : ∃ l r : List (Point t q a d), CutOrder l r := by
  let A := front t q a d
  refine ⟨A.toList,Aᶜ.toList,?_,?_,A.toList_toFinset,?_⟩
  · rw [List.nodup_append]
    refine ⟨A.nodup_toList,Aᶜ.nodup_toList,?_⟩
    rintro x h _ k rfl
    exact (mem_compl.mp (mem_toList.mp k)) (mem_toList.mp h)
  · simp
  · exact fun _ h => mem_compl.mp (mem_toList.mp h)

/-- Exact finite form: fixed gate budget, both sides of the same Hamming gap.
    No hypothesis about circuit hardness, communication, or sampling. -/
theorem headline {n s K g : ℕ} (hn : 100 ≤ n) (hs : n ≤ s)
    (hc : circuitBits (n/10) s < 2^(n/10)) (hg : 1 ≤ g) (hk : g ≤ K) (hm : K ≤ 2^(n/4)) :
    ∃ t a d : ℕ, Fintype.card (Vars t (n/10) a d) = n ∧
      (∃ l r : List (Point t (n/10) a d), CutOrder l r) ∧
      ∀ l r : List (Point t (n/10) a d), CutOrder l r →
        (∃ (S : Type) (_ : Fintype S) (M : Machine (Point t (n/10) a d) S),
          Fintype.card S ≤ 2^(overhead n s * scale K g) ∧
          Solves (circuits (Vars t (n/10) a d) s) K g (M.run (l ++ r))) ∧
        (∀ (S R : Type) [Fintype S] [Fintype R] (B : ℕ)
          (M : R → Machine (Point t (n/10) a d) S) (w : R → ℝ),
          Fintype.card S ≤ 2^B →
          Correct (circuits (Vars t (n/10) a d) s) K g w (fun z => (M z).run (l ++ r)) →
          scale K g ≤ 4718592 * B) := by
  obtain ⟨a,d,t,W,size⟩ := sizes_exist hn hg hk hm
  have dim := (var_card t (n/10) a d).trans size.dimension
  refine ⟨t,a,d,dim,cut_exists _ _ _ _,?_⟩
  rintro l r ⟨hd,hu,hl,hr⟩
  refine ⟨upper_bound hg hk _ dim (l ++ r) hd hu,?_⟩
  intro S R _ _ B M w hB hok
  exact lower_bound size hs (exists_hard hc) l r hl hr M w hB hok

#print axioms headline
end
end Noise
