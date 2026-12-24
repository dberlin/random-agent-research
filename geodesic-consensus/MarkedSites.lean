module

public import ReferencePrice

@[expose] public section
namespace GeodesicConsensus.Reference.Turn
open Finset Equiv
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {S : Word I}

/-- Labels off the active class are never read at a legal turn. -/
def label (t : Turn S) (y : Word I) (i : I) : Bool :=
  if hi : y i = t.b then decide (⟨i,hi⟩ ∈ t.red y) else false

def mark (t : Turn S) (j : I) (σ : Perm I) := t.label (t.Y ∘ σ) (σ.symm j)

omit [DecidableEq I] in
private lemma restrict_sum (s y : Word I) (a b : Bool) (g : I → ℝ) :
    ∑ i ∈ candidates s y a b, g i = ∑ i : Sites y b, if s i.val = a then g i.val else 0 := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun i _ => i.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ => rfl)
  · intro i hi; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2,i.property⟩
  · intro i hi
    obtain ⟨_,ha,hb⟩ := mem_filter.mp hi
    exact ⟨⟨i,hb⟩,mem_filter.mpr ⟨mem_univ _,ha⟩,rfl⟩

private lemma count_side {X : Type} [Fintype X] (R : Finset X) (x : Word X) (a : Bool) :
    (∑ i ∈ R, if x i = a then (1:ℝ) else 0) =
      if a then (Split.red R x : ℝ) else R.card - (Split.red R x : ℝ) := by
  have h (i : X) : (if x i = a then (1:ℝ) else 0) =
      if a then ((x i).toNat : ℝ) else 1 - ((x i).toNat : ℝ) := by cases a <;> cases x i <;> norm_num
  simp_rw [h]
  cases a <;> simp [Split.red,sum_sub_distrib]

private lemma counts (t : Turn S) (s y : Word I) (a : Bool) (live : (joint S t.Y s y).Nonempty) :
    let X := Split.red (t.red y) (splitWord s y t.b)
    ((candidates s y a t.b).card : ℝ) = (if a then (t.k:ℝ) else t.q - (t.k:ℝ)) ∧
    (∑ i ∈ candidates s y a t.b, ((t.label y i).toNat : ℝ)) =
      (if a then (X:ℝ) else (t.red y).card - (X:ℝ)) := by
  intro X
  obtain ⟨σ,hσ⟩ := live
  obtain ⟨_,start,vertex⟩ := mem_filter.mp hσ
  have sz := t.size (y := y) (σ := σ) (mem_filter.mpr ⟨mem_univ _,vertex⟩)
  have wt : ones (splitWord s y t.b) = t.k := by
    let u : Sites y t.b ≃ Sites t.Y t.b := σ.subtypeEquiv fun i => by
      change y i = t.b ↔ (t.Y ∘ σ) i = t.b
      rw [vertex]
    rw [← start]
    exact Equiv.sum_comp u (fun i => (S i.val).toNat)
  constructor
  · have e := restrict_sum s y a t.b (fun _ => 1)
    rw [sum_const,nsmul_eq_mul,mul_one] at e
    rw [e]
    have side := count_side univ (splitWord s y t.b) a
    rw [card_univ,sz,show Split.red univ (splitWord s y t.b) = t.k from wt] at side
    exact side
  · rw [restrict_sum]
    refine Eq.trans ?_ (count_side (t.red y) (splitWord s y t.b) a)
    conv_rhs =>
      rw [show t.red y = univ.filter (fun i => i ∈ t.red y) by ext; simp, sum_filter]
    apply sum_congr rfl; intro i _
    by_cases h : i ∈ t.red y <;> by_cases e : s i.val = a <;> simp [label,i.property,h,splitWord,e]

private lemma marked_sum (t : Turn S) (s y : Word I) (j : I) (hj : t.Y j = t.b)
    (live : (joint S t.Y s y).Nonempty) :
    let X : ℝ := Split.red (t.red y) (splitWord s y t.b)
    (∑ σ ∈ joint S t.Y s y, ((t.mark j σ).toNat : ℝ)) =
      (joint S t.Y s y).card * (if S j then X / t.k else ((t.red y).card-X) / (t.q-(t.k:ℝ))) := by
  intro X
  have eq := uniform_site S t.Y s y j (fun i => ((t.label y i).toNat : ℝ))
  dsimp only at eq
  have e : (∑ σ ∈ joint S t.Y s y, ((t.mark j σ).toNat : ℝ)) =
      ∑ σ ∈ joint S t.Y s y, ((t.label y (σ.symm j)).toNat : ℝ) := by
    refine sum_congr rfl fun σ h => ?_
    rw [mark,(mem_filter.mp h).2.2]
  obtain ⟨size,red⟩ := t.counts s y (S j) live
  rw [hj,size,red] at eq
  rw [e]
  have p : (0:ℝ) < t.k := by exact_mod_cast (t.left : 0 < t.k)
  have q : (0:ℝ) < t.q - (t.k:ℝ) := sub_pos.mpr (by exact_mod_cast (t.right : t.k < t.q))
  cases a : S j <;> simp only [a,Bool.false_eq_true,↓reduceIte] at eq ⊢
  · rw [← mul_div_assoc,eq_div_iff q.ne',mul_comm]; exact eq
  · rw [← mul_div_assoc,eq_div_iff p.ne',mul_comm]; exact eq

/-- Unnormalized mismatch on the real fibre, for either orientation of the
    insertion/deletion pair. The empty-fibre equality is literal. -/
theorem imbalance (t : Turn S) (s y : Word I) (i j : I) (hi : t.Y i = t.b) (hj : t.Y j = t.b)
    (opp : S i ≠ S j) :
    |(∑ σ ∈ joint S t.Y s y, ((t.mark i σ).toNat : ℝ)) -
      (∑ σ ∈ joint S t.Y s y, ((t.mark j σ).toNat : ℝ))| = ∑ σ ∈ joint S t.Y s y, t.price σ := by
  rcases (joint S t.Y s y).eq_empty_or_nonempty with empty|live
  · simp [empty]
  let X : ℝ := Split.red (t.red y) (splitWord s y t.b)
  let K : ℝ := (t.red y).card
  have p : (0:ℝ) < t.k := by exact_mod_cast (t.left : 0 < t.k)
  have q : (0:ℝ) < t.q - (t.k:ℝ) := sub_pos.mpr (by exact_mod_cast (t.right : t.k < t.q))
  have diff : |X / t.k - (K-X) / (t.q-(t.k:ℝ))| = Split.variation (t.red y) t.k (splitWord s y t.b) := by
    obtain ⟨σ,hs⟩ := live
    have sz := t.size (y := y) (σ := σ) (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hs).2.2⟩)
    rw [Split.variation,sz,div_sub_div _ _ p.ne' q.ne',abs_div,abs_of_pos (mul_pos p q)]
    congr 2
    unfold X K
    ring
  have constant : (∑ σ ∈ joint S t.Y s y, t.price σ) =
      (joint S t.Y s y).card * Split.variation (t.red y) t.k (splitWord s y t.b) := by
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_congr rfl fun σ hs => ?_
    obtain ⟨_,start,vertex⟩ := mem_filter.mp hs
    rw [price,start,vertex]
  rw [constant,← diff,t.marked_sum s y i hi live,t.marked_sum s y j hj live,← mul_sub,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg _)]
  congr 1
  cases a : S i <;> cases b : S j <;> simp only [a,b,Bool.false_eq_true,↓reduceIte] at opp ⊢
  · exact (opp rfl).elim
  · exact abs_sub_comm _ _
  · rfl
  · exact (opp rfl).elim

end
end GeodesicConsensus.Reference.Turn
