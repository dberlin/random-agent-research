module

public import ChartCompressRefine

@[expose] public section
namespace SphericalCovering.ChartMiddle.Cost.Compress
open ChartGaussian.Inversion ChartGaussian.TestData ChartGaussian.Envelope Finset
open scoped Classical

variable {k n : ℕ}

abbrev Term := ℤ × Pattern

def insertSigned (a : Term) : Terms → Terms
  | [] => [a]
  | b :: t =>
    if a.2 = b.2 ∧ 0 ≤ a.1 * b.1 then (a.1+b.1,b.2) :: t
    else if b.2 < a.2 then a :: b :: t else b :: insertSigned a t

def combine (t : Terms) := t.foldr insertSigned []

noncomputable def side (s : Bool) (I : Enclosure) := if s then I.lo else I.hi

noncomputable def evalTerm (s : Bool) (f : Pattern → Enclosure) (a : Term) :=
  side s (endpoint (f a.2) a.1)

private lemma add_endpoint (I : Enclosure) (s : Bool) (a b : ℤ) (h : 0 ≤ a*b) :
    side s (endpoint I (a+b : ℤ)) = side s (endpoint I a) + side s (endpoint I b) := by
  have hm : 0 ≤ (a : ℝ)*b := by exact_mod_cast h
  suffices (I.lo*a ≤ I.hi*a ∧ I.lo*b ≤ I.hi*b) ∨ (I.hi*a ≤ I.lo*a ∧ I.hi*b ≤ I.lo*b) by
    rcases this with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> cases s <;>
      simp [side,endpoint,mul_add,ha,hb,add_le_add ha hb]
  rcases le_total I.lo I.hi with he | he <;> rcases mul_nonneg_iff.mp hm with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact .inl ⟨mul_le_mul_of_nonneg_right he ha,mul_le_mul_of_nonneg_right he hb⟩
  · exact .inr ⟨mul_le_mul_of_nonpos_right he ha,mul_le_mul_of_nonpos_right he hb⟩
  · exact .inr ⟨mul_le_mul_of_nonneg_right he ha,mul_le_mul_of_nonneg_right he hb⟩
  · exact .inl ⟨mul_le_mul_of_nonpos_right he ha,mul_le_mul_of_nonpos_right he hb⟩

lemma combine_sum (s : Bool) (f : Pattern → Enclosure) (t : Terms) :
    ((combine t).map (evalTerm s f)).sum = (t.map (evalTerm s f)).sum := by
  have hi (a : Term) (l : Terms) : ((insertSigned a l).map (evalTerm s f)).sum =
      evalTerm s f a + (l.map (evalTerm s f)).sum := by
    induction l with
    | nil => simp [insertSigned]
    | cons b l ih =>
      rw [insertSigned]
      split
      · next h => simp only [List.map_cons,List.sum_cons,evalTerm,h.1,add_endpoint _ _ _ _ h.2,add_assoc]
      · split <;> simp [ih,add_left_comm]
  induction t with
  | nil => rfl
  | cons a t ih => simp only [combine,List.foldr_cons,hi,List.map_cons,List.sum_cons] at ih ⊢; rw [ih]

/-- The order of the two slots of each row edge is false, true. -/
def address (k : ℕ) : Slot k ≃ Fin (k*2) :=
  (Equiv.prodCongr (Equiv.refl _) finTwoEquiv.symm).trans finProdFinEquiv

def vertex (r : Row k) (i : Slot k) := if i.2 then (r.edges i.1).2 else (r.edges i.1).1

def owners (r : Row k) := List.ofFn fun i => (vertex r ((address k).symm i)).val

def terms (r : Row k) : Terms :=
  combine ((words (owners r)).map fun w => (mu r.vertices w,pattern w))

lemma orient {τ : Setoid (Slot k)} {r : Row k} (h : Matches τ r) :
    ∃ (v : Quotient τ ≃ Fin r.vertices) (e : Slot k ≃ Fin (owners r).length),
      ∀ i, (v (Quotient.mk τ i)).val = atN (owners r) (e i) := by
  obtain ⟨v,σ,h⟩ := h
  have hh (i) : ∃ p : Equiv.Perm Bool, ∀ b,
      v (Quotient.mk τ (i,b)) = vertex r (σ i,p b) := by
    rcases h i with he|he
    · refine ⟨Equiv.refl _,?_⟩; rintro (_|_) <;> simp [vertex,he]
    · refine ⟨Equiv.swap false true,?_⟩; rintro (_|_) <;> simp [vertex,he]
  choose p hp using hh
  let t : Equiv.Perm (Slot k) := (Equiv.prodCongrRight p).trans (Equiv.prodCongr σ (Equiv.refl _))
  have hn : k*2 = (owners r).length := by simp [owners]
  refine ⟨v,t.trans ((address k).trans (finCongr hn)),?_⟩
  rintro ⟨i,b⟩
  rw [hp]
  change _ = atN (owners r) ((address k) (σ i,p i b))
  have hj := ((address k) (σ i,p i b)).isLt
  simp [owners,hj]

lemma coeff_eq {τ : Setoid (Slot k)} {r : Row k} (h : Matches τ r)
    {I : Setoid (Slot k) → Enclosure} {f : Pattern → Enclosure}
    (hc : Compatible n I f) (hn : k*2 ≤ n) : coefficient I τ = contract f (terms r) := by
  obtain ⟨v,e,hv⟩ := orient h
  have ht (i j) : τ i j ↔ atN (owners r) (e i) = atN (owners r) (e j) := by
    rw [← hv,← hv,Fin.val_inj,v.injective.eq_iff,Quotient.eq]
  have hs (s : Bool) : (∑ π, side s (endpoint (I π) (mobius π τ))) =
      ((terms r).map (evalTerm s f)).sum := by
    let F := fun π => side s (endpoint (I π) (mobius π τ))
    have hh : (∑ π, F π) = ∑ π : Setoid (Slot k) with π ≤ τ, F π := by
      rw [sum_filter]
      refine sum_congr rfl fun π _ => ?_
      by_cases hh : π ≤ τ
      · simp [hh]
      · simp [hh,F,mobius_zero hh,endpoint,side]
    rw [hh,← part_sum e τ ht,terms,combine_sum,List.map_map]
    refine congrArg List.sum (List.map_congr_left fun w hw => ?_)
    simp only [F,Function.comp_apply,evalTerm,mu_eq e hw v hv,
      term_eq hc (by simpa [owners] using hn : (owners r).length ≤ n) e hw]
  exact congrArg₂ Enclosure.mk (hs true) (hs false)

end SphericalCovering.ChartMiddle.Cost.Compress
