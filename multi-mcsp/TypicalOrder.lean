module

public import PrismReversal
public import PermuteSelector

@[expose] public section
noncomputable section
namespace Multi.Prism
open Finset Classical OrderReversal Lookup

-- Keep the table equality used in Program, independent of the available Fintype.
local instance (priority := high) tableEq (X : Type) : DecidableEq (Table X) :=
  inferInstanceAs (DecidableEq (Bool → Finset X → Prop))

variable {D : Type} [Fintype D]

/-- Totality only; the estimates below do not charge this truth-table circuit.
Look up the two restrictions of the function and multiplex on the guard. -/
theorem scalar_exists (f : Table D) : ∃ s, Fits {f} s := by
  let slot := fun (_ : Unit) (u : Finset D) => u
  let addr := fun u : Finset D => (u, (), u)
  let bits := fun u => univ.filter fun b => f b u
  obtain ⟨l,hp,_,out⟩ := lookup (id : D → D) id id slot addr bits
  have wire (b : Bool) : Has l.toFinset (fun _ u => f b u) := by
    have e : readTable (id : D → D) id id slot addr bits b = (fun _ u => f b u) := by
      funext x u
      have eq (v : Finset D) : Clone.matchBits id v x u ↔ u = v := by
        simp [Clone.matchBits, Finset.ext_iff]
      simp [readTable, eq, slot, addr, bits]
    rw [← e]
    exact out _ (mem_image_of_mem _ (mem_univ b))
  let a := both (guard D) (fun _ u => f true u)
  let c := both (neg (guard D)) (fun _ u => f false u)
  have e : f = either a c := by funext b u; cases b <;> simp [a,c,either,both,guard,neg]
  have p : Program (either a c :: c :: neg (guard D) :: a :: l) := by
    have h : Program (a :: l) := .cons hp (.conj (.inl (.inl rfl)) (wire true))
    have j := Program.cons h (.inv (f := guard D) (.inl (.inl rfl)))
    exact .cons (.cons j (.conj (.inr (by simp)) ((wire false).mono (by
      intro x hx; simp [hx]))))
      (.disj (.inr (by simp)) (.inr (by simp)))
  refine ⟨_,_,p,le_rfl,?_⟩
  intro g hg
  rw [mem_singleton] at hg
  exact .inr (by rw [hg.trans e]; simp)

/-- Minimum single-output gate count in the same model as the joint test. -/
def scalarPrice (f : Table D) := Nat.find (scalar_exists f)

theorem scalarPrice_le (f : Table D) (s : ℕ) : scalarPrice f ≤ s ↔ Fits {f} s := by
  refine ⟨fun h => ?_, Nat.find_min' (scalar_exists f)⟩
  obtain ⟨l,p,n,out⟩ := Nat.find_spec (scalar_exists f)
  exact ⟨l,p,n.trans h,out⟩

variable {t : ℕ} {σ : YesNumbering t} {ρ : NoNumbering t}
    (L : YesOrders σ) (L₀ : NoOrder ρ)

def yesPrice (g : Graphs (2*t)) (p : Orders (width t)) :=
  scalarPrice (selector (binaryTag (width t)) L (g,p))

def noPrice (p : Orders (width t)) :=
  scalarPrice (address (binaryTag (width t)) (fun i => (L₀ (p i)).val))

def bestPrice (g : Graphs (2*t)) := univ.inf' univ_nonempty (yesPrice L g)

theorem bestPrice_le (g : Graphs (2*t)) (s : ℕ) : bestPrice L g ≤ s ↔
    ∃ p, Fits {selector (binaryTag (width t)) L (g,p)} s := by
  simp only [bestPrice, inf'_le_iff, mem_univ, true_and, yesPrice, scalarPrice_le]

/-- At most a `2⁻ʳ` fraction of the population fails the predicate. -/
def Typical {X : Type} [Fintype X] (r : ℕ) (P : X → Prop) : Prop :=
  #{x | ¬ P x} * 2^r ≤ Fintype.card X

variable {X : Type} [Fintype X] {P Q : X → Prop} {r : ℕ}

theorem Typical.mono (h : Typical r P) (imp : ∀ x, P x → Q x) : Typical r Q := by
  unfold Typical at h ⊢
  refine (Nat.mul_le_mul_right _ (card_le_card ?_)).trans h
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _, mt (imp x) (mem_filter.mp hx).2⟩

private theorem Typical.inter (ht : 0 < t) (a : Typical (2*t) P) (b : Typical (2*t) Q) :
    Typical t (fun x => P x ∧ Q x) := by
  let A := univ.filter fun x => ¬ P x
  let B := univ.filter fun x => ¬ Q x
  have e : 2^t * 2 ≤ (2:ℕ)^(2*t) := by
    rw [← pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega)
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 2)
  rw [Nat.mul_assoc]
  refine le_trans (b := (A.card + B.card) * 2^(2*t)) ?_ ?_
  · refine Nat.mul_le_mul ((card_le_card ?_).trans (card_union_le A B)) e
    intro x hx
    simp only [A,B,mem_union,mem_filter,mem_univ,true_and]
    simp only [mem_filter] at hx
    exact not_and_or.mp hx.2
  rw [Nat.add_mul, Nat.mul_two (Fintype.card X)]
  exact Nat.add_le_add a b

private theorem width_bound (ht : 0 < t) : width t ≤ 18486*t := by
  have := (aux_spec (show 2 ≤ 36*t by omega)).2
  unfold width; omega

/-- Simultaneous lower tails with shortest binary addresses. The intersection
costs one factor two only at the outer (permutation) level. -/
theorem typical_cutoffs {k : ℕ} (hk : 27 ≤ k) (lo : 2^k ≤ 2*t) (hi : 2*t < 2^(k+1)) :
    Typical t (fun p => cutoff k (width t) < noPrice L₀ p ∧
      Typical (2*t) (fun g => cutoff k (18*t + width t) < yesPrice L g p)) ∧
    Typical (2*t) (fun g => cutoff k (18*t) < bestPrice L g) := by
  have ht : 0 < t := by
    have : 0 < 2^k := by positivity
    omega
  have bit : Fintype.card (Addr (width t)) ≤ k+16 := by
    rw [Fintype.card_fin]
    apply Nat.clog_le_of_le_pow
    rw [pow_add]; rw [pow_succ] at hi
    have := width_bound ht
    omega
  obtain ⟨a,b,c⟩ := connected_tails σ ρ (binaryTag _) L L₀ hk lo hi bit
  have G : Fintype.card (Graphs (2*t)) = (2*t).factorial^9 := by
    simp only [Graphs, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin]
  have M : Fintype.card (Orders (width t)) = (width t).factorial := by
    simp [Orders, Fintype.card_perm]
  refine ⟨Typical.inter ht ?_ ?_, ?_⟩
  · simpa only [Typical, M, not_lt, noPrice, scalarPrice_le] using b
  · simpa only [Typical, M, G, not_le, not_lt, yesPrice, scalarPrice_le] using a
  · simpa only [Typical, G, not_lt, bestPrice_le] using c

/-- Uniform control of the rounded loss, including its last partial gate. -/
private theorem cutoff_error {k B : ℕ} {ε : ℝ} (hk : 0 < k) (kt : k ≤ 2*t)
    (big : (27*18504 + 2 : ℝ) ≤ (k : ℝ)*ε) (size : B ≤ 18504*t) :
    (B : ℝ) ≤ cutoff k B + ε*t := by
  have h : k*B ≤ k*cutoff k B + (27*18504+2)*t := by
    have e := Nat.mul_div_le (27*B+k-1) k
    unfold cutoff
    rw [Nat.mul_sub_left_distrib]
    omega
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < k)
  have z := (Nat.cast_le (α := ℝ)).mpr h
  push_cast at z
  rw [mul_add, ← mul_assoc (k:ℝ) ε]
  norm_num at big
  exact z.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right big (by positivity)))

/-- Uniform additive overhead over the supplied reference order. -/
private theorem reorder {m : ℕ} (δ : ℝ)
    (perm : ∃ s : ℕ, (s:ℝ) + 1 ≤ m + δ ∧ ∀ {X : Type} [Fintype X] (p : Orders m)
      (f : Fin m → Table X) (r : ℕ), Fits {address (binaryTag m) f} r →
      Fits {address (binaryTag m) (f ∘ p)} (r+s+1))
    (f : Fin m → Table D) (p : Orders m) :
    (scalarPrice (address (binaryTag m) (f ∘ p)) : ℝ) ≤
      scalarPrice (address (binaryTag m) f) + (m:ℝ) + δ := by
  obtain ⟨s,hs,h⟩ := perm
  have le := (scalarPrice_le _ _).mpr (h p f _ ((scalarPrice_le _ _).mp le_rfl))
  have z := (Nat.cast_le (α := ℝ)).mpr le
  push_cast at z
  linarith only [z,hs]

/-- Counting and permutation bounds with no hypothesis on the references.
The exceptional fractions are at most `2⁻ᵗ` outside, `2⁻²ᵗ` inside and for
the cheapest-order assertion. Here `n = 12*t`. -/
theorem typical_eventually {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, ∀ t ≥ T, ∀ {σ : YesNumbering t} {ρ : NoNumbering t}
      (L : YesOrders σ) (L₀ : NoOrder ρ),
      (∀ p, (noPrice L₀ p : ℝ) ≤ noPrice L₀ 1 + (width t : ℝ) + ε*t ∧
        ∀ g, (yesPrice L g p : ℝ) ≤ yesPrice L g 1 + (width t : ℝ) + ε*t) ∧
      Typical t (fun p => (width t : ℝ) ≤ noPrice L₀ p + ε*t ∧
        Typical (2*t) (fun g => 18*(t:ℝ) + width t ≤ yesPrice L g p + ε*t)) ∧
      Typical (2*t) (fun g => 18*(t:ℝ) ≤ bestPrice L g + ε*t) := by
  obtain ⟨K,hK⟩ := permute_eventually 18486 (show 0 < ε/4 by positivity)
  obtain ⟨z,hz⟩ := exists_nat_gt ((27*18504+2)/ε)
  refine ⟨2^(K+z+27), ?_⟩
  intro t ht σ ρ L L₀
  let k := Nat.log 2 (2*t)
  have ht' : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hk : K+z+27 ≤ k := Nat.le_log_of_pow_le (by decide) (by omega)
  have lo : 2^k ≤ 2*t := Nat.pow_log_le_self 2 (by omega)
  have hi : 2*t < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
  have kt : k ≤ 2*t := Nat.log_le_self _ _
  have big : (27*18504 + 2 : ℝ) ≤ (k:ℝ)*ε := (div_le_iff₀ hε).mp
    (hz.le.trans (Nat.cast_le.mpr (by omega)))
  have hw := width_bound ht'
  obtain ⟨s,hs,perm⟩ := hK k (by omega) (m := width t) (by rw [pow_succ] at hi; omega)
  have overhead : (s:ℝ)+1 ≤ width t + ε*t := by
    have a := mul_le_mul_of_nonneg_left ((Nat.cast_le (α := ℝ)).mpr lo) hε.le
    have b := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr kt) hε.le
    push_cast at a b
    linarith only [a,b,big,hs]
  have step := reorder (m := width t) (D := CodeBit (36*t)) (ε*t) ⟨s,overhead,perm⟩
  have lower := fun B h => cutoff_error (t := t) (B := B) (by omega : 0 < k) kt big h
  obtain ⟨orders,best⟩ := typical_cutoffs L L₀ (by omega : 27 ≤ k) lo hi
  refine ⟨fun p => ⟨step (fun i => (L₀ i).val) p,fun g => step (fun i => (L g i).val) p⟩,
    orders.mono ?_, best.mono ?_⟩
  · rintro p ⟨a,b⟩
    refine ⟨(lower (width t) (by omega)).trans
      (add_le_add (Nat.cast_le.mpr a.le) le_rfl), b.mono ?_⟩
    intro g hg
    have u := (lower (18*t + width t) (by omega)).trans
      (add_le_add (Nat.cast_le.mpr hg.le) le_rfl)
    push_cast at u
    exact u
  · intro g hg
    have u := (lower (18*t) (by omega)).trans (add_le_add (Nat.cast_le.mpr hg.le) le_rfl)
    push_cast at u
    exact u

/-- Permuting a fixed list really minimizes over *every* listing of the columns. -/
theorem bestPrice_listings (g : Graphs (2*t)) (s : ℕ) : bestPrice L g ≤ s ↔
    ∃ e : Fin (width t) ≃ ↥(targets (code (36*t)) (aux (36*t)) (yes σ g)),
      Fits {address (binaryTag (width t)) (fun i => (e i).val)} s := by
  rw [bestPrice_le]
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨p.trans (L g),hp⟩
  · rintro ⟨e,he⟩
    refine ⟨e.trans (L g).symm,?_⟩
    simpa only [selector, Equiv.trans_apply, Equiv.apply_symm_apply] using he

/-- Inputs for the reference-selector construction only. No permutation
lookup, lower bound or guarantee about the cheapest listing is required. -/
def ReferenceBounds (δ : ℝ) : Prop :=
  (∀ g, ∃ s : ℕ, Fits {address (binaryTag (width t)) (fun i => (L g i).val)} s ∧
    (s:ℝ) ≤ 18*(t:ℝ) + δ) ∧
  ∃ s : ℕ, Fits {address (binaryTag (width t)) (fun i => (L₀ i).val)} s ∧ (s:ℝ) ≤ δ

/-- Theorem 8 for `n = 12*t`, with an explicit absolute error in gates.
The price inequalities include the strict reversal, also in reference order. -/
structure Reversal (δ : ℝ) : Prop where
  joint : ∀ g s,
    (Fits (targets (code (36*t)) (aux (36*t)) (yes σ g)) s ↔ width t + 21*t ≤ s) ∧
    (Fits (targets (code (36*t)) (aux (36*t)) (no ρ)) s ↔ width t + 24*t ≤ s)
  common : Typical t (fun p => |(noPrice L₀ p : ℝ) - width t| ≤ δ ∧
    Typical (2*t) (fun g =>
      |(yesPrice L g p : ℝ) - (width t + 18*(t:ℝ))| ≤ δ ∧ noPrice L₀ p < yesPrice L g p))
  reference : (noPrice L₀ 1 : ℝ) ≤ δ
  cheapest : Typical (2*t) (fun g =>
    |(bestPrice L g : ℝ) - 18*(t:ℝ)| ≤ δ ∧ noPrice L₀ 1 < bestPrice L g)

/-- The common permutation and cheapest-order conclusions follow from the two
reference circuits. The threshold is independent of both lists and numberings. -/
theorem reversal_step {η ε : ℝ} (hη : 0 < η) (small : η ≤ 1) (loss : 2*η ≤ ε) :
    ∃ T : ℕ, ∀ t ≥ T, ∀ {σ : YesNumbering t} {ρ : NoNumbering t}
      (L : YesOrders σ) (L₀ : NoOrder ρ), ReferenceBounds L L₀ (η*t) →
      Reversal L L₀ (ε*t) := by
  obtain ⟨T,est⟩ := typical_eventually hη
  refine ⟨T+1,?_⟩
  intro t ht σ ρ L L₀ refs
  have ht' : 0 < t := by omega
  have pos : (0:ℝ) < t := by positivity
  have err := mul_le_mul_of_nonneg_right loss pos.le
  have tight := mul_le_mul_of_nonneg_right small pos.le
  have nonneg : 0 < η*t := by positivity
  obtain ⟨uppers,orders,best⟩ := est t (by omega) L L₀
  have y (g) : (yesPrice L g 1 : ℝ) ≤ 18*(t:ℝ) + η*t := by
    obtain ⟨s,h,b⟩ := refs.1 g
    exact (Nat.cast_le.mpr ((scalarPrice_le _ _).mpr h)).trans b
  obtain ⟨s,h,b⟩ := refs.2
  have n : (noPrice L₀ 1 : ℝ) ≤ η*t := (Nat.cast_le.mpr ((scalarPrice_le _ _).mpr h)).trans b
  refine ⟨connected_joint σ ρ ht', orders.mono ?_, by linarith only [n,nonneg,err], best.mono ?_⟩
  · rintro p ⟨lo,good⟩
    have up := (uppers p).1
    refine ⟨abs_le.mpr ⟨?_,?_⟩, good.mono ?_⟩
    · linarith only [lo,nonneg,err]
    · linarith only [up,n,err]
    intro g hg
    refine ⟨abs_le.mpr ⟨?_,?_⟩,?_⟩
    · linarith only [hg,nonneg,err]
    · linarith only [(uppers p).2 g,y g,err]
    · apply (Nat.cast_lt (α := ℝ)).mp
      linarith only [hg,up,n,tight,pos]
  · intro g hg
    have le : (bestPrice L g : ℝ) ≤ yesPrice L g 1 :=
      Nat.cast_le.mpr (inf'_le (yesPrice L g) (mem_univ 1))
    refine ⟨abs_le.mpr ⟨?_,?_⟩,?_⟩
    · linarith only [hg,nonneg,err]
    · linarith only [le,y g,nonneg,err]
    · apply (Nat.cast_lt (α := ℝ)).mp
      linarith only [hg,n,tight,pos]

/-- Asymptotic join for fixed families of numberings and reference lists.
The input is precisely the uniform reference `Fits` estimates. -/
theorem reversal_of_reference {σ : ∀ t, YesNumbering t} {ρ : ∀ t, NoNumbering t}
    (L : ∀ t, YesOrders (σ t)) (L₀ : ∀ t, NoOrder (ρ t))
    (refs : ∀ η : ℝ, 0 < η → ∃ T : ℕ, ∀ t ≥ T, ReferenceBounds (L t) (L₀ t) (η*t)) :
    ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ t ≥ T, Reversal (L t) (L₀ t) (ε*t) := by
  intro ε hε
  let η := min (ε/2) 1
  have pos : 0 < η := lt_min (by positivity) zero_lt_one
  obtain ⟨T,a⟩ := reversal_step (ε := ε) pos (min_le_right _ _)
    (by linarith only [show η ≤ ε/2 from min_le_left _ _])
  obtain ⟨U,b⟩ := refs η pos
  exact ⟨max T U,fun t ht => a t ((max_le_iff.mp ht).1) _ _ (b t (max_le_iff.mp ht).2)⟩

#check typical_eventually
#check reversal_step
#check reversal_of_reference
#print axioms bestPrice_listings
#print axioms reversal_step
#print axioms reversal_of_reference
#print axioms typical_eventually
#print axioms scalarPrice_le
#print axioms bestPrice_le
#print axioms typical_cutoffs
end Multi.Prism
