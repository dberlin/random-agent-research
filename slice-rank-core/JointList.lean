module

public import JointExtract
public import JointGroup

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular
open Classical Submodule Module

variable {A F : Type} [Field F] {X : A → Type} {R : Set (Pattern A)}
    {T : (∀ i, X i) → F} {l : ℕ}

/-- Keep the supplied factors, not just existence of a realization with this list. -/
structure Supplied (R : Set (Pattern A)) (T : (∀ i, X i) → F) (l : ℕ) where
  pat : Fin l → Pattern A
  ok : ∀ i, pat i ∈ R
  f : Fin l → Finset A → (∀ i, X i) → F
  dep : ∀ i B, B ∈ (pat i).parts → ∀ x y, (∀ j ∈ B, x j = y j) → f i B x = f i B y
  eq : ∀ x, T x = ∑ i, ∏ B ∈ (pat i).parts, f i B x

theorem admits_iff_supplied : Admits R T l ↔ Nonempty (Supplied R T l) := by
  constructor
  · rintro ⟨p, ok, f, dep, eq⟩
    exact ⟨⟨p, ok, f, dep, eq⟩⟩
  · rintro ⟨d⟩
    exact ⟨d.pat, d.ok, d.f, d.dep, d.eq⟩

namespace Supplied
variable [Fintype A] (d : Supplied R T l) (p q : A)

def single (i : Fin l) : Prop := (d.pat i).parts = {{p}, Finset.univ.erase p}
def pair (i : Fin l) : Prop := PairShape p q (d.pat i)
def other (i : Fin l) : Prop := ¬d.pair p q i ∧ ¬d.single p i ∧ ¬d.single q i

def singles (x₀ : ∀ i, X i) (i : Subtype (d.single p)) := singleGen p (d.f i) x₀
def pairs (x₀ : ∀ i, X i) (i : Subtype (d.pair p q)) := pairGen p q (d.pat i) (d.f i) x₀

variable {p q} {r : A}

private theorem exclusive (ne : p ≠ q) (rp : r ≠ p) (rq : r ≠ q) (i : Fin l) :
    (d.single p i → ¬d.single q i) ∧ (d.pair p q i → ¬d.single p i ∧ ¬d.single q i) := by
  have absent (a b : A) (ab : a ≠ b) (ra : r ≠ a) (rb : r ≠ b)
      (ha : d.single a i) : ({b} : Finset A) ∉ (d.pat i).parts := by
    have h : ({b} : Finset A) ≠ Finset.univ.erase a := by
      intro e
      have hr : r ∈ ({b} : Finset A) := by rw [e]; simp [ra]
      exact rb (Finset.mem_singleton.mp hr)
    simp [show (d.pat i).parts = _ from ha, h, ab.symm]
  constructor
  · intro hp hq
    exact absent p q ne rp rq hp (by rw [show (d.pat i).parts = _ from hq]; simp)
  · rintro (h | h)
    · have m : ({p,q} : Finset A) ∈ (d.pat i).parts := by rw [h]; simp
      constructor
      · intro hp
        rw [show (d.pat i).parts = _ from hp, Finset.mem_insert, Finset.mem_singleton] at m
        rcases m with e | e
        · exact ne.symm (Finset.mem_singleton.mp (e ▸ (by simp : q ∈ ({p,q} : Finset A))))
        · exact (Finset.notMem_erase p Finset.univ) (e ▸ (by simp : p ∈ ({p,q} : Finset A)))
      · intro hq
        rw [show (d.pat i).parts = _ from hq, Finset.mem_insert, Finset.mem_singleton] at m
        rcases m with e | e
        · exact ne (Finset.mem_singleton.mp (e ▸ (by simp : p ∈ ({p,q} : Finset A))))
        · exact (Finset.notMem_erase q Finset.univ) (e ▸ (by simp : q ∈ ({p,q} : Finset A)))
    · exact ⟨fun hp => absent p q ne rp rq hp (by rw [h]; simp),
        fun hq => absent q p ne.symm rq rp hq (by rw [h]; simp)⟩

private theorem sum_part {M : Type} [AddCommMonoid M] (s : Fin l → Prop)
    [DecidablePred s] (v : Fin l → M) :
    (∑ i : Subtype s, v i) = ∑ i, if s i then v i else 0 := by
  rw [← Finset.sum_filter, Finset.sum_subtype _ (fun i => by simp : ∀ i, i ∈ Finset.univ.filter s ↔ s i)]

private theorem split {M : Type} [AddCommMonoid M] (ne : p ≠ q) (rp : r ≠ p) (rq : r ≠ q)
    (v : Fin l → M) :
    ∑ i, v i = (∑ i : Subtype (d.other p q), v i) + ((∑ i : Subtype (d.pair p q), v i) +
      (∑ i : Subtype (d.single p), v i) + ∑ i : Subtype (d.single q), v i) := by
  simp only [sum_part, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨h,k⟩ := d.exclusive ne rp rq i
  by_cases a : d.pair p q i
  · simp [other, a, (k a).1, (k a).2]
  by_cases b : d.single p i
  · simp [other, a, b, h b]
  by_cases c : d.single q i <;> simp [other, a, b, c]

/-- Split exactly once per position, even if the same pattern occurs repeatedly.
The third axis distinguishes the two singleton bipartitions. -/
theorem presentation [∀ i, Fintype (X i)] (ne : p ≠ q) (rp : r ≠ p) (rq : r ≠ q)
    (x₀ : ∀ i, X i) :
    ∃ P : PairPresentation R p q T (d.pairs p q x₀) (∀ i, X i), P.cost ≤ l ∧
      P.U = span F (Set.range (d.singles p x₀)) ∧ P.V = span F (Set.range (d.singles q x₀)) := by
  let term (i : Fin l) (x : ∀ i, X i) := ∏ B ∈ (d.pat i).parts, d.f i B x
  let H (x : ∀ i, X i) := ∑ i : Subtype (d.other p q), term i x
  have rest : Admits R H (Fintype.card (Subtype (d.other p q))) := by
    apply admits_sum (fun i : Subtype (d.other p q) => term i)
    exact fun i => ⟨fun _ => d.pat i, fun _ => d.ok i, fun _ => d.f i, fun _ => d.dep i,
      fun x => by simp [term]⟩
  have full (i : Subtype (d.pair p q)) :=
    extract_pair ne (d.pat i) (d.ok i) i.property (d.f i) (d.dep i) x₀
  choose c dc ec using fun i => (full i).2
  choose u du eu using fun i : Subtype (d.single p) =>
    extract_single p (d.pat i) i.property (d.f i) (d.dep i) x₀
  choose v dv ev using fun i : Subtype (d.single q) =>
    extract_single q (d.pat i) i.property (d.f i) (d.dep i) x₀
  have eq (x : ∀ i, X i) := (d.eq x).trans (d.split ne rp rq (fun i => term i x))
  obtain ⟨P, hn, hU, hV⟩ := group_terms ne x₀ T H _ rest (d.pairs p q x₀) (fun i => (full i).1)
    (d.singles p x₀) (d.singles q x₀) (fun i => ⟨_, d.ok i, i.property⟩)
    (fun i => ⟨_, d.ok i, i.property⟩) c u v dc du dv (by
      intro x
      refine (eq x).trans (congrArg (H x + ·) ?_)
      exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ec i x)
        (Finset.sum_congr rfl fun i _ => eu i x)) (Finset.sum_congr rfl fun i _ => ev i x))
  refine ⟨P, ?_, hU, hV⟩
  have count := d.split ne rp rq (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_fin] at count
  rw [PairPresentation.cost, hn, hU, hV]
  apply le_trans _ count.ge
  exact Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_left
    (finrank_range_le_card (d.singles p x₀)) _) (finrank_range_le_card (d.singles q x₀))) _

#check admits_iff_supplied
#print axioms admits_iff_supplied
#check presentation
#print axioms presentation
end Supplied
end SliceCore.Block.Rectangular
