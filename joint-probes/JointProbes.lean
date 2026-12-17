module

public import FiniteGame
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Finite weighted discovery bounds. `past j` is the information just before patch j.
A fixed advice string names a family of lists indexed only by that information. -/

namespace JointProbes
open Finset
open scoped Classical

variable {Ω H X A : Type*} [Fintype Ω] [Fintype H]

noncomputable def mass (w : Ω → ℝ) (P : Ω → Prop) : ℝ :=
  ∑ ω ∈ univ.filter P, w ω

theorem cover_le (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    {ι : Type*} (s : Finset ι) (P : Ω → Prop) (E : ι → Ω → Prop)
    (hc : ∀ ω, P ω → ∃ i ∈ s, E i ω) : mass w P ≤ ∑ i ∈ s, mass w (E i) := by
  simp only [mass, sum_filter]
  rw [sum_comm (s := s)]
  refine sum_le_sum fun ω _ => ?_
  have hn : ∀ i ∈ s, 0 ≤ (if E i ω then w ω else 0) := by
    intro i _
    split <;> [exact hw ω; exact le_rfl]
  split
  · next hp =>
      obtain ⟨i, hi, he⟩ := hc ω hp
      simpa only [ite_eq_left he] using single_le_sum hn hi
  · exact sum_nonneg hn

theorem split_mass (w : Ω → ℝ) (P : Ω → Prop) (f : Ω → H) :
    mass w P = ∑ h, mass w (fun ω => P ω ∧ f ω = h) := by
  unfold mass
  rw [← sum_fiberwise (univ.filter P) f w]
  refine sum_congr rfl fun h _ => ?_
  congr 1
  ext
  simp

/-- One shared comparison path can meet at most s pairwise disjoint patches, even
when the path depends on the voter. Sum the probabilities over all the rivals. -/
theorem pooled_hits {ι : Type*} [Fintype ι] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (total : ∑ ω, w ω = 1) (patch : ι → Finset X)
    (disjoint : ∀ i j x, x ∈ patch i → x ∈ patch j → i = j)
    (path : Ω → Finset X) (s : ℕ) (size : ∀ ω, (path ω).card ≤ s) :
    ∑ i, mass w (fun ω => ∃ x ∈ path ω, x ∈ patch i) ≤ s := by
  simp only [mass, sum_filter]
  rw [sum_comm, ← mul_one (s : ℝ), ← total, mul_sum]
  refine sum_le_sum fun ω _ => ?_
  let hitSet := univ.filter (fun i => ∃ x ∈ path ω, x ∈ patch i)
  have chooseRow : ∀ i : hitSet, ∃ x : path ω, x.val ∈ patch i.val := by
    intro i
    obtain ⟨x, hx, he⟩ := (mem_filter.mp i.property).2
    exact ⟨⟨x, hx⟩, he⟩
  choose row hrow using chooseRow
  have inj : Function.Injective row := by
    intro i j he
    exact Subtype.ext (disjoint i.val j.val (row j).val (he ▸ hrow i) (hrow j))
  have hc : hitSet.card ≤ (path ω).card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective row inj
  have hsum : ∑ _i ∈ hitSet, w ω ≤ s * w ω := by
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hc.trans (size ω))) (hw ω)
  simp only [hitSet, sum_filter] at hsum
  refine le_trans (sum_le_sum fun i _ => ?_) hsum
  by_cases he : ∃ x ∈ path ω, x ∈ patch i <;> simp [he]

/-- No independence of different stages is assumed. Earlier patches and histories are
readable from any later history. A single row has conditional hit probability at most p. -/
structure Process (Ω H X : Type*) [Fintype Ω] (T : ℕ) (p : ℝ) where
  weight : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ weight ω
  total : mass weight (fun _ => True) = 1
  past : ℕ → Ω → H
  patch : ℕ → Ω → Finset X
  readable : ∀ i j, i < j → j < T → ∀ ω ω', past j ω = past j ω' →
    past i ω = past i ω' ∧ patch i ω = patch i ω'
  marginal : ∀ j, j < T → ∀ h x,
    mass weight (fun ω => x ∈ patch j ω ∧ past j ω = h) ≤
      p * mass weight (fun ω => past j ω = h)

namespace Process
variable {T B : ℕ} {p : ℝ} (d : Process Ω H X T p)

def hit (q : ℕ → H → Finset X) (j : ℕ) (ω : Ω) : Prop :=
  ∃ x ∈ q j (d.past j ω), x ∈ d.patch j ω

noncomputable def discoveries (q : ℕ → H → Finset X) (ω : Ω) : ℕ :=
  ((range T).filter fun j => d.hit q j ω).card

private theorem one_stage (hp : 0 ≤ p) (q : ℕ → H → Finset X)
    (size : ∀ j h, (q j h).card ≤ B) {j : ℕ} (hj : j < T)
    (P : Ω → Prop) (stable : ∀ ω ω', d.past j ω = d.past j ω' → P ω → P ω') :
    mass d.weight (fun ω => d.hit q j ω ∧ P ω) ≤ (B * p) * mass d.weight P := by
  rw [split_mass _ _ (d.past j), split_mass _ P (d.past j), mul_sum]
  refine sum_le_sum fun h _ => ?_
  by_cases ha : ∃ ω, P ω ∧ d.past j ω = h
  · obtain ⟨a, hpa, hfa⟩ := ha
    have eq : (fun ω => P ω ∧ d.past j ω = h) = (fun ω => d.past j ω = h) := by
      funext ω
      exact propext ⟨And.right, fun e => ⟨stable a ω (hfa.trans e.symm) hpa, e⟩⟩
    rw [eq]
    have hmass : 0 ≤ mass d.weight (fun ω => d.past j ω = h) :=
      sum_nonneg fun ω _ => d.nonneg ω
    refine (cover_le d.weight d.nonneg (q j h) _
      (fun x ω => x ∈ d.patch j ω ∧ d.past j ω = h) ?_).trans ?_
    · rintro ω ⟨⟨⟨x, hx, he⟩, _⟩, hf⟩
      exact ⟨x, hf ▸ hx, he, hf⟩
    · refine (sum_le_sum fun x _ => d.marginal j hj h x).trans ?_
      rw [sum_const, nsmul_eq_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (size j h)) (mul_nonneg hp hmass)
  · have hn : ∀ ω, ¬(P ω ∧ d.past j ω = h) := not_exists.mp ha
    have hn' : ∀ ω, ¬((d.hit q j ω ∧ P ω) ∧ d.past j ω = h) :=
      fun ω e => hn ω ⟨e.1.2, e.2⟩
    simp only [mass, sum_filter, ite_eq_right (hn _), ite_eq_right (hn' _), sum_const_zero,
      mul_zero, le_refl]

/-- Prescribing h distinct successes costs h conditional probability factors. -/
theorem prescribed (hp : 0 ≤ p) (q : ℕ → H → Finset X)
    (size : ∀ j h, (q j h).card ≤ B) (s : Finset ℕ) (hs : s ⊆ range T) :
    mass d.weight (fun ω => ∀ j ∈ s, d.hit q j ω) ≤ (B * p) ^ s.card := by
  induction s using Finset.induction_on_max with
  | empty => simpa using d.total.le
  | insert j s hlt ih =>
    have hj := mem_range.mp (hs (mem_insert_self j s))
    have hnot : j ∉ s := fun h => (hlt j h).false
    have ss : s ⊆ range T := fun i hi => hs (mem_insert_of_mem hi)
    simp only [forall_mem_insert, card_insert_of_notMem hnot, pow_succ']
    refine (d.one_stage hp q size hj (fun ω => ∀ i ∈ s, d.hit q i ω) ?_).trans
      (mul_le_mul_of_nonneg_left (ih ss) (by positivity))
    intro ω ω' e hw i hi
    obtain ⟨ef, ed⟩ := d.readable i j (hlt i hi) hj ω ω' e
    unfold hit
    rw [← ef, ← ed]
    exact hw i hi

/-- A union over the advice alphabet, not a conditional bound given accurate advice. -/
theorem advice_tail (hp : 0 ≤ p) (adv : Finset A) (q : A → ℕ → H → Finset X)
    (size : ∀ a j h, (q a j h).card ≤ B) (k : ℕ) :
    mass d.weight (fun ω => ∃ a ∈ adv, k ≤ d.discoveries (q a) ω) ≤
      adv.card * ((T.choose k : ℝ) * (B * p) ^ k) := by
  refine (cover_le d.weight d.nonneg adv _
    (fun a ω => k ≤ d.discoveries (q a) ω) (fun _ h => h)).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun a _ => ?_
  refine (cover_le d.weight d.nonneg ((range T).powersetCard k) _
    (fun s ω => ∀ j ∈ s, d.hit (q a) j ω) ?_).trans ?_
  · intro ω hk
    obtain ⟨s, hs⟩ := powersetCard_nonempty.mpr
      (show k ≤ ((range T).filter fun j => d.hit (q a) j ω).card from hk)
    obtain ⟨hsub, hc⟩ := mem_powersetCard.mp hs
    exact ⟨s, mem_powersetCard.mpr ⟨hsub.trans (filter_subset _ _), hc⟩,
      fun j hj => (mem_filter.mp (hsub hj)).2⟩
  · calc
      _ ≤ ∑ _s ∈ (range T).powersetCard k, (B * p) ^ k := by
        refine sum_le_sum fun s hs => ?_
        obtain ⟨hsub, hc⟩ := mem_powersetCard.mp hs
        exact hc ▸ d.prescribed hp (q a) (size a) s hsub
      _ = _ := by rw [sum_const, nsmul_eq_mul, card_powersetCard, card_range]

/-- The predictor may be chosen after seeing all patches. Its advice length may depend
on the *cap* for prior discoveries; the simulation need only work below that cap. -/
theorem cumulative_tail (hp : 0 ≤ p) (r : ℕ) (adv : ℕ → Finset A)
    (q : ℕ → A → ℕ → H → Finset X) (size : ∀ i a j h, (q i a j h).card ≤ B)
    (count : ℕ → Ω → ℕ) (cap step : ℕ → ℕ)
    (init : ∀ ω, count 0 ω ≤ cap 0)
    (grow : ∀ i < r, cap i + step i ≤ cap (i + 1))
    (simulation : ∀ i < r, ∀ ω, count i ω ≤ cap i → ∃ a ∈ adv i,
      count (i + 1) ω ≤ count i ω + d.discoveries (q i a) ω) :
    mass d.weight (fun ω => cap r < count r ω) ≤
      ∑ i ∈ range r, (adv i).card * ((T.choose (step i) : ℝ) * (B * p) ^ step i) := by
  refine (cover_le d.weight d.nonneg (range r) _
    (fun i ω => ∃ a ∈ adv i, step i ≤ d.discoveries (q i a) ω) ?_).trans
      (sum_le_sum fun i _ => d.advice_tail hp (adv i) (q i) (size i) (step i))
  intro ω hbad
  by_contra h
  have ok : ∀ k ≤ r, count k ω ≤ cap k := by
    intro k
    induction k with
    | zero => exact fun _ => init ω
    | succ i ih =>
      intro hi
      have prev := ih (Nat.le_of_succ_le hi)
      obtain ⟨a, ha, hcount⟩ := simulation i hi ω prev
      have few : d.discoveries (q i a) ω < step i :=
        lt_of_not_ge fun he => h ⟨i, mem_range.mpr hi, a, ha, he⟩
      exact hcount.trans ((Nat.add_le_add prev few.le).trans (grow i hi))
  exact (ok r le_rfl).not_gt hbad

end Process
end JointProbes

#print axioms JointProbes.pooled_hits
#print axioms JointProbes.Process.prescribed
#print axioms JointProbes.Process.advice_tail
#print axioms JointProbes.Process.cumulative_tail
