module
public import Advice
public import Spread

@[expose] public section

namespace JointProbes
open Finset
open scoped Classical

namespace Process
variable {Ω H X A : Type*} [Fintype Ω] [Fintype H]
variable {T : ℕ} {p : ℝ} (d : Process Ω H X T p)

/-- A prescription requests `m j` distinct rows of patch j, named from its
history. A repeated or absent slot must not receive credit for a new row. -/
def matchesRows (q : ℕ → H → Finset X) (m : ℕ → ℕ) (j : ℕ) (ω : Ω) : Prop :=
  (q j (d.past j ω)).card = m j ∧ q j (d.past j ω) ⊆ d.patch j ω

def SpreadBound (d : Process Ω H X T p) : Prop :=
  ∀ j, j < T → ∀ h (rows : Finset X),
    mass d.weight (fun ω => rows ⊆ d.patch j ω ∧ d.past j ω = h) ≤
      p ^ rows.card * mass d.weight (fun ω => d.past j ω = h)

/-- Conditional subset bounds multiply even for multiple hits at one stage. -/
theorem multi_prescribed (hp : 0 ≤ p) (spread : d.SpreadBound)
    (q : ℕ → H → Finset X) (m : ℕ → ℕ) (s : Finset ℕ) (hs : s ⊆ range T) :
    mass d.weight (fun ω => ∀ j ∈ s, d.matchesRows q m j ω) ≤ p ^ (∑ j ∈ s, m j) := by
  induction s using Finset.induction_on_max with
  | empty => simpa using d.total.le
  | insert j s hlt ih =>
    have hj := mem_range.mp (hs (mem_insert_self j s))
    have hnot : j ∉ s := fun h => (hlt j h).false
    have ss : s ⊆ range T := fun i hi => hs (mem_insert_of_mem hi)
    let P := fun ω => ∀ i ∈ s, d.matchesRows q m i ω
    simp only [forall_mem_insert, sum_insert hnot, pow_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih ss) (pow_nonneg hp (m j)))
    change mass d.weight (fun ω => d.matchesRows q m j ω ∧ P ω) ≤ p ^ m j * mass d.weight P
    rw [split_mass _ _ (d.past j), split_mass _ P (d.past j), mul_sum]
    refine sum_le_sum fun h _ => ?_
    by_cases ha : ∃ ω, (d.matchesRows q m j ω ∧ P ω) ∧ d.past j ω = h
    · obtain ⟨a, ⟨hm, prev⟩, he⟩ := ha
      have size := hm.1
      rw [he] at size
      have eq : (fun ω => P ω ∧ d.past j ω = h) = (fun ω => d.past j ω = h) := by
        funext ω
        refine propext ⟨And.right, fun e => ⟨?_, e⟩⟩
        intro i hi
        obtain ⟨ef, ed⟩ := d.readable i j (hlt i hi) hj a ω (he.trans e.symm)
        unfold matchesRows
        rw [← ef, ← ed]
        exact prev i hi
      rw [eq, ← size]
      refine le_trans ?_ (spread j hj h (q j h))
      unfold mass
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun ω _ _ => d.nonneg ω)
      intro ω hw
      simp only [mem_filter, mem_univ, true_and] at hw ⊢
      obtain ⟨⟨hit, _⟩, eh⟩ := hw
      exact ⟨eh ▸ hit.2, eh⟩
    · have hn := not_exists.mp ha
      have nn : 0 ≤ mass d.weight (fun ω => P ω ∧ d.past j ω = h) :=
        sum_nonneg fun ω _ => d.nonneg ω
      refine le_trans ?_ (mul_nonneg (pow_nonneg hp (m j)) nn)
      simp only [mass, sum_filter, ite_eq_right (hn _), sum_const_zero, le_refl]

/-- Union over a fixed library of prescriptions, including the advice index.
The successful prescription can depend on the complete outcome. -/
theorem multi_tail (hp : 0 ≤ p) (spread : d.SpreadBound) (lib : Finset A)
    (q : A → ℕ → H → Finset X) (m : A → ℕ → ℕ) (k : ℕ)
    (size : ∀ a ∈ lib, ∑ j ∈ range T, m a j = k) :
    mass d.weight (fun ω => ∃ a ∈ lib, ∀ j ∈ range T, d.matchesRows (q a) (m a) j ω) ≤
      lib.card * p ^ k := by
  refine (cover_le d.weight d.nonneg lib _
    (fun a ω => ∀ j ∈ range T, d.matchesRows (q a) (m a) j ω) (fun _ h => h)).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun a ha => ?_
  exact (size a ha) ▸ d.multi_prescribed hp spread (q a) (m a) (range T) (Subset.refl _)

end Process
end JointProbes

#print axioms JointProbes.Process.multi_prescribed
#print axioms JointProbes.Process.multi_tail
