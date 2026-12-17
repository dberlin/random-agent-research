module
public import Obstruction
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
noncomputable section
namespace CubeInteractions
open Finset
open scoped Classical
variable {I : Type} [DecidableEq I] {r : ℕ}

/-- Count ordered incidences: each interacting unordered pair contributes two. -/
def arcs (G : I → I → Prop) (U : Finset I) : ℕ :=
  ∑ i ∈ U, ∑ j ∈ U, if G i j then 1 else 0

def Stable (G : I → I → Prop) (S : Finset I) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, ¬G i j

variable {G : I → I → Prop} {F : Finset I → Vec r}

private theorem cross (sym : ∀ i j, G i j → G j i) (S U : Finset I) (sub : S ⊆ U)
    (k : ℕ) (deg : ∀ i ∈ U \ S, k ≤ (S.filter (G i)).card) :
    arcs G (U \ S) + 2*k*(U \ S).card ≤ arcs G U := by
  let R := U \ S
  let f (i j : I) : ℕ := if G i j then 1 else 0
  have h (g : I → ℕ) : ∑ i ∈ U, g i = (∑ i ∈ R, g i) + ∑ i ∈ S, g i :=
    (sum_sdiff sub).symm
  have e : (∑ i ∈ S, ∑ j ∈ R, f i j) = ∑ j ∈ R, ∑ i ∈ S, f j i := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    simp only [f, show G i j ↔ G j i from ⟨sym i j,sym j i⟩]
  have l : R.card*k ≤ ∑ i ∈ R, ∑ j ∈ S, f i j := by
    calc
      _ = ∑ _i ∈ R, k := by simp
      _ ≤ _ := sum_le_sum fun i hi => by
        have p := deg i hi
        rw [card_filter] at p
        exact p
  change (∑ i ∈ R, ∑ j ∈ R, f i j) + 2*k*R.card ≤ ∑ i ∈ U, ∑ j ∈ U, f i j
  rw [h]
  simp_rw [h (f _), sum_add_distrib, e]
  rw [show 2*k*R.card = 2*(R.card*k) by ring]
  omega

private theorem size_bound (hf : Exposed F) (h : Respects F G) (sym : ∀ i j, G i j → G j i)
    (S : Finset I) (st : Stable G S) : S.card ≤ r+1 := by
  by_contra! bad
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < S.card by omega)
  have h₁ := card_erase_of_mem ha
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (S.erase a).card by omega)
  have h₂ := card_erase_of_mem hb
  have sub : (S.erase a).erase b ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  have := obstruction hf h sym ((S.erase a).erase b) a b
    (fun e => notMem_erase a S (mem_of_mem_erase e)) (notMem_erase _ _) (mem_erase.mp hb).1.symm
    (fun i hi j hj => st i (sub hi) j (sub hj)) (fun i hi => st a ha i (sub hi))
    (fun i hi => st b (mem_of_mem_erase hb) i (sub hi))
  omega

private theorem two_neighbors (hf : Exposed F) (h : Respects F G) (sym : ∀ i j, G i j → G j i)
    (S : Finset I) (st : Stable G S) (large : S.card = r+1) (a : I) (ha : a ∉ S) :
    2 ≤ (S.filter (G a)).card := by
  by_contra! bad
  obtain ⟨b,hb,cov⟩ : ∃ b ∈ S, ∀ i ∈ S, G a i → i = b := by
    by_cases hex : (S.filter (G a)).Nonempty
    · obtain ⟨b,hb⟩ := hex
      exact ⟨b,(mem_filter.mp hb).1,fun i hi e => card_le_one.mp (by omega : (S.filter (G a)).card ≤ 1)
        i (mem_filter.mpr ⟨hi,e⟩) b hb⟩
    · obtain ⟨b,hb⟩ := card_pos.mp (show 0 < S.card by omega)
      exact ⟨b,hb,fun i hi e => (hex ⟨i,mem_filter.mpr ⟨hi,e⟩⟩).elim⟩
  have := obstruction hf h sym (S.erase b) a b (fun e => ha (mem_of_mem_erase e))
    (notMem_erase _ _) (ne_of_mem_of_not_mem hb ha).symm
    (fun i hi j hj => st i (mem_of_mem_erase hi) j (mem_of_mem_erase hj))
    (fun i hi e => (mem_erase.mp hi).1 (cov i (mem_of_mem_erase hi) e))
    (fun i hi => st b hb i (mem_of_mem_erase hi))
  rw [card_erase_of_mem hb] at this
  omega

/-- Supporting lines of the balanced-block bound. The only exception needed in the
    induction is the independent set of size r+1 at slope one. -/
theorem counting (hr : 2 ≤ r) (hf : Exposed F) (h : Respects F G)
    (sym : ∀ i j, G i j → G j i) (irr : ∀ i, ¬ G i i) (t : ℕ) (U : Finset I)
    (exc : t = 1 → U.card = r+1 → ¬ Stable G U) :
    2*t*U.card ≤ arcs G U + r*t*(t+1) := by
  induction t generalizing U with
  | zero => simp
  | succ t ih =>
    let P := U.powerset.filter (Stable G)
    have pe : P.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset U), by simp [Stable]⟩⟩
    obtain ⟨S,hs,maxS⟩ := exists_max_image P card pe
    obtain ⟨sub,st⟩ := mem_filter.mp hs
    replace sub := mem_powerset.mp sub
    let R := U \ S
    have sizes : U.card = R.card + S.card := (card_sdiff_add_card_eq_card sub).symm
    have rsub : R ⊆ U := sdiff_subset
    by_cases small : S.card ≤ r
    · have d (i : I) (hi : i ∈ R) : 1 ≤ (S.filter (G i)).card := by
        by_contra! fail
        have no (j : I) (hj : j ∈ S) : ¬G i j := fun e =>
          Nat.not_lt_of_ge (card_pos.mpr ⟨j,mem_filter.mpr ⟨hj,e⟩⟩) fail
        have ins : Stable G (insert i S) := by
          intro a ha b hb
          rcases mem_insert.mp ha with ea|ma <;> rcases mem_insert.mp hb with eb|mb
          · rw [ea,eb]; exact irr _
          · rw [ea]; exact no _ mb
          · rw [eb]; exact fun e => no _ ma (sym _ _ e)
          · exact st _ ma _ mb
        have q := maxS (insert i S) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset (rsub hi) sub),ins⟩)
        rw [card_insert_of_notMem (mem_sdiff.mp hi).2] at q
        omega
      have bd := ih R (fun _ e z => by
        have := maxS R (mem_filter.mpr ⟨mem_powerset.mpr rsub,z⟩); omega)
      have ce : arcs G R + 2*1*R.card ≤ arcs G U := cross sym S U sub 1 d
      rw [sizes]
      nlinarith [Nat.mul_le_mul_left (2*(t+1)) small]
    · have big : S.card = r+1 := by have := size_bound hf h sym S st; omega
      have ce : arcs G R + 2*2*R.card ≤ arcs G U := cross sym S U sub 2
        (fun i hi => two_neighbors hf h sym S st big i (mem_sdiff.mp hi).2)
      rw [sizes,big]
      by_cases low : R.card ≤ t+1
      · by_cases z : t = 0
        · subst t
          have pos : 0 < R.card := by
            by_contra! hn
            have su := eq_of_subset_of_card_le sub (by omega)
            exact exc rfl (by omega) (su ▸ st)
          nlinarith
        · have l : (t+1)*R.card + (t+1) ≤ 2*R.card + t*(t+1) := by
            nlinarith [Nat.mul_le_mul_left (t-1) low,
              congrArg (fun a => a*R.card) (show t-1+1 = t by omega),
              congrArg (fun a => a*(t+1)) (show t-1+1 = t by omega)]
          nlinarith [Nat.mul_le_mul_right (t*(t+1)) hr]
      · by_cases bad : t = 1 ∧ R.card = r+1
        · obtain ⟨rfl,eq⟩ := bad
          nlinarith
        · have bd := ih R (fun e q => (bad ⟨e,q⟩).elim)
          nlinarith
end CubeInteractions
