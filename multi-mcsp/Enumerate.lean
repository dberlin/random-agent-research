module

public import AuxProg
public import OrderedProg
public import Verifier

@[expose] public section
namespace Multi.Exec
noncomputable section
open scoped Classical

variable {X : Type} {Γ : X → Env} {n : X → ℕ}

private abbrev bound (n : X → ℕ) (x : X) := 2 ^ (128 * (Nat.log 2 (n x) + 1))
private abbrev candidate (n : X → ℕ) (y : Σ x, Fin (bound n x)) :=
  (rankMask (n y.1)).symm y.2

private theorem candidateN (Γ : X → Env) (n : X → ℕ) :
    N (ext Γ (bound n)) (fun y => (rankMask (n y.1) (candidate n y)).val) := by
  exact (N.idx Γ (bound n)).congr fun y => by rw [candidate, Equiv.apply_symm_apply]

private theorem countMasks (hn : N Γ n) (h2 : ∀ x, 2 ≤ n x)
    (s : ∀ x, Finset (Mask (n x)))
    (hs : P (ext Γ (bound n)) (fun y => candidate n y ∈ s y.1)) :
    N Γ (fun x => (s x).card) := by
  refine ((masks hn h2).count (fun x i => (rankMask (n x)).symm i ∈ s x) hs).congr fun x => ?_
  rw [← Finset.card_map (rankMask (n x)).symm.toEmbedding]
  congr 1
  ext a
  simp

theorem sizeAux (hn : N Γ n) (h2 : ∀ x, 2 ≤ n x) : N Γ (fun x => (aux (n x)).card) :=
  countMasks hn h2 (fun x => aux (n x))
    (auxMem (hn.up (bound n)) (fun y => h2 y.1) (candidate n) (candidateN Γ n))

private theorem precedes (hn : N Γ n) (h2 : ∀ x, 2 ≤ n x) (a b : ∀ x, Mask (n x))
    (ha : N Γ (fun x => (rankMask (n x) (a x)).val))
    (hb : N Γ (fun x => (rankMask (n x) (b x)).val)) :
    P Γ (fun x => before index (a x) (b x)) := by
  let w := fun x => 128 * (Nat.log 2 (n x) + 1)
  have bits (r : ∀ x, Mask (n x)) (hr : N Γ (fun x => (rankMask (n x) (r x)).val)) :
      P (ext Γ w) (fun y => (coord (n y.1)).symm y.2 ∈ r y.1) := by
    refine maskBit (D := fun y : Σ x, Fin (w x) => CodeBit (n y.1)) (b := fun y => w y.1)
      (fun y => coord (n y.1)) (fun y => r y.1) (fun y => (coord (n y.1)).symm y.2)
      (hr.up w) ?_ ((masks hn h2).up w)
    exact (N.idx Γ w).congr fun y => by rw [Equiv.apply_symm_apply]
  simpa only [coord_val] using beforeP (width hn) (fun x => coord (n x)) a b (bits a ha) (bits b hb)

private theorem selected {j : X → ℕ} (hn : N Γ n) (h2 : ∀ x, 2 ≤ n x) (hj : N Γ j)
    (a : ∀ x, Mask (n x)) (ha : N Γ (fun x => (rankMask (n x) (a x)).val)) :
    P Γ (fun x => (ordered index (aux (n x)))[j x]? = some (a x)) := by
  have hm := auxMem (hn.up (bound n)) (fun y => h2 y.1) (candidate n) (candidateN Γ n)
  have hp := precedes (hn.up (bound n)) (fun y => h2 y.1) (candidate n) (fun y => a y.1)
    (candidateN Γ n) (ha.up (bound n))
  have hc := countMasks hn h2 (fun x => (aux (n x)).filter (fun b => before index b (a x)))
    ((hm.and hp).congr fun _ => by rw [Finset.mem_filter])
  refine ((auxMem hn h2 a ha).and (hc.eq hj)).congr fun x => ?_
  symm
  apply ordered_at
  intro c d h
  apply (coord (n x)).injective
  exact Fin.ext (by simpa only [coord_val] using h)

theorem auxAt {j : X → ℕ} (hn : N Γ n) (h2 : ∀ x, 2 ≤ n x) (hj : N Γ j)
    (r : ∀ x, Finset (CodeBit (n x)))
    (hr : N Γ (fun x => (maskEquiv (coord (n x)) (r x)).val)) (g : X → Bool) :
    P Γ (fun x => ∃ u, ((ordered index (aux (n x))).map (fun a => printBits (mono a)))[j x]? =
      some u ∧ u (g x,r x) = true) := by
  have hs := selected (hn.up (bound n)) (fun y => h2 y.1) (hj.up (bound n))
    (candidate n) (candidateN Γ n)
  have hb := plainBit (hn.up (bound n)) (fun y => h2 y.1) (candidate n) (fun y => r y.1)
    (candidateN Γ n) (hr.up (bound n))
  refine ((masks hn h2).ex (fun x i => (ordered index (aux (n x)))[j x]? =
    some ((rankMask (n x)).symm i) ∧ (rankMask (n x)).symm i ⊆ r x) (hs.and hb)).congr fun x => ?_
  rw [List.getElem?_map]
  constructor
  · rintro ⟨i, hi, hbit⟩
    rw [hi]
    exact ⟨_, rfl, decide_eq_true hbit⟩
  · rintro ⟨u, hu, hbit⟩
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hu
    refine ⟨rankMask (n x) a, ?_⟩
    rw [Equiv.symm_apply_apply]
    unfold printBits at hbit
    rw [decide_eq_true_eq] at hbit
    exact ⟨ha, hbit⟩

end
end Multi.Exec
