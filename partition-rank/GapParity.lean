module

public import GapMatch
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

@[expose] public section
noncomputable section
namespace PureWords.Gap
open Classical Finset

variable {K : Type*} [Field K] {D G : Type} [Fintype D] [DecidableEq D]
    [Fintype G] [DecidableEq G] {k h : ℕ}

def coeff (h : ℕ) (s : Finset D) : K := ∑ t ∈ (univ : Finset D).powerset,
  if t.card ≤ h then (-1:K)^t.card * mono pm t s else 0

theorem coeff_eq (h : ℕ) {s t : Finset D} (e : s.card = t.card) : coeff (K := K) h s = coeff h t := by
  obtain ⟨σ,rfl⟩ := Equiv.Perm.exists_map_finset_eq s t e
  have eq : ((univ : Finset D).powerset).image (fun u => u.map σ.toEmbedding) = univ.powerset := by
    ext u
    constructor
    · intro _; exact mem_powerset.mpr (subset_univ _)
    · intro _
      refine mem_image.mpr ⟨u.map σ.symm.toEmbedding,mem_powerset.mpr (subset_univ _),?_⟩
      ext x; simp
  unfold coeff
  conv_rhs => rw [← eq,sum_image (by intro u _ v _ he; exact map_injective _ he)]
  apply sum_congr rfl; intro u _
  simp [mono,pm,prod_map]

def parity (K : Type*) [Field K] (k h s : ℕ) : K :=
  if e : ∃ t : Finset (Fin k), t.card = s then coeff h e.choose else 0

theorem parity_eq (s : Finset (Fin k)) : parity K k h s.card = coeff h s := by
  have he : ∃ t : Finset (Fin k), t.card = s.card := ⟨s,rfl⟩
  rw [parity,dite_eq_left he]; exact coeff_eq h he.choose_spec

theorem parity_rank (ng : 16 ≤ Fintype.card G) (hk : k = 2*h+1) :
    Rect (fun _ _ => True) (fun i j : Words k G => parity K k h (agree univ i j).card)
      ((Fintype.card G:ℝ)^k/4) := by
  let U := (univ : Finset (Fin k)).powerset
  let g (t : Finset (Fin k)) (i j : Words k G) := if t.card ≤ h then
    (-1:K)^t.card * mono pm t (agree univ i j) else 0
  have cost (t : Finset (Fin k)) : Rect (fun _ _ => True) (g t) ((Fintype.card G:ℝ)^h) := by
    by_cases le : t.card ≤ h
    · refine (restricted t _ ?_).mono (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ Fintype.card G by omega)) le)
      intro i j u he
      simp only [g,le,↓reduceIte,mono]
      congr 1
      exact prod_congr rfl fun x hx => by simp [pm,agree,he x hx]
    · simpa [g,le] using (Rect.zero (P := fun _ _ : Words k G => True) (F := K)
        (show 0 ≤ (Fintype.card G:ℝ)^h by positivity))
  refine ((Rect.sum U g _ (fun t _ => cost t)).mono ?_).cong ?_
  · simp only [sum_const,U,card_powerset,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact scalar_budget _ (by exact_mod_cast ng) hk
  · intro i j; rw [parity_eq]; rfl

theorem parity_cancel (s : Finset (Fin k)) (x : Fin k) (hx : x ∉ s) :
    parity K k h s.card = (-1:K)^h * ∑ t ∈ (univ.erase x).powersetCard h, mono pm t s := by
  rw [parity_eq,coeff,powersetCard_eq_filter,sum_filter,mul_sum]
  conv_lhs => rw [← insert_erase (mem_univ x),sum_powerset_insert (notMem_erase _ _),← sum_add_distrib]
  apply sum_congr rfl; intro t ht
  have ne : x ∉ t := notMem_mono (mem_powerset.mp ht) (notMem_erase _ _)
  rw [card_insert_of_notMem ne,show mono (pm (K := K)) (insert x t) s = mono pm t s by
    simp [mono,prod_insert ne,pm,hx],pow_succ]
  rcases lt_trichotomy t.card h with lt|eq|gt
  · simp [lt.le,lt.ne,lt]
  · simp [eq]
  · simp [not_le.mpr gt,gt.ne',show ¬t.card+1 ≤ h by omega]

theorem parity_diag (nz : (2:K) ≠ 0) (hk : k = 2*h+1) : parity K k h k ≠ 0 := by
  let S := (univ : Finset (Fin k)).powerset
  let A := S.filter (fun s => s.card ≤ h)
  let B := S.filter (fun s => ¬ s.card ≤ h)
  have same : A.card = B.card := by
    apply card_nbij' (fun s => sᶜ) (fun s => sᶜ)
    · intro s hs; have := (mem_filter.mp hs).2
      simp [B,S,card_compl]; omega
    · intro s hs; have := (mem_filter.mp hs).2
      simp [A,S,card_compl]; omega
    · intro s _; exact compl_compl s
    · intro s _; exact compl_compl s
  have cnt : A.card + A.card = 2^k := by
    nth_rw 2 [same]
    exact (card_filter_add_card_filter_not (s := S) (fun s => s.card ≤ h)).trans
      (by simp [S])
  have nc : (A.card : K) ≠ 0 := by
    have hc : (A.card : K) + A.card = 2^k := by
      simpa using congrArg (Nat.cast : ℕ → K) cnt
    intro no; rw [no,add_zero] at hc; exact pow_ne_zero k nz hc.symm
  have eq : parity K k h k = (A.card:K) := by
    have hu := parity_eq (K := K) (h := h) (univ : Finset (Fin k))
    rw [card_univ,Fintype.card_fin] at hu
    rw [hu,coeff]
    have one (t : Finset (Fin k)) : (-1:K)^t.card * mono pm t univ = 1 := by
      simp only [mono,pm,mem_univ,↓reduceIte,prod_const,← mul_pow,neg_mul_neg,one_mul,one_pow]
    simp only [one,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  exact eq ▸ nc

end PureWords.Gap
end
