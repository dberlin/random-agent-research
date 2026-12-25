module
public import PrefixStore
public import PrefixReader
public import PrefixCard
public import PrefixSound
public import RankCompact

@[expose] public section
namespace PartialComposition.Secret.Linear.PrefixRank
open Finset OrderedFiber
variable {N : ℕ}

/-- Convert signs to binary columns once. The prefix recurrence subsequently
    reads just the current column; it never evaluates a pattern syndrome. -/
def columns (N : ℕ) : Vector (Label N) (groups N) :=
  let H := greedyColumns (Equiv.refl (Fin (labels N))) (groups N)
  Vector.ofFn fun j => (signs (labels N)).symm (H j)

theorem column_eq (j : Group N) : (columns N)[j.val] = sample N (2^j.val) := by
  let H := greedyColumns (Equiv.refl (Fin (labels N))) (groups N)
  let w := word (groups N) (Fin.ofNat _ (2^j.val))
  have single (i : Group N) : w i = decide (i = j) := by
    have small : 2^j.val < 2^groups N := Nat.pow_lt_pow_right (by decide) j.isLt
    by_cases eq : i = j
    · subst i; simp [w, word_bit, Nat.mod_eq_of_lt small]
    · have ne : j.val ≠ i.val := fun e => eq (Fin.ext e.symm)
      simp [w, word_bit, Nat.mod_eq_of_lt small, eq, ne]
  rw [columns, Vector.getElem_ofFn]
  change (signs (labels N)).symm (H j) = (signs (labels N)).symm (parity H w)
  apply congrArg
  funext a
  have e := parity_sign H w a
  simp only [single, decide_eq_true_eq, prod_ite_eq', mem_univ, ite_true] at e
  cases h : H j a <;> cases p : parity H w a <;> first | rfl | norm_num [h,p,sgn] at e

def next (d : Vector (Label N) (groups N)) (j : ℕ) (s : Label N) : Label N :=
  if h : j < groups N then ⟨_, Nat.xor_lt_two_pow d[j].isLt s.isLt⟩ else s

theorem columns_split (N : ℕ) : Split (sample N) (next (columns N)) (groups N) := by
  intro j hj x hx s
  rw [sample_split N j hj x hx s]
  have e : next (columns N) j s = shift N j s := by
    apply Fin.ext
    simp only [next, dite_eq_left hj, shift_val]
    rw [show (columns N)[j] = _ from column_eq (N:=N) ⟨j,hj⟩]
  rw [e]

abbrev cache (N : ℕ) := Vector (Vector ℕ (2^labels N)) (groups N + 1)

def unrank (d : Vector (Label N) (groups N)) (v : cache N) (s : Label N) (r : ℕ) : ℕ :=
  select (next d) (fetch v) (groups N) s r

/-- The cached recurrence implements the old enumeration, not merely a
    bijection with the same fibres. This includes the zero label and rank. -/
theorem unrank_eq (v : Valid N) (s : Label N) (r : ℕ) (hr : r < 2^(groups N-labels N)) :
    unrank (columns N) (rows 0 (next (columns N)) (groups N)) s r = bucket v s.val r := by
  let k := groups N
  let n := 2^(groups N-labels N)
  let step := next (columns N)
  let C := entry 0 step
  have recurs : Counts (sample N 0) step C := by rw [sample_zero]; exact entry_counts 0 step
  let V := univ.filter fun i : Fin (2^groups N) => reader N (word (groups N) i) = s
  have size : V.card = n := by
    let map : V ≃ {b // reader N b = s} := Equiv.subtypeEquiv (word (groups N)) (fun _ => by simp [V])
    rw [← Fintype.card_coe, Fintype.card_congr map]
    exact Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2^labels N)
      ((v.count s).trans (Nat.pow_sub_mul_pow 2 v.le).symm)
  have count : C k s = n := by
    rw [count_spec (columns_split N) recurs, Fintype.card_subtype]
    simpa only [sample, Fin.ofNat_val_eq_self] using size
  obtain ⟨spec,inc⟩ := select_spec (columns_split N) recurs s
  rw [count] at spec inc
  let f : Fin n → Fin (2^groups N) := fun i => ⟨_, (spec i.val i.isLt).1⟩
  have mem (i : Fin n) : f i ∈ V := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have p := (spec i.val i.isLt).2
    change reader N (word (groups N) (Fin.ofNat _ (f i).val)) = s at p
    rwa [Fin.ofNat_val_eq_self] at p
  have eq := orderEmbOfFin_unique size mem (fun i j h => inc i.val j.val h j.isLt)
  rw [unrank, select_fetch _ _ le_rfl]
  let a : Fin n := ⟨r,hr⟩
  change (f a).val = _
  rw [eq]
  unfold bucket
  dsimp only
  rw [Fin.ofNat_val_eq_self s, show Fin.ofNat (2^(groups N-labels N)) r = a from Fin.ofNat_val_eq_self a]
  change _ = ((word (groups N)).symm (word (groups N) (V.orderIsoOfFin size a).val)).val
  rw [Equiv.symm_apply_apply]
  rfl

#check column_eq
#print axioms column_eq
#check columns_split
#print axioms columns_split
#check unrank_eq
#print axioms unrank_eq
end PartialComposition.Secret.Linear.PrefixRank
