module

public import Lexicode

@[expose] public section
namespace Multi.Lexicode
noncomputable section
open Greedy Finset
open scoped Classical

/-- The forbidden differences in the actual base-32 construction have at
least `L` zero digits in their `4L` digit positions. -/
def allowed (L x : ℕ) : Prop :=
  (univ.filter fun i : Fin (4*L) => x / 32^i.val % 32 = 0).card < L

private theorem xor_zero_iff (a b : ℕ) : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro h
    have e := congrArg (a ^^^ ·) h
    rwa [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,Nat.xor_zero,eq_comm] at e
  · rintro rfl; exact Nat.xor_self _

theorem allowed_iff {L : ℕ} (r : Fin (32^(4*L))) (w : Word L) :
    allowed L (r.val ^^^ (finFunctionFinEquiv w).val) ↔
    (agree (finFunctionFinEquiv.symm r) w).card < L := by
  have digit (i : Fin (4*L)) :
      (finFunctionFinEquiv w).val / 32^i.val % 32 = (w i).val :=
    congrArg (fun f : Word L => (f i).val) (finFunctionFinEquiv.symm_apply_apply w)
  unfold allowed agree
  have same (i : Fin (4*L)) : (r.val ^^^ (finFunctionFinEquiv w).val) / 32^i.val % 32 = 0 ↔
      finFunctionFinEquiv.symm r i = w i := by
    rw [show (32 : ℕ)^i.val = 2^(5*i.val) by rw [pow_mul]; rfl, Nat.xor_div_two_pow,
      show (2:ℕ)^(5*i.val) = 32^i.val by rw [pow_mul]; rfl]
    change (_ ^^^ _) % 2^5 = 0 ↔ _
    rw [Nat.xor_mod_two_pow,xor_zero_iff]
    change r.val / 32^i.val % 32 = (finFunctionFinEquiv w).val / 32^i.val % 32 ↔ _
    rw [digit, ← Fin.val_inj]
    rfl
  simp only [same]

private theorem width (L : ℕ) : 2^(5*(4*L)) = 32^(4*L) := by rw [pow_mul]; rfl

private theorem next_word {L d k : ℕ} {f : ℕ → ℕ}
    (s : Sorted (allowed L) (5*(4*L)) d f) (hk : k < 2^L)
    (prev : Fin k → Word L)
    (eq : ∀ i : Fin k, (finFunctionFinEquiv (prev i)).val = f (k-1-i.val)) :
    k < 2^d ∧ (finFunctionFinEquiv (first prev hk)).val = f k := by
  let r := (available prev).min' (available_nonempty prev hk)
  have good (i : ℕ) (hi : i < k) : allowed L (r.val ^^^ f i) := by
    let j : Fin k := ⟨k-1-i,by omega⟩
    have hj : k-1-j.val = i := by dsimp [j]; omega
    have h := (allowed_iff r (prev j)).mpr
      ((mem_filter.mp ((available prev).min'_mem (available_nonempty prev hk))).2 j)
    rwa [eq j,hj] at h
  have smallest (h : k < 2^d) : r.val ≤ f k := by
    obtain ⟨size,yes⟩ := (s.image _).mpr ⟨k,h,rfl⟩
    let y : Fin (32^(4*L)) := ⟨f k,width L ▸ size⟩
    have mem : y ∈ available prev := by
      refine mem_filter.mpr ⟨mem_univ _,fun i => (allowed_iff y (prev i)).mp ?_⟩
      rw [eq i]
      have less : k-1-i.val < k := by omega
      exact chosen_iff.mp yes _ (s.strict (less.trans h) h less)
        ((s.image _).mpr ⟨_,less.trans h,rfl⟩).2
    exact (available prev).min'_le y mem
  have yes : chosen (allowed L) r.val := by
    apply chosen_iff.mpr
    intro y hy cy
    obtain ⟨i,hi,rfl⟩ := (s.image y).mp ⟨hy.trans (by rw [width]; exact r.isLt),cy⟩
    apply good
    by_contra! h
    exact hy.not_ge ((smallest (h.trans_lt hi)).trans (s.strict.monotoneOn (h.trans_lt hi) hi h))
  obtain ⟨i,hi,he⟩ := (s.image _).mp ⟨by rw [width]; exact r.isLt,yes⟩
  have ki : k ≤ i := by
    by_contra! h
    have e := good i h
    rw [he,Nat.xor_self] at e
    simp [allowed] at e
    omega
  have kd := ki.trans_lt hi
  have e : r.val = f k := le_antisymm (smallest kd)
    ((s.strict.monotoneOn kd hi ki).trans_eq he)
  exact ⟨kd,by rw [first,Equiv.apply_symm_apply]; exact e⟩

/-- The same XOR-linear map gives all prefixes of the reduction's actual
word sequence. `build` prepends each new word, so the index is reversed. -/
theorem build_linear (L : ℕ) : ∃ d ≤ 5*(4*L), ∃ f, Sorted (allowed L) (5*(4*L)) d f ∧
    ∀ k (hk : k ≤ 2^L), k ≤ 2^d ∧ ∀ i : Fin k,
      (finFunctionFinEquiv (build L k hk i)).val = f (k-1-i.val) := by
  obtain ⟨d,hd,f,s⟩ := sorted_linear (allowed L) (5*(4*L))
  refine ⟨d,hd,f,s,?_⟩
  intro k hk
  induction k with
  | zero => exact ⟨Nat.zero_le _,fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨_,eq⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨lt,head⟩ := next_word s hk (build L k (Nat.le_of_succ_le hk)) eq
    refine ⟨lt,?_⟩
    intro i
    rw [build]
    cases i using Fin.cases with
    | zero => simpa only [Fin.cons_zero,Fin.val_zero,Nat.add_sub_cancel,Nat.sub_zero] using head
    | succ j =>
      rw [Fin.cons_succ,eq,Fin.val_succ,show k+1-1-(j.val+1) = k-1-j.val by omega]

#check allowed_iff
#print axioms allowed_iff
#check build_linear
#print axioms build_linear
end
end Multi.Lexicode
