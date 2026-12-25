module

public import LookupBudget
public import Address

@[expose] public section
noncomputable section
namespace Multi.Lookup
open Finset Classical Clone OrderReversal

variable {D A : Type} {m s t : ℕ}

/-- Replay an arbitrary circuit after computing all its replacement inputs once.
The guard is unchanged. -/
theorem substitute (τ : Bool → Finset A → Finset D) {p : List (Table A)}
    (hp : Program p) (inputs : ∀ i, Has p.toFinset (fun b u => i ∈ τ b u))
    {f : Table D} (cost : Fits {f} s) :
    ∃ l, Program l ∧ l.length ≤ s + p.length ∧ Has l.toFinset (fun b u => f b (τ b u)) ∧
      p.toFinset ⊆ l.toFinset := by
  let lift := fun g : Table D => fun b u => g b (τ b u)
  have move {q : List (Table D)} {g : Table D} (hg : Has q.toFinset g) :
      Has (q.map lift ++ p).toFinset (lift g) := by
    rcases hg with (rfl | ⟨i,rfl⟩) | mem
    · exact .inl (.inl rfl)
    · have e : lift (mono {i}) = (fun b u => i ∈ τ b u) := by funext b u; simp [lift,mono]
      rw [e]; exact (inputs i).mono (by simp)
    · exact .inr (List.mem_toFinset.mpr (List.mem_append_left _
        (List.mem_map.mpr ⟨g,List.mem_toFinset.mp mem,rfl⟩)))
  obtain ⟨q,hq,nq,hf⟩ := cost
  refine ⟨q.map lift ++ p,?_,by simp; omega,move (hf f (mem_singleton_self _)),by simp⟩
  clear hf nq
  induction hq with
  | nil => exact hp
  | cons _ step ih =>
    apply Program.cons ih
    cases step with
    | conj a b => exact .conj (move a) (move b)
    | disj a b => exact .disj (move a) (move b)
    | inv a => exact .inv (move a)

abbrev Addr (m : ℕ) := Fin (Nat.clog 2 m)

def binaryTag (m : ℕ) : Fin m ↪ Finset (Addr m) where
  toFun i := binaryCode _ i.val
  inj' := by
    have cap := Nat.le_pow_clog (b := 2) (by decide) m
    exact fun i j e => Fin.ext (binaryCode_inj (i.isLt.trans_le cap) (j.isLt.trans_le cap) e)

/-- One extra validity bit keeps unused addresses at zero even when the
permutation sends a valid column to address zero. -/
def permWord (π : Equiv.Perm (Fin m)) (i : Fin m) : Option (Addr m) → Bool
  | none => true
  | some j => decide (j ∈ binaryTag m (π i))

variable [Fintype D] (π : Equiv.Perm (Fin m))

private def routed (b : Bool) (u : Finset (D ⊕ Addr m)) : Finset (D ⊕ Addr m) :=
  univ.filter fun x => match x with
    | .inl i => Sum.inl i ∈ u
    | .inr j => binaryTable Sum.inr (permWord π) (some j) b u

private theorem perm_correct (f : Fin m → Table D) :
    address (binaryTag m) (f ∘ π) = both (binaryTable Sum.inr (permWord π) none)
      (fun b u => address (binaryTag m) f b (routed π b u)) := by
  funext b u
  let hdr := univ.filter fun j : Addr m => Sum.inr j ∈ u
  have match_iff (i : Fin m) : matchBits Sum.inr (binaryCode (Nat.clog 2 m) i.val) b u ↔
      hdr = binaryTag m i := by simp [hdr, Finset.ext_iff, matchBits, binaryTag]
  have live : binaryTable Sum.inr (permWord π) none b u ↔ ∃ i, hdr = binaryTag m i := by
    simp only [binaryTable,permWord,true_and,match_iff]
  have head (i : Fin m) (hi : hdr = binaryTag m i) (j : Addr m) :
      Sum.inr j ∈ routed π b u ↔ j ∈ binaryTag m (π i) := by
    have e := binaryTable_at (Sum.inr : Addr m → D ⊕ Addr m) (permWord π) (some j)
      (Nat.le_pow_clog (by decide) m) i ((match_iff i).mpr hi)
    simpa [routed,permWord] using e
  apply propext
  unfold both
  rw [live]
  constructor
  · rintro ⟨i,h,v⟩
    have hi : hdr = binaryTag m i := by
      ext j; simpa [hdr] using Finset.ext_iff.mp h j
    refine ⟨⟨i,hi⟩, π i, ?_, ?_⟩
    · ext j; simpa using head i hi j
    · refine Eq.mp (congrArg (f (π i) b) ?_) v
      ext; simp [routed]
  · rintro ⟨⟨i,hi⟩,j,h,v⟩
    have eq : π i = j := (binaryTag m).injective (by
      ext a; rw [← head i hi]; simpa using Finset.ext_iff.mp h a)
    subst j
    refine ⟨i, ?_, ?_⟩
    · ext a; simpa [hdr] using Finset.ext_iff.mp hi a
    · refine Eq.mp (congrArg (f (π i) b) ?_) v
      ext; simp [routed]

-- Use the same equality as `Program` and `Fits`, defined before any `Fintype D`
-- is available. Otherwise elaboration tries to enumerate the whole powerset.
local instance (priority := high) tableEq (X : Type) : DecidableEq (Table X) :=
  inferInstanceAs (DecidableEq (Bool → Finset X → Prop))

/-- A single charged lookup, shared over every use of the address, followed
by exactly one validity gate. No assumption on the reference program. -/
theorem permute (f : Fin m → Table D) (ref : Fits {address (binaryTag m) f} s)
    (table : Fits (univ.image (binaryTable (Sum.inr : Addr m → D ⊕ Addr m) (permWord π))) t) :
    Fits {address (binaryTag m) (f ∘ π)} (s+t+1) := by
  obtain ⟨p,hp,np,all⟩ := table
  let pos : Addr m → D ⊕ Addr m := Sum.inr
  have get (j : Option (Addr m)) : Has p.toFinset (binaryTable pos (permWord π) j) :=
    all _ (mem_image_of_mem (binaryTable pos (permWord π)) (mem_univ j))
  have inputs (i : D ⊕ Addr m) : Has p.toFinset (fun b u => i ∈ routed π b u) := by
    cases i with
    | inl x =>
      left; right; refine ⟨Sum.inl x,?_⟩
      funext b u; simp [routed,mono]
    | inr j =>
      have eq : (fun b u => Sum.inr j ∈ routed π b u) = binaryTable pos (permWord π) (some j) := by
        funext b u; simp [routed,pos]
      rw [eq]; exact get (some j)
  obtain ⟨l,hl,nl,out,sub⟩ := substitute (routed π) hp inputs ref
  rw [perm_correct π f]
  refine ⟨_ :: l, .cons hl (.conj ((get none).mono sub) out), ?_, ?_⟩
  · rw [List.length_cons]; omega
  · intro g hg; rw [mem_singleton] at hg; exact .inr (by simp [hg,pos])

/-- The permutation overhead in Theorems 6–8, uniformly in the graph, the
reference order and the permutation. The address uses exactly ceil(log₂ m) bits. -/
theorem permute_eventually (C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ {m : ℕ}, m ≤ C*2^k →
      ∃ t : ℕ, (t : ℝ) ≤ m + ε * 2^k ∧ ∀ {D : Type} [Fintype D] (π : Equiv.Perm (Fin m))
        (f : Fin m → Table D) (s : ℕ), Fits {address (binaryTag m) f} s →
        Fits {address (binaryTag m) (f ∘ π)} (s+t+1) := by
  obtain ⟨K,hK⟩ := binaryLookup_eventually.{0} (C+1) hε
  refine ⟨K, ?_⟩
  intro k hk m hm
  have bits : Fintype.card (Option (Addr m)) ≤ k+(C+1) := by
    rw [Fintype.card_option, Fintype.card_fin, ← Nat.add_assoc]
    apply Nat.add_le_add_right
    apply Nat.clog_le_of_le_pow
    rw [Nat.pow_add, Nat.mul_comm]
    exact hm.trans (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)
  have h (D : Type) := hK k hk (m := m) (D := D) (R := Option (Addr m))
    (hm.trans (Nat.mul_le_mul_right _ (Nat.le_succ C))) bits
  refine ⟨_, (h (Addr m) id (permWord (Equiv.refl _))).2, ?_⟩
  intro D inst π f s ref
  exact permute π f ref (h (D ⊕ Addr m) Sum.inr (permWord π)).1

#check permute
#check permute_eventually
#print axioms substitute
#print axioms permute
#print axioms permute_eventually
end Multi.Lookup
