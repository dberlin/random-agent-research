module
public import Asymptotic

@[expose] public section
namespace Adjacent.Protocol
open Finset Filter Layout
open scoped Classical
noncomputable section

variable {b N : ℕ}

abbrev stageM (b N : ℕ) := groups (index b N) N
abbrev stageP (b N : ℕ) := parityWidth (index b N) N
abbrev stageG (b N : ℕ) := gate (index b N) (stageM b N)
abbrev stageA (b N : ℕ) := bank (index b N) (stageM b N)
abbrev stageW (b N : ℕ) := width (index b N)
abbrev Address (b N : ℕ) := StageCoord (index b N) (stageM b N) (stageP b N)
abbrev Answers (b N : ℕ) := Batch ((index b N)^6) (2*index b N)
abbrev Samples (coins : ℕ → ℕ) (N : ℕ) := Word N × Word (coins N)
abbrev Selector (coins : ℕ → ℕ) := ∀ N, Samples coins N → Finset (Fin N)
abbrev Solver (b : ℕ) (coins : ℕ → ℕ) := ∀ N, Samples coins N → Answers b N × Answers b N

def Active (b N : ℕ) := 0 < b ∧ base b 2000 ≤ N

theorem shape (h : Active b N) :
    2000 ≤ index b N ∧ 0 < stageM b N ∧
    stageP b N + body (index b N) (stageM b N) = N := by
  have hs := le_index h.1 h.2
  obtain ⟨hm,hp,_⟩ := groups_spec (index_fits (N := N) h.1)
  exact ⟨hs,(Nat.one_le_pow _ _ (by omega)).trans hm,Nat.sub_add_cancel (by omega)⟩

def placement (h : Active b N) : Address b N ≃ Fin N :=
  offsets (m := stageM b N) (n := stageW b N) (r := stageM b N)
    (a := stageA b N) (g := stageG b N) (shape h).2.2

theorem nz (h : Active b N) :
    NeZero (stageM b N) ∧ NeZero (stageG b N) ∧ NeZero (stageA b N) ∧ NeZero (stageW b N) := by
  obtain ⟨hs,hm,_⟩ := shape h
  have hs' : 0 < index b N := by omega
  exact ⟨⟨hm.ne'⟩,⟨by unfold stageG gate; positivity⟩,
    ⟨by unfold stageA bank literals width; positivity⟩,⟨by unfold stageW width; positivity⟩⟩

variable (S I : Source)

abbrev test (b N : ℕ) :=
  questions (S (index b N) (stageP b N)) (I (index b N) (stageP b N)) (stageM b N)

def fn (b N : ℕ) : Word N → Bool :=
  if h : Active b N then physical (placement h) (test S I b N) else fun _ => false

def K (b N : ℕ) := if Active b N then stageP b N + stageG b N else 0

def allBypass (b N : ℕ) (x : Word N) : Finset (Fin N) :=
  if h : Active b N then
    letI : NeZero (stageM b N) := (nz h).1
    letI : NeZero (stageG b N) := (nz h).2.1
    letI : NeZero (stageA b N) := (nz h).2.2.1
    letI : NeZero (stageW b N) := (nz h).2.2.2
    joinMask (placement h) (bypassSelector (n := stageW b N) (test S I b N)
      (splitBits (placement h) x))
  else ∅

theorem all_lengths (b N : ℕ) :
    Exact (fn S I b N) (K b N) ∧ Handles (fn S I b N) (K b N) (allBypass S I b N) := by
  by_cases h : Active b N
  · obtain ⟨hm,hg,ha,hw⟩ := nz h
    have H := at_spec S I (index b N) (stageM b N) (stageP b N) (shape h).2.2
    rw [fn,dite_eq_left h,K,ite_eq_left h]
    refine ⟨H.1,fun x => ?_⟩
    unfold allBypass
    rw [dite_eq_left h]
    exact H.2 x
  rw [fn,dite_eq_right h,K,ite_eq_right h]
  refine ⟨⟨fun _ => ⟨∅,fun _ _ => rfl,le_rfl⟩,
    ⟨fun _ => false,fun _ _ => Nat.zero_le _⟩⟩,fun x => ?_⟩
  simp only [allBypass,dite_eq_right h,card_empty]
  exact ⟨fun _ _ => rfl,Nat.zero_le _⟩

theorem main_construction (ε : ℝ) (he : 0 < ε) :
    ∃ b : ℕ, 2 ≤ b ∧ ∀ N, Exact (fn S I b N) (K b N) ∧
      (K b N : ℝ) ≤ (N : ℝ)^(1/2+ε) ∧ Handles (fn S I b N) (K b N) (allBypass S I b N) := by
  obtain ⟨b,hb,H⟩ := layout_bound ε he
  refine ⟨b,hb,fun N => ⟨(all_lengths S I b N).1,?_,(all_lengths S I b N).2⟩⟩
  unfold K
  split
  · rename_i h; exact (H N h.2).2.2.2.2.2
  · simp only [Nat.cast_zero]; positivity

variable {coins : ℕ → ℕ}

def read (d : ℕ) (A : Selector coins) (b : ℕ) : Solver b coins := fun N u =>
  if h : Active b N then readBatches (q := (index b N)^6) (t := 2*index b N)
    (splitMask (placement h) (A N u)) d
  else (fun _ _ => false,fun _ _ => false)

def write (d : ℕ) (B : Solver b coins) : Selector coins := fun N u =>
  if h : Active b N then
    letI : NeZero (stageM b N) := (nz h).1
    letI : NeZero (stageG b N) := (nz h).2.1
    letI : NeZero (stageA b N) := (nz h).2.2.1
    letI : NeZero ((index b N)^6*(2*index b N)+(index b N)^6*(2*index b N)) := (nz h).2.2.2
    joinMask (placement h)
      (writeBatches (S (index b N) (stageP b N)) (I (index b N) (stageP b N))
        (splitBits (placement h) u.1) d (B N u).1 (B N u).2)
  else ∅

def CertWin (b d : ℕ) (A : Selector coins) (N : ℕ) (u : Samples coins N) :=
  Certificate (fn S I b N) u.1 (A N u) ∧ (A N u).card ≤ K b N + d

def BatchWin (d : ℕ) (B : Solver b coins) (N : ℕ) (u : Samples coins N) :=
  ∀ h : Active b N,
    let data := (splitBits (placement h) u.1).data
    (d = 0 → Solves (S (index b N) (stageP b N) data) (B N u).1) ∧
    Solves (I (index b N) (stageP b N) data) (B N u).2

theorem read_on_regular (h : Active b N) (d : ℕ) (hd : d ≤ 1) (A : Selector coins)
    (u : Samples coins N) (win : CertWin S I b d A N u)
    (reg : Regular (splitBits (placement h) u.1)) :
    BatchWin S I d (read d A b) N u := by
  intro _
  let : NeZero ((index b N)^6*(2*index b N)+(index b N)^6*(2*index b N)) := (nz h).2.2.2
  let : NeZero (stageW b N) := (nz h).2.2.2
  rw [CertWin,fn,dite_eq_left h,K,ite_eq_left h] at win
  have hc := (physical_cert (placement h) (test S I b N) u.1 (A N u)).mp win.1
  simp only [read,dite_eq_left h]
  exact read_batches (S (index b N) (stageP b N)) (I (index b N) (stageP b N)) _
    (parameters (n := stageW b N) (m := stageM b N)) _ reg hc
    d hd ((split_cost (placement h) (A N u)).le.trans win.2)

theorem write_on_success (d : ℕ) (B : Solver b coins) (u : Samples coins N)
    (win : BatchWin S I d B N u) : CertWin S I b d (write S I d B) N u := by
  by_cases h : Active b N
  · obtain ⟨hm,hg,ha,hw⟩ := nz h
    let : NeZero ((index b N)^6*(2*index b N)+(index b N)^6*(2*index b N)) := hw
    simp only [CertWin,fn,K,write,dite_eq_left h,ite_eq_left h]
    exact join_correct _ _ _ _ (write_batches _ _ _ (parameters (n := stageW b N)
      (m := stageM b N)) d _ _ (fun _ => win h))
  simp only [CertWin,fn,K,write,dite_eq_right h,ite_eq_right h,card_empty]
  exact ⟨fun _ _ => rfl,Nat.zero_le _⟩

inductive Frequency where
  | eventual
  | infinitelyOften

def Frequency.lengths (kind : Frequency) (P : ℕ → Prop) :=
  match kind with
  | .eventual => ∀ᶠ N in atTop, P N
  | .infinitelyOften => ∃ᶠ N in atTop, P N

theorem Frequency.transfer {kind : Frequency} {P Q : ℕ → Prop}
    (h : kind.lengths P) (t : ∀ᶠ N in atTop, P N → Q N) : kind.lengths Q := by
  cases kind with
  | eventual => exact (show ∀ᶠ N in atTop, P N from h).mp t
  | infinitelyOften =>
    exact ((show ∃ᶠ N in atTop, P N from h).and_eventually t).mono (fun _ h => h.2 h.1)

/-- This is a success statistic of a specified algorithm, not an efficiency
predicate. The same algorithm and exponent are used throughout the sequence. -/
def Noticeable (kind : Frequency) (P : ∀ N, Samples coins N → Prop) :=
  ∃ c : ℕ, kind.lengths (fun N => NotSmall N c (P N))

theorem selector_to_batch (kind : Frequency) (hb : 0 < b) (d : ℕ) (hd : d ≤ 1)
    (A : Selector coins) (h : Noticeable kind (CertWin S I b d A)) :
    Noticeable kind (BatchWin S I d (read d A b)) := by
  obtain ⟨c,hc⟩ := h
  refine ⟨c+1,Frequency.transfer hc ?_⟩
  filter_upwards [regular_transfer hb c,eventually_ge_atTop (base b 2000)] with N t hn
  have h : Active b N := ⟨hb,hn⟩
  exact t _ (placement h) (Word (coins N)) _ _ (read_on_regular S I h d hd A)

theorem batch_to_selector (kind : Frequency) (d : ℕ) (B : Solver b coins)
    (h : Noticeable kind (BatchWin S I d B)) :
    Noticeable kind (CertWin S I b d (write S I d B)) := by
  obtain ⟨c,hc⟩ := h
  refine ⟨c,Frequency.transfer hc (Eventually.of_forall fun N win => ?_)⟩
  apply (show NotSmall N c (BatchWin S I d B N) from win).trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro u hu
  exact mem_filter.mpr ⟨mem_univ _,write_on_success S I d B u (mem_filter.mp hu).2⟩

#print axioms main_construction
#print axioms selector_to_batch
#print axioms batch_to_selector
end
end Adjacent.Protocol
