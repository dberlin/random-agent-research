module

public import Thm9_Basic
public import Theorem8

/-!
# Theorem 9: exact prediction

Two trivial exact protocols: reading every address bit (`t = B b`, no communication) and
sending every address bit (forward cost `B b`, no probes). Together with the parity table
of Theorem 8 they give the easy half of the exact-cost assertion.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

namespace ReadPrice

open Finset Real
open scoped Classical BigOperators

noncomputable section

/-- The output bit whose sign is the lookup parity of the assignment `w`. -/
def fullSign {b B : ℕ} (g : Table b) (w : Pos b B → Bool) : Bool :=
  decide ((∏ i : Fin B, tableSign (g (fun j => w (i, j)))) < 0)

theorem tableSign_fullSign {b B : ℕ} (g : Table b) (x : Tuple b B)
    (w : Pos b B → Bool) (hw : ∀ p, w p = bits x p) :
    tableSign (fullSign g w) = lookupSign g x := by
  have hfun : ∀ i : Fin B, (fun j => w (i, j)) = x i := by
    intro i
    funext j
    simpa [bits] using hw (i, j)
  have heq : (∏ i : Fin B, tableSign (g (fun j => w (i, j))))
      = ∏ i : Fin B, tableSign (g (x i)) :=
    prod_congr rfl fun i _ => by rw [hfun i]
  rw [fullSign, heq, lookupSign]
  exact tableSign_decide_eq (abs_prod_tableSign univ g x)

/-- Every position, in some order. -/
def allPos (b B : ℕ) : List (Pos b B) := (univ : Finset (Pos b B)).toList

theorem allPos_length (b B : ℕ) : (allPos b B).length = B * b := by
  rw [allPos, Finset.length_toList, card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]

theorem mem_allPos {b B : ℕ} (p : Pos b B) : p ∈ allPos b B := by
  rw [allPos, Finset.mem_toList]
  exact mem_univ p

/-! ### Reading every address bit -/

theorem theorem9_fullProbes : Theorem9FullProbes := by
  intro b B q
  refine Nat.le_antisymm ?_ (Nat.zero_le _)
  refine Nat.sInf_le ?_
  refine ⟨PubTree.halt, fun _ => EncProc.halt,
    fun g => ofProbeTree (listTree (fullSign g) (allPos b B) (fun _ => false)),
    ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [PubTree.fwdCost]
  · simp [PubTree.bwdCost]
  · intro x; exact EncFollows.halt
  · intro g; exact ofProbeTree_follows _
  · intro g
    rw [ofProbeTree_depth, listTree_depth, allPos_length]
  · intro g x
    rw [ofProbeTree_run, listTree_eval]
    exact tableSign_fullSign g x _ (fun p => by simp [mem_allPos p])

/-! ### Sending every address bit -/

/-- The skeleton that sends one forward bit per element of `ps`. -/
def sendSkel {P : Type} : List P → PubTree
  | [] => PubTree.halt
  | _ :: ps => PubTree.fwd (fun _ => sendSkel ps)

/-- The encoder that sends `v p` for each `p ∈ ps`, in order. -/
def sendEnc {P : Type} (v : P → Bool) : List P → EncProc
  | [] => EncProc.halt
  | p :: ps => EncProc.send (v p) (sendEnc v ps)

/-- The decoder that collects those bits and applies `f`. -/
def recvDec {P : Type} [DecidableEq P] (f : (P → Bool) → Bool) :
    List P → (P → Bool) → DecProc P
  | [], acc => DecProc.out (f acc)
  | p :: ps, acc => DecProc.recv (fun a => recvDec f ps (Function.update acc p a))

theorem sendSkel_fwdCost {P : Type} (ps : List P) : (sendSkel ps).fwdCost = ps.length := by
  induction ps with
  | nil => simp [sendSkel, PubTree.fwdCost]
  | cons p ps ih => simp [sendSkel, PubTree.fwdCost, ih]; omega

theorem sendSkel_bwdCost {P : Type} (ps : List P) : (sendSkel ps).bwdCost = 0 := by
  induction ps with
  | nil => simp [sendSkel, PubTree.bwdCost]
  | cons p ps ih => simp [sendSkel, PubTree.bwdCost, ih]

theorem sendEnc_follows {P : Type} (v : P → Bool) (ps : List P) :
    EncFollows (sendSkel ps) (sendEnc v ps) := by
  induction ps with
  | nil => exact EncFollows.halt
  | cons p ps ih => exact EncFollows.send ih

theorem recvDec_follows {P : Type} [DecidableEq P] (f : (P → Bool) → Bool) :
    ∀ (ps : List P) (acc : P → Bool), DecFollows (sendSkel ps) (recvDec f ps acc) := by
  intro ps
  induction ps with
  | nil => intro acc; exact DecFollows.out
  | cons p ps ih => intro acc; exact DecFollows.recv fun a => ih _

theorem recvDec_depth {P : Type} [DecidableEq P] (f : (P → Bool) → Bool) :
    ∀ (ps : List P) (acc : P → Bool), (recvDec f ps acc).probeDepth = 0 := by
  intro ps
  induction ps with
  | nil => intro acc; simp [recvDec, DecProc.probeDepth]
  | cons p ps ih => intro acc; simp [recvDec, DecProc.probeDepth, ih]

theorem recvDec_run {P : Type} [DecidableEq P] (f : (P → Bool) → Bool) (v w : P → Bool) :
    ∀ (ps : List P) (acc : P → Bool),
      runProto w (recvDec f ps acc) (sendEnc v ps)
        = f (fun z => if z ∈ ps then v z else acc z) := by
  intro ps
  induction ps with
  | nil => intro acc; simp [recvDec, sendEnc, runProto]
  | cons p ps ih =>
      intro acc
      rw [recvDec, sendEnc, runProto, ih]
      congr 1
      funext z
      by_cases hz : z ∈ ps
      · simp [hz]
      · by_cases hp : z = p
        · subst hp
          simp [hz, Function.update]
        · simp [hz, hp, Function.update]

/-- The forward costs at which exact prediction is possible. -/
def exactSet (b B t q : ℕ) : Set ℕ :=
  {r | ∃ (T : PubTree) (enc : Tuple b B → EncProc) (dec : Table b → DecProc (Pos b B)),
    Legal9 b B t r q T enc dec ∧ Exact9 enc dec}

theorem exactFwd_eq (b B t q : ℕ) : exactFwd b B t q = sInf (exactSet b B t q) := rfl

theorem mem_exactSet (b B t q : ℕ) : B * b ∈ exactSet b B t q := by
  refine ⟨sendSkel (allPos b B), fun x => sendEnc (bits x) (allPos b B),
    fun g => recvDec (fullSign g) (allPos b B) (fun _ => false), ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [sendSkel_fwdCost, allPos_length]
  · rw [sendSkel_bwdCost]; exact Nat.zero_le _
  · intro x; exact sendEnc_follows _ _
  · intro g; exact recvDec_follows _ _ _
  · intro g; rw [recvDec_depth]; exact Nat.zero_le _
  · intro g x
    rw [recvDec_run]
    exact tableSign_fullSign g x _ (fun p => by simp [mem_allPos p])

theorem exactFwd_le (b B t q : ℕ) : exactFwd b B t q ≤ B * b :=
  Nat.sInf_le (mem_exactSet b B t q)

/-! ### The converse at zero forward bits -/

theorem zero_not_mem_exactSet {b B t q : ℕ} (ht : t < B * b) : 0 ∉ exactSet b B t q := by
  rintro ⟨T, enc, dec, ⟨hf, -, -, hdf, hdep⟩, hex⟩
  have hf0 : T.fwdCost = 0 := Nat.le_zero.mp hf
  set g : Table b := parityTable b with hg
  have hall : ∀ x : Tuple b B,
      tableSign ((toProbeTree (dec g)).eval (bits x)) = lookupSign (parityTable b) x := by
    intro x
    rw [← runProto_eq_of_no_fwd (bits x) T (dec g) (hdf g) hf0 (enc x)]
    exact hex g x
  have hdepth := (theorem8_parityTable b B (toProbeTree (dec g)) hall).2
  have h2 := le_trans hdepth (toProbeTree_depth (dec g))
  have h3 := hdep g
  omega

theorem one_le_exactFwd {b B t q : ℕ} (ht : t < B * b) : 1 ≤ exactFwd b B t q := by
  rw [exactFwd_eq, Nat.one_le_iff_ne_zero]
  intro h0
  rcases Nat.sInf_eq_zero.mp h0 with h | h
  · exact zero_not_mem_exactSet ht h
  · have := mem_exactSet b B t q
    rw [h] at this
    exact this

end

end ReadPrice

end SelectiveLookup
