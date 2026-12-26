module
public import DecoderStaging

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.BitTime.Addresses.StageSynthesis.IndexConversion

/- The cell count in `Paid` is an accounting observation, not a machine
   register. Reconstruct it from the actual stage list during the same
   scan that counts the payload. No bank, power oracle or length oracle. -/
namespace Layout

private theorem frames (a B f j t c : ℕ) :
    let z := locate a B f j t c
    z.cells + 8*j = 8+8*z.value := by
  induction f generalizing j t c with
  | zero => rfl
  | succ f ih =>
    rw [locate]
    split
    · rfl
    · have h := ih (j+1) ((3*t-1)/2) (c+a+(3*t-1)/2)
      dsimp only at h ⊢
      omega

private theorem tail (n t s : ℕ) :
    (spend n t s).cells = 4+12*n ∧ (spend n t s).value.length = n := by
  induction n generalizing t s with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [spend]
    split
    · simp
    · obtain ⟨hc,hl⟩ := ih ((3*t-1)/2) (s-(3*t-1)/2)
      exact ⟨(congrArg (· + 12) hc).trans (by ring), congrArg Nat.succ hl⟩

theorem cells (N : ℕ) : (synthesize N).cells = 48 + 22*(synthesize N).value.stages.length := by
  let p := (readSize N).value
  let z := locate p.a p.B (4*(p.n+1)) 0 4 (p.a+4)
  let s := p.B-(z.value+1)*p.a-4
  have h : z.cells + 8*0 = 8+8*z.value := frames _ _ _ _ _ _
  obtain ⟨hc,hl⟩ := tail z.value 4 s
  change 16+32+(8+z.cells+(spend z.value 4 s).cells)+2*(4 :: (spend z.value 4 s).value).length =
    48+22*(4 :: (spend z.value 4 s).value).length
  rw [List.length_cons,hl,hc]; omega

structure Counts where
  parents : ℕ
  words : ℕ
  reserved : ℕ

/-- Four setup/exit steps, twelve per stage for the link test and move,
    return stack, two products, four additions and transfers. A frame
    holds a return pointer and the saved link. -/
def scan (k : ℕ) : List ℕ → Paid Counts
  | [] => ⟨⟨1,1,48⟩,4,48,8⟩
  | _ :: l =>
    let z := scan k l
    let p := z.value.parents*k
    let n := z.value.parents*(k+2)+2+z.value.words
    let c := z.value.reserved+22
    ⟨⟨p,n,c⟩,z.steps+12,max z.peak (max n c),z.cells+2⟩

theorem scan_spec (N : ℕ) (l : List ℕ) :
    let z := scan (groups N) l
    z.value = ⟨groups N ^ l.length, flatCount N l, 48+22*l.length⟩ ∧
    z.steps = 4+12*l.length ∧ z.cells = 8+2*l.length ∧
    z.peak ≤ max z.value.words z.value.reserved ∧ z.value.parents ≤ z.value.words := by
  induction l with
  | nil => simp [scan,flatCount]
  | cons t l ih =>
    obtain ⟨hv,ht,hc,hp,hb⟩ := ih
    simp only [scan,hv,ht,hc,flatCount,List.length_cons,pow_succ] at *
    simp only [Counts.mk.injEq, Nat.mul_add, Nat.mul_one]
    refine ⟨⟨trivial,by omega,by omega⟩,by omega,by omega,by omega,by omega⟩

structure Params where
  width : ℕ
  base : ℕ
  words : ℕ

/-- Scalar setup uses a shift, doublings and fixed-width additions.
    The eight extra scalar registers fit inside the original reservation. -/
def setup (N : ℕ) : Paid Params :=
  let r := synthesize N
  let h := r.value.header
  let z := scan h.k r.value.stages
  let base := 2*(1 <<< h.m)+128*(h.k+1)+2*z.value.reserved+8+r.value.tapeBits
  ⟨⟨h.wordBits,base,z.value.words⟩,r.steps+z.steps+32,
    max r.peak (max z.peak base),r.cells+z.cells+8⟩

variable {N : ℕ}

theorem setup_spec (large : 16 ≤ depth N) :
    let r := synthesize N
    let z := setup N
    let w := r.value.header.wordBits
    z.value = ⟨w,bankBase N,flatCount N (plan N)⟩ ∧
    z.steps ≤ 1024*(Nat.log 2 N+1) ∧ z.cells ≤ 2*r.cells ∧ z.peak < 2^w ∧
    z.value.base + z.value.words ≤ wordSlots N := by
  let r := synthesize N
  let w := r.value.header.wordBits
  let z := scan r.value.header.k r.value.stages
  have hk : r.value.header.k = groups N := by unfold r; rw [synthesize_eq large]
  have hl : r.value.stages = plan N := by unfold r; rw [synthesize_eq large]
  have ez : z = scan (groups N) (plan N) := by unfold z; rw [hk,hl]
  have hz := scan_spec N (plan N)
  rw [← ez] at hz
  obtain ⟨hv,ht,hc,hp,_⟩ := hz
  have hr : r.cells = 48+22*(plan N).length := by rw [← hl]; exact cells N
  have res : z.value.reserved = r.cells := by rw [hv,hr]
  have words : z.value.words = flatCount N (plan N) := by rw [hv]
  have space : bankBase N + flatCount N (plan N) ≤ wordSlots N := by
    rw [← bankBase_eq large]
    exact Nat.add_le_add_left ((flatCount_spec _).1 ▸ flatWords_fit (compile N (plan N)).bank) _
  have cap : wordSlots N < 2^w := by unfold w r; rw [synthesize_eq large]; exact (storage_spec large).2.1
  obtain ⟨_,hs,_,hf,_⟩ := synthesize_spec large
  have peak : max r.peak (max r.cells r.steps) < 2^w := hf
  have len := (plan_spec large).2.1
  have dn : depth N ≤ Nat.log 2 N := Nat.log_le_self _ _
  have ee : setup N = ⟨⟨w,bankBase N,z.value.words⟩,r.steps+z.steps+32,
      max r.peak (max z.peak (bankBase N)),r.cells+z.cells+8⟩ := by
    unfold setup
    change Paid.mk (Params.mk w (2*(1 <<< r.value.header.m)+128*(r.value.header.k+1)+
      2*z.value.reserved+8+r.value.tapeBits) z.value.words) _ _ _ = _
    rw [res]; rfl
  rw [ee]
  rw [words,res] at hp
  change r.steps ≤ _ at hs
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact congrArg (Params.mk w (bankBase N)) words
  · change r.steps+z.steps+32 ≤ 1024*(Nat.log 2 N+1)
    omega
  · change r.cells+z.cells+8 ≤ 2*r.cells
    omega
  · change max r.peak (max z.peak (bankBase N)) < 2^w
    omega
  · exact show bankBase N + z.value.words ≤ wordSlots N by rw [words]; exact space

/-- Complete the two input phases. The clock includes parameter synthesis;
    no payload events are charged if the first phase encounters EOF. -/
def Run (N : ℕ) (xs : List Bool) (ticks : ℕ) (out : Staging.Output) : Prop :=
  let z := setup N
  let p := z.value
  ∃ t u payload, Position.Trace p.width (.words p.base xs) 0 (payload,t) ∧
    (match payload with
      | none => u = 0 ∧ out = none
      | some ys => Staging.Trace p.width (.words p.words ys) u out) ∧
    ticks = z.steps+t+u

def budgetSteps (N : ℕ) :=
  let z := setup N
  let p := z.value
  z.steps + Position.cost p.width p.base + Staging.cost p.width p.words

/-- The sequential read always terminates, with an exact success price. -/
theorem run_spec (N : ℕ) (xs : List Bool) :
    let p := (setup N).value
    let out := (position p.width p.base xs).1.bind (pullCells p.width p.words)
    ∃ ticks ≤ budgetSteps N, Run N xs ticks out ∧ (out ≠ none → ticks = budgetSteps N) := by
  intro p out
  obtain ⟨hp,ht,hs⟩ := position_spec p.width p.base xs
  cases e : position p.width p.base xs with
  | mk payload t =>
    rw [e] at hp ht hs
    change t ≤ Position.cost p.width p.base at ht
    cases payload with
    | none =>
      have hx : out = none := by unfold out; rw [e]; rfl
      refine ⟨(setup N).steps+t+0, ?_, ⟨t,0,none,hp,⟨rfl,hx⟩,rfl⟩, fun hn => (hn hx).elim⟩
      exact Nat.add_le_add (Nat.add_le_add_left ht _) (Nat.zero_le _)
    | some ys =>
      have hx : out = pullCells p.width p.words ys := by unfold out; rw [e]; rfl
      obtain ⟨u,hu,eq,run⟩ := Staging.stage p.width p.words ys
      rw [hx]
      refine ⟨(setup N).steps+t+u,Nat.add_le_add (Nat.add_le_add_left ht _) hu,
        ⟨t,u,some ys,hp,run,rfl⟩,fun hn => ?_⟩
      have he : t = Position.cost p.width p.base := by
        split at hs
        · exact congrArg Prod.snd hs
        · contradiction
      rw [he,eq hn]; rfl

/-- A single workspace scan including both setup and output transfers.
    The sum of the two ranges, not twice the entire workspace, is charged. -/
theorem bit_bound (large : 16 ≤ depth N) :
    let z := setup N
    let d := Nat.log 2 N+1
    z.value.width * budgetSteps N ≤ 2^40*N^8*d^2 := by
  let d := Nat.log 2 N+1
  let w := (synthesize N).value.header.wordBits
  have width : w ≤ 4097*d := by
    have h := (widths large).2.2.2.2.2
    have e : (synthesize N).value.header.outBits = d := by rw [synthesize_eq large]
    rw [e] at h; exact h
  have pos : 0 < N := by have := base_size large; omega
  have np : 0 < N^8 := Nat.pow_pos pos
  have nd : N^8 ≤ N^8*d := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hd : d ≤ N^8*d := Nat.le_mul_of_pos_left _ np
  obtain ⟨_,hs,_,_,room⟩ := setup_spec large
  have hw : (setup N).value.width = w := rfl
  have size := room.trans (storage_spec large).1
  have bits : ((setup N).value.base+(setup N).value.words)*w ≤ 2^23*N^8*d :=
    (Nat.mul_le_mul_right w room).trans ((Nat.le_add_right _ _).trans (storage_spec large).2.2)
  have fee : budgetSteps N ≤ 2^27*N^8*d := by
    change (setup N).steps ≤ 1024*d at hs
    rw [Nat.add_mul,Nat.mul_assoc (2^23)] at bits
    simp only [budgetSteps, Position.cost, Staging.cost, hw, Nat.mul_add,
      ← Nat.mul_assoc, Nat.mul_comm (setup N).value.base 4,
      Nat.mul_comm (setup N).value.words 7]
    rw [Nat.mul_assoc (2^27), Nat.mul_assoc 4 _ w, Nat.mul_assoc 7 _ w]
    omega
  refine (Nat.mul_le_mul width fee).trans ?_
  calc
    _ = (4097*2^27)*N^8*d^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

/-- On the writer's complete workspace, both the payload and the exact
    clock follow from N alone. There is no caller-supplied offset or count. -/
theorem written (large : 16 ≤ depth N) (T : OrderedFiber.Table N) (b : ℕ → Bool)
    (a : Array ℕ) (allocated : a.size = wordSlots N) (tail : List Bool) :
    let w := (synthesize N).value.header.wordBits
    let bank := (compile N (plan N)).bank
    let r := writeBank bank a (bankBase N)
    let xs := flatBits w r.data.toList ++ tail
    let rest := flatBits w (a.toList.drop r.next) ++ tail
    Run N xs (budgetSteps N) (some (flatWords bank,rest)) ∧
      w * budgetSteps N ≤ 2^40*N^8*(Nat.log 2 N+1)^2 := by
  intro w bank r xs rest
  obtain ⟨hp,hs,_,_,_⟩ := staged_bank large T b a allocated tail
  have len : r.writes = flatCount N (plan N) := by
    have e := (compiled_writeBank large T b a allocated).2.1
    rw [show wordSlots N - bankWords bank = bankBase N by
      rw [← bankBase_eq large]; exact Nat.add_sub_cancel _ _] at e
    exact e
  refine ⟨?_,bit_bound large⟩
  simp only [Run,budgetSteps,(setup_spec large).1]
  refine ⟨Position.cost w (bankBase N),Staging.cost w r.writes,
    some (flatBits w (flatWords bank) ++ rest),hp,hs,?_⟩
  rw [len]

end Layout
end PartialComposition.Secret.Linear.Sweep.BitTime.Addresses.StageSynthesis.IndexConversion
