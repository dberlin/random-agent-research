module
public import DepthProofIterate

@[expose] public section
noncomputable section
namespace Oracle.PH.Depth
open Word Finset
open scoped Classical

def parity (k : ℕ) := decide (k%2 = 0)

theorem parity_step (k : ℕ) : parity (k+1) = !parity k := by
  rw [Bool.eq_iff_iff]; simp [parity]; omega

def report (side v : Bool) := if side then v else !v

def signal (p v : Bool) := if p then !v else v

theorem levels_append (w k z rank : ℕ) (last : ℕ → Bool) (p : Bool) :
    levels w last (k+2) z rank p =
    levels w (fun q => gate (if parity (k+1) then p else !p) (fun i => last (q*w+i)) w)
      (k+1) z rank p := by
  induction k generalizing z rank p with
  | zero => rw [levels,levels]; rfl
  | succ k ih =>
    rw [levels,levels]
    apply gate_ext
    intro i _
    rw [ih,parity_step (k+1)]
    cases parity (k+1) <;> simp

theorem signal_gate (p : Bool) (n : ℕ) (x : ℕ → Bool) :
    signal p (gate p x n) = true ↔ ∀ i : Fin n, signal (!p) (x i) = false := by
  cases p
  · simp only [signal,ite_true,Bool.false_eq_true,ite_false,Bool.not_false,Bool.not_eq_false',Seed.all_gate]
    exact ⟨fun h i => h i i.isLt,fun h i hi => h ⟨i,hi⟩⟩
  · change (!(gate true x n)) = true ↔ ∀ i : Fin n, x i = false
    rw [Bool.not_eq_true',Bool.eq_false_iff,ne_eq,gate_or]
    constructor
    · exact fun h i => Bool.eq_false_iff.mpr (fun he => h ⟨i,i.isLt,he⟩)
    · exact fun h ⟨i,hi,he⟩ => Bool.eq_false_iff.mp (h ⟨i,hi⟩) he

theorem stack_correct (m k : ℕ) (side : Bool) (last : ℕ → Bool) :
    report side (levels (midWidth m) last (k+1) (topWidth m) 0 true) =
      (stack m k).eval side (fun i => signal (parity (k+1)) (last ((stack m k).rank i))) := by
  induction k generalizing last with
  | zero =>
    change report side (gate true (fun i => last (0*topWidth m+i)) (topWidth m)) =
      hit side (fun i : Fin (topWidth m) => last i)
    have he : gate true (fun i => last (0*topWidth m+i)) (topWidth m) = true ↔
        ∃ i : Fin (topWidth m), last i = true := by
      rw [gate_or]; simp only [zero_mul,zero_add]
      exact ⟨fun ⟨i,hi,h⟩ => ⟨⟨i,hi⟩,h⟩,fun ⟨i,h⟩ => ⟨i,i.isLt,h⟩⟩
    by_cases h : ∃ i : Fin (topWidth m), last i = true
    · cases side <;> simp only [report,hit,he.mpr h,ite_eq_left h] <;> rfl
    · cases side <;> simp only [report,hit,Bool.eq_false_iff.mpr (mt he.mp h),ite_eq_right h] <;> rfl
  | succ k ih =>
    rw [levels_append,ih]
    let S := stack m k
    change S.eval side _ = S.eval side (zeros (fun u : S.I × Fin (midWidth m) =>
      signal (parity (k+1+1)) (last (u.2.val + midWidth m * (S.rank u.1).val))))
    apply congrArg (S.eval side)
    funext i
    rw [Bool.eq_iff_iff]
    simp [zeros,parity_step (k+1),signal_gate]
    apply forall_congr'
    intro j
    rw [mul_comm _ (midWidth m),add_comm _ j.val]

def index (m k : ℕ) : (stack m k).I × Fin m ≃ Fin (leafCount (k+1) m) :=
  ((((stack m k).rank.prodCongr (Equiv.refl _)).trans finProdFinEquiv)).trans
    (finCongr (by unfold leafCount; rw [Nat.add_sub_cancel]; ring))

def tape {m k : ℕ} (x : (stack m k).I × Fin m → Bool) : Tape :=
  put empty (fun i => x ((index m k).symm i))

theorem tape_read {m k : ℕ} (x : (stack m k).I × Fin m → Bool)
    (i : (stack m k).I) (j : Fin m) :
    tape x (((stack m k).rank i).val*m + j) = x (i,j) := by
  have he : ((index m k (i,j)) : ℕ) = ((stack m k).rank i).val*m+j := by
    change (j:ℕ) + m*((stack m k).rank i).val = _; ring
  rw [← he,tape,put_empty,Equiv.symm_apply_apply]

theorem tape_coding (m k : ℕ) : Coding (@tape m k) := by
  intro q
  rcases put_coding (leafCount (k+1) m) q with ⟨b,h⟩|⟨j,h⟩
  · exact Or.inl ⟨b,fun x => h _⟩
  · exact Or.inr ⟨(index m k).symm j,fun x => h (fun i => x ((index m k).symm i))⟩

theorem bottom_signal (p : Bool) (n : ℕ) (x : ℕ → Bool) :
    signal p (gate p (fun j => if p then !(x j) else x j) n) = true ↔
      ∀ j : Fin n, x j = true := by
  rw [signal_gate]; cases p <;> simp [signal]

theorem target_eq (m k : ℕ) (side : Bool) (x : (stack m k).I × Fin m → Bool) :
    readOnce (k+1) m side (tape x) = (stack m k).eval side (allOnes x) := by
  change report side (levels (midWidth m) (bottomRow (k+1) m (tape x)) (k+1) (topWidth m) 0 true) = _
  rw [stack_correct]
  apply congrArg ((stack m k).eval side)
  funext i
  rw [Bool.eq_iff_iff]
  change signal (parity (k+1)) (gate (parity (k+1)) (fun j => if parity (k+1) then
    !(tape x (((stack m k).rank i).val*m+j)) else tape x (((stack m k).rank i).val*m+j)) m) = true ↔ _
  rw [bottom_signal _ _ (fun j => tape x (((stack m k).rank i).val*m+j))]
  simp [tape_read,allOnes]

#print axioms target_eq
end Oracle.PH.Depth
end
