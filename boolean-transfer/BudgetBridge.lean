module
public import BooleanPrograms
public import Parameters
import Mathlib.Tactic.GCongr

@[expose] public section
noncomputable section
namespace BooleanTransfer.Bridge
open Finset Real
open scoped Classical
variable {m N T k : ℕ}

def bits (I : Type) : (I → Bool) ≃ (I → Bit) where
  toFun x i := if x i then 1 else 0
  invFun x i := decide (x i = 1)
  left_inv x := by funext i; cases h : x i <;> simp [h]
  right_inv x := by funext i; rcases bitCases (x i) with h|h <;> simp [h]

/-- Translate edges without contracting or adding transitions. -/
def translate (P : Program (Fin m) N) : GrowingBudget.Program m N where
  source := P.source
  sink := P.sink
  edge u l v := match l with
    | none => P.free u v
    | some (i,b) => P.test u v i (if b then 1 else 0)
  dag := by
    rintro u (_|⟨i,b⟩) v h
    · exact P.ordered _ _ (.inl h)
    · exact P.ordered _ _ (.inr ⟨i,_,h⟩)

variable (P : Program (Fin m) N)

theorem path_iff (x : GrowingBudget.Input m) (u v : Fin N) (t : ℕ) :
    P.Path (bits _ x) u v t ↔ ∃ l, (translate P).Path u v l ∧ GrowingBudget.Program.Hits x l ∧ l.length = t := by
  constructor
  · intro h; induction h with
    | nil => exact ⟨[],.nil _,by simp [GrowingBudget.Program.Hits],rfl⟩
    | free h _ ih =>
      obtain ⟨l,hp,hh,ht⟩ := ih; exact ⟨l,.free h hp,hh,ht⟩
    | query h _ ih =>
      obtain ⟨i,hi⟩ := h
      obtain ⟨l,hp,hh,ht⟩ := ih
      refine ⟨(i,x i)::l,.read hi hp,?_,by simp [ht]⟩
      intro j hj; rcases List.mem_cons.mp hj with rfl|hj
      · rfl
      · exact hh j hj
  · rintro ⟨l,hp,hh,rfl⟩; induction hp with
    | nil => exact .nil _
    | free h _ ih => exact .free h (ih hh)
    | @read u v a l j h _ ih =>
      obtain ⟨i,b⟩ := j
      have he : x i = b := hh _ List.mem_cons_self
      subst b
      exact .query ⟨i,h⟩ (ih fun j hj => hh j (List.mem_cons_of_mem _ hj))

theorem accept_iff (x : GrowingBudget.Input m) (t : ℕ) :
    P.accepts t (bits _ x) ↔ (translate P).Accept t x := by
  constructor
  · rintro ⟨k,ht,h⟩
    obtain ⟨l,hp,hh,hl⟩ := (path_iff P x _ _ _).mp h
    exact ⟨l,hp,hh,hl.le.trans ht⟩
  · rintro ⟨l,hp,hh,hl⟩; exact ⟨_,hl,(path_iff P x _ _ _).mpr ⟨l,hp,hh,rfl⟩⟩

theorem card_eq (t : ℕ) : ((translate P).accepted t).card = (P.accepted t).card := by
  have h := Fintype.sum_equiv (bits (Fin m))
    (fun x => if (translate P).Accept t x then (1:ℕ) else 0)
    (fun x => if P.accepts t x then (1:ℕ) else 0) (fun x => if_congr (accept_iff P x t).symm rfl rfl)
  rw [sum_boole, Nat.cast_id, sum_boole, Nat.cast_id] at h
  exact h

/-- Natural and real tower denominators agree for integer budgets. -/
theorem tower_eq (k : ℕ) : GrowingBudget.tower k = (budget k : ℝ) := by
  let d := 2^14 * (k+1)
  have hd : GrowingBudget.D k = d := by
    rw [GrowingBudget.D, ← Nat.cast_add_one, Nat.ceil_natCast]
  have hpos : 0 < (d:ℝ) := by unfold d; positivity
  have hc : ⌈log (d:ℝ) / log 2⌉₊ = Nat.clog 2 d := by
    have he (n : ℕ) : ⌈log (d:ℝ) / log 2⌉₊ ≤ n ↔ Nat.clog 2 d ≤ n := by
      rw [Nat.ceil_le,div_le_iff₀ (by positivity : 0 < log 2), ← log_pow,
        log_le_log_iff hpos (by positivity), Nat.clog_le_iff_le_pow (by decide)]
      exact_mod_cast Iff.rfl
    exact le_antisymm ((he _).mpr le_rfl) ((he _).mp le_rfl)
  have exp2 (n : ℕ) : exp (n * log 2) = ((2^n : ℕ) : ℝ) := by
    rw [exp_nat_mul,exp_log (by norm_num)]; norm_cast
  unfold GrowingBudget.tower
  rw [show (15:ℝ)*GrowingBudget.cap k = ((15*GrowingBudget.cap k:ℕ):ℝ) by push_cast; rfl,
    exp2,exp2]
  unfold GrowingBudget.cap GrowingBudget.depth; rw [hd,hc]; rfl

/-- Strictly exceeding the integer threshold is sufficient; the floor
can only shrink its right hand side. -/
theorem small_cost (Q : GrowingBudget.Program m N) (hn : 2 ≤ N)
    (h : N * 2^m < (Q.accepted T).card * 2^(m/budget k)) :
    (Q.accepted T).Nonempty ∧ GrowingBudget.tower k < (m:ℝ) ∧ Q.cost T < (m:ℝ)/GrowingBudget.tower k := by
  have ha : 0 < (Q.accepted T).card := Nat.pos_of_mul_pos_right ((Nat.zero_le _).trans_lt h)
  have hne := card_pos.mp ha
  have hn' : 2 ≤ (N:ℝ) := by exact_mod_cast hn
  have hN : 0 < (N:ℝ) := by linarith
  have hA : 0 < ((Q.accepted T).card:ℝ) := by exact_mod_cast ha
  have h₂ : 0 < log 2 := by positivity
  have h1 : 1 ≤ Q.cost T := by
    unfold GrowingBudget.Program.cost
    rw [le_div_iff₀ h₂, one_mul]
    exact (log_le_log (by norm_num) hn').trans (le_add_of_nonneg_right (Q.inverse_density_nonneg hne))
  have hs : Q.cost T < (m:ℝ)/GrowingBudget.tower k := by
    have he : (N:ℝ)*2^m < (Q.accepted T).card*(2:ℝ)^(m/budget k) := by exact_mod_cast h
    have hl := log_lt_log (by positivity) he
    rw [log_mul hN.ne' (by positivity),log_mul hA.ne' (by positivity), log_pow, log_pow] at hl
    have hq : ((m/budget k:ℕ):ℝ) ≤ (m:ℝ)/GrowingBudget.tower k := by
      rw [le_div_iff₀ (show 0 < GrowingBudget.tower k from exp_pos _), tower_eq]
      exact_mod_cast Nat.div_mul_le_self m (budget k)
    unfold GrowingBudget.Program.cost
    rw [div_lt_iff₀ h₂, log_div (by positivity) hA.ne', log_pow]
    linarith only [hl,mul_le_mul_of_nonneg_right hq h₂.le]
  exact ⟨hne,(one_lt_div (show 0 < GrowingBudget.tower k from exp_pos _)).mp (h1.trans_lt hs),hs⟩

#print axioms path_iff
#print axioms tower_eq
#print axioms small_cost
end BooleanTransfer.Bridge
