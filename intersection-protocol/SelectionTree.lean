import Threshold
import Compose

namespace IntersectionProtocol.Threshold
open Finset
noncomputable section
variable {X ι β : Type*} [DecidableEq β] [DecidableEq ι] [Fintype ι]

def roundCost (H p : ℕ) := 1 + 2*Nat.clog 2 (4*H*p+1)

omit [DecidableEq ι] in
/-- Alice sends her two rounded weights. Bob can then return the comparison
bit using his two local weights. -/
theorem bisect_tree (H : ℕ) (A B : X → β → Finset ι) (r : ℕ) (S : Finset β) :
    Can (r * roundCost H (Fintype.card ι)) (fun _ _ => True)
      (fun x y => bisect H (A x) (B y) r S) := by
  let M := range (4*H*Fintype.card ι+1)
  let L := Nat.clog 2 (4*H*Fintype.card ι+1)
  have size : M.card ≤ 2^L := by rw [show M = range _ from rfl, card_range]; exact Nat.le_pow_clog one_lt_two _
  induction r generalizing S with
  | zero => exact Can.constant S fun _ _ _ => rfl
  | succ r ih =>
    by_cases hm : 2 ≤ S.card
    case neg => exact Can.constant S fun _ _ _ => by rw [bisect, ite_eq_right hm]
    let U := half S
    let V := S \ U
    let c := r * roundCost H (Fintype.card ι)
    have member (x T) : message H (A x) T ∈ M := mem_range.mpr (Nat.lt_succ_of_le (message_le _ _ _))
    rw [show (r+1)*roundCost H (Fintype.card ι) = c+1+L+L by
      rw [Nat.succ_mul]; unfold c roundCost L; omega]
    refine Can.send false L M (fun m x => message H (A x) U = m) size
      (fun x _ _ => ⟨_, member x U, rfl⟩) ?_
    intro a _
    refine Can.send false L M (fun m x => message H (A x) V = m) size
      (fun x _ _ => ⟨_, member x V, rfl⟩) ?_
    intro b _
    let test := fun y => (message H (B y) U : ℝ)-a ≤ (message H (B y) V : ℝ)-b
    have eq (x y) (ha : message H (A x) U = a) (hb : message H (A x) V = b) :
        descend H (A x) (B y) S = if test y then U else V := by
      change (if (message H (B y) U : ℝ) - message H (A x) U ≤
        (message H (B y) V : ℝ) - message H (A x) V then U else V) = _
      rw [ha, hb]
    refine Can.ask true test ?_ ?_
    · obtain ⟨t, ht, he⟩ := ih U
      refine ⟨t, ht, fun x y h => ?_⟩
      change t.eval x y = bisect H (A x) (B y) (r+1) S
      rw [bisect, ite_eq_left hm, eq x y h.1.1.2 h.1.2, ite_eq_left (show test y from h.2)]
      exact he x y trivial
    · obtain ⟨t, ht, he⟩ := ih V
      refine ⟨t, ht, fun x y h => ?_⟩
      change t.eval x y = bisect H (A x) (B y) (r+1) S
      rw [bisect, ite_eq_left hm, eq x y h.1.1.2 h.1.2, ite_eq_right (show ¬test y from h.2)]
      exact he x y trivial

def selectionCost (H p t m : ℕ) := (2*t+m)*Nat.clog 2 (p+1) + H*roundCost H p

/-- The public report computed by the actual selected leaf. Its size cap
is the only promise needed for communication, not for decoding. -/
theorem selected_tree (S : Finset β) (hs : S.Nonempty) (A B : X → β → Finset ι)
    (P K : ℝ) (m : ℕ) :
    Can (selectionCost (height S.card) (Fintype.card ι) ⌈K+1+2*P⌉₊ m)
      (fun x y => (selected S (A x) (B y) P K).card ≤ m)
      (fun x y => selected S (A x) (B y) P K) := by
  classical
  let H := height S.card
  let p := Fintype.card ι
  let t := ⌈K+1+2*P⌉₊
  let L := Nat.clog 2 (p+1)
  let sparse := (univ : Finset (Finset ι)).filter (fun D => D.card ≤ m)
  have pow (r) : (p+1)^r ≤ 2^(r*L) := by
    rw [mul_comm r, pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two _) r
  obtain ⟨tree, ht, he⟩ := bisect_tree H A B H S
  refine Can.follow tree _ ht ?_
  intro J
  by_cases single : ∃ j, J = {j}
  case neg =>
    refine Can.constant ∅ fun x y h => ?_
    have size : S.card ≤ 2^H := (Nat.le_pow_clog one_lt_two _).trans
      (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    obtain ⟨j, _, eq, _⟩ := bisect_bound H (A x) (B y) H S hs size
    exact absurd ⟨j, h.2.symm.trans ((he x y trivial).trans eq)⟩ single
  obtain ⟨j, rfl⟩ := single
  let enc := (hamming_code ι t).choose
  let dec := (hamming_code ι t).choose_spec.choose
  have local_eq (x y) (hh : tree.eval x y = {j}) : selected S (A x) (B y) P K =
      dec (enc (A x j)) (B y j) \ B y j := by
    unfold selected
    have eq : bisect (height S.card) (A x) (B y) (height S.card) S = {j} :=
      (he x y trivial).symm.trans hh
    rw [eq, singleton_biUnion]
    rfl
  rw [add_mul, add_comm (2*t*L)]
  refine Can.send false (2*t*L) univ (fun e x => enc (A x j) = e)
    (by rw [card_univ, Fintype.card_fin]; exact pow _) (fun x _ _ => ⟨_, mem_univ _, rfl⟩) ?_
  intro e _
  rw [← zero_add (m * Nat.clog 2 (Fintype.card ι + 1))]
  refine Can.send true (m*L) sparse (fun R y => dec e (B y j) \ B y j = R)
    ((sparse_count m).trans (pow _)) ?_ ?_
  · intro x y h
    have hh := local_eq x y h.1.2
    rw [show enc (A x j) = e from h.2] at hh
    exact ⟨_, mem_filter.mpr ⟨mem_univ _, h.1.1⟩, hh.symm⟩
  · intro R _
    refine Can.constant R fun x y h => ?_
    rw [local_eq x y h.1.1.2, show enc (A x j) = e from h.1.2]
    exact Eq.symm h.2
end
end IntersectionProtocol.Threshold
