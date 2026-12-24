module

public import Band

@[expose] public section

namespace GeodesicConsensus
noncomputable section
variable {I : Type} [DecidableEq I] {x : Word I} {p : List I} {f : Word I → Bool} {b : Bool}

/-- The cost of the one-layer bookkeeping order, which always deletes first. -/
def swapLoss (f : Word I → Bool) (x : Word I) : List I → ℕ
  | i :: j :: p => jump (f x) (f (flip (flip x i) j)) + swapLoss f (flip (flip x i) j) p
  | _ => 0

/-- A silent edge belongs to the lower endpoint if zero and the upper if one. -/
def launch (f : Word I → Bool) (x : Word I) (b : Bool) : List I → ℕ
  | [] => 0
  | i :: _ => if f x = b ∧ f (flip x i) = b then 1 else 0

def turn (b a y z : Bool) := if y = !b then jump a z else 0

/-- Only eligible centres with distinct neighbour labels contribute. -/
def turns (f : Word I → Bool) (x : Word I) (b : Bool) : List I → ℕ
  | i :: j :: p => turn b (f x) (f (flip x i)) (f (flip (flip x i) j)) +
      turns f (flip x i) (!b) (j :: p)
  | _ => 0

lemma launch_le (f : Word I → Bool) (x : Word I) (b : Bool) (p : List I) :
    launch f x b p ≤ 1 := by
  cases p with
  | nil => exact Nat.zero_le _
  | cons => rw [launch]; split <;> omega

lemma launch_zero (other : f x ≠ b) (p : List I) : launch f x b p = 0 := by
  cases p <;> simp [launch,other]

lemma turns_tail (f : Word I → Bool) (x : Word I) (b : Bool) (i : I) (p : List I) :
    turns f (flip x i) (!b) p ≤ turns f x b (i :: p) := by
  cases p with
  | nil => simp [turns]
  | cons => rw [turns]; exact Nat.le_add_left ..

private lemma single_charge (b a y z : Bool) (keep : ¬(a = !b ∧ y = !b ∧ z = !b)) :
    1 + (if y = !b ∧ z = !b then 1 else 0 : ℕ) ≤
      jump a y + (if a = b ∧ y = b then 1 else 0) + turn b a y z := by
  revert b a y z
  decide

variable [Fintype I] {r : ℕ}

lemma Band.swap_order (band : Band f r 0) {x : Word I} {p : List I}
    (weight : ones x = r) (zig : Zig x true p)
    (unique : p.Nodup) (even : p.length % 2 = 0) :
    ∃ q : List I, q.Perm p ∧ p.length ≤ changes f x q + swapLoss f x p := by
  match p with
  | [] => exact ⟨[],List.Perm.refl _,by simp⟩
  | [i] => simp at even
  | i :: j :: rest =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
    have ne : i ≠ j := fun e => fresh (by simp [e])
    obtain ⟨eq,follow⟩ := zig.pair
    obtain ⟨q,perm,le⟩ := band.swap_order (eq.trans weight) follow (List.nodup_cons.mp tail).2
      (by simp only [List.length_cons] at even; omega)
    have down : f (flip x i) = false := by
      have e := ones_flip x i
      rw [Zig] at zig
      rw [zig.1] at e; simp at e
      exact band.1 _ (by omega)
    have up : f (flip x j) = true := by
      have e := ones_flip x j
      rw [zig.second ne] at e; simp at e
      exact band.2 _ (by omega)
    cases a : f x with
    | false =>
      refine ⟨j :: i :: q,(List.Perm.cons j (.cons i perm)).trans (.swap i j rest),?_⟩
      rw [changes,changes,flip_commute x j i,swapLoss,up,a]
      cases z : f (flip (flip x i) j) <;> simp only [List.length_cons,jump] <;> norm_num <;> omega
    | true =>
      refine ⟨i :: j :: q,.cons i (.cons j perm),?_⟩
      rw [changes,changes,swapLoss,down,a]
      cases z : f (flip (flip x i) j) <;> simp only [List.length_cons,jump] <;> norm_num <;> omega
termination_by p.length

/-- Exchange both incident flips at a double assignment. This consumes two
edges, not the next vertex: another repair can start there immediately. -/
lemma Band.repair_order (band : Band f r 1) {x : Word I} {b : Bool} {p : List I}
    (weight : ones x = r+b.toNat)
    (zig : Zig x b p) (unique : p.Nodup) :
    ∃ q : List I, q.Perm p ∧ p.length ≤ changes f x q + launch f x b p + turns f x b p + 1 := by
  match p with
  | [] => exact ⟨[],List.Perm.refl _,by simp⟩
  | [i] => exact ⟨[i],List.Perm.refl _,by simp⟩
  | i :: j :: rest =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
    by_cases repair : f x = !b ∧ f (flip x i) = !b ∧ f (flip (flip x i) j) = !b
    · have ne : i ≠ j := fun e => fresh (by simp [e])
      have off := band.off weight (zig.second ne)
      obtain ⟨eq,follow⟩ := zig.pair
      obtain ⟨q,perm,le⟩ := band.repair_order (eq.trans weight) follow (List.nodup_cons.mp tail).2
      rw [launch_zero (by rw [repair.2.2]; cases b <;> decide)] at le
      refine ⟨j :: i :: q,(List.Perm.cons j (.cons i perm)).trans (.swap i j rest),?_⟩
      have price := (turns_tail f (flip x i) (!b) j rest).trans (turns_tail f x b i (j :: rest))
      rw [Bool.not_not] at price
      rw [changes,changes,flip_commute x j i,off,repair.1,repair.2.2]
      have first : jump (!b) b = 1 := by cases b <;> rfl
      have second : jump b (!b) = 1 := by cases b <;> rfl
      rw [first,second,List.length_cons,List.length_cons]; omega
    · have next := zig.next weight
      rw [Zig] at zig
      obtain ⟨q,perm,le⟩ := band.repair_order next zig.2 tail
      refine ⟨i :: q,.cons i perm,?_⟩
      have charge := single_charge _ _ _ _ repair
      rw [changes,launch,turns,List.length_cons]
      rw [launch] at le
      omega
termination_by p.length

/-- Both estimates concern the maximum over all physical flip orders. -/
theorem Band.one_loss (band : Band f r 0) (size : Fintype.card I = 2*r) (weight : ones x = r)
    (full : Full p) (zig : Zig x true p) : deficit f x ≤ swapLoss f x p := by
  obtain ⟨_,perm,le⟩ := band.swap_order weight zig full.1 (by rw [full.length,size]; omega)
  exact full.loss perm le

theorem Band.two_loss (band : Band f r 1) (weight : ones x = r+b.toNat)
    (full : Full p) (zig : Zig x b p) : deficit f x ≤ 2 + turns f x b p := by
  obtain ⟨_,perm,le⟩ := band.repair_order weight zig full.1
  exact full.loss perm (by have := launch_le f x b p; omega)

end
end GeodesicConsensus
