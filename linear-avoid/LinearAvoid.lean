module

public import Records
public import Mathlib.Data.Finset.Card

@[expose] public section

namespace LinearAvoid
variable {n L : ℕ} {X : Type} [DecidableEq X] (m : Model n L X)

def lastLevel (hn : 0 < n) : Fin n := ⟨n-1, by omega⟩

def leaf (p : Head n X) : Key n X :=
  ready m (lastLevel m.pos) p (target m (marks (stack m n p)))

theorem leaf_value (p : Head n X) :
    ∃ i, value m (leaf m p) = score (history m n (stack m n p)
      (target m (marks (stack m n p)))) i := by
  have h : (lastLevel m.pos).val + 1 = n := Nat.sub_add_cancel m.pos
  unfold leaf
  simpa only [h] using ready_value m (lastLevel m.pos) p (target m (marks (stack m n p)))

omit [DecidableEq X] in
theorem leaf_inj : Function.Injective (leaf m) := by
  intro p q he
  have h := congrArg (recover m) he
  simp only [leaf, ready_recover] at h
  exact congrArg Prod.fst h

def finish (d : Fin n) (p : Head n X) (z : X) : Key n X :=
  match d with
  | ⟨0,_⟩ => leaf m (special z)
  | ⟨a+1,h⟩ => ready m ⟨a,by omega⟩ (slot m ⟨a+1,h⟩ p).2 z

def improve : Key n X → X → Key n X
  | .push d _ _ [], z => leaf m (d.castSucc,z)
  | .push d _ _ (c::cs), z => .push d z c cs
  | .merge d p t _ _, z =>
    if t+1 = n then finish m d p z
    else .merge d p (t+1) z (((m.word.pack (slot m d p).1).drop (t+1)).headD false)

def Improves (k : Key n X) := Function.Injective (improve m k) ∧
  ∀ z, m.g z = output k → Valid L (improve m k z) ∧ value m (improve m k z) < value m k

theorem push_step (d : Fin n) (x : X) (b : Bool) (bs : List Bool) (h : bs.length < L) :
    Improves m (.push d x b bs) := by
  cases bs with
  | nil =>
    refine ⟨fun _ _ e => congrArg Prod.snd (leaf_inj m e), ?_⟩
    intro z hz
    refine ⟨ready_valid m _ _ _, ?_⟩
    obtain ⟨i,hi⟩ := leaf_value m (d.castSucc,z)
    rw [improve,hi]
    have he : grow m.g L z [] = grow m.g (L-1) x [b] := by
      change m.g z = (x,b) at hz
      conv => lhs; arg 2; rw [← Nat.sub_add_cancel m.wide]
      rw [grow, hz]
    have hp := pushed m d z i 1
    rw [he] at hp
    exact hp
  | cons c cs =>
    refine ⟨fun _ _ e => congrArg Prod.fst (congrArg output e), ?_⟩
    intro z hz
    change m.g z = (x,b) at hz
    rw [List.length_cons] at h
    refine ⟨show cs.length < L by omega, ?_⟩
    simp only [improve,value, List.length_cons]
    rw [show L-(cs.length+1) = L-(cs.length+1+1)+1 by omega, grow, hz]
    exact lower_stage _ (Nat.lt_succ_self _)

theorem finish_merge (inv : ∀ z, m.address (route m z n) = z)
    (d : Fin n) (p : Head n X) :
    Function.Injective (finish m d p) ∧ ∀ z, Valid L (finish m d p z) ∧
      value m (finish m d p z) < score (mergeWord m d p (grow m.g n z [])) 1 := by
  cases d with
  | mk a ha =>
    cases a with
    | zero =>
      refine ⟨fun _ _ e => congrArg Prod.snd (leaf_inj m e), ?_⟩
      intro z
      obtain ⟨i,hi⟩ := leaf_value m (special z)
      refine ⟨ready_valid m _ _ _, ?_⟩
      rw [finish,hi]
      exact lt_trans (diagonal m inv z i 1) (merged m ⟨0,ha⟩ p z 1 1)
    | succ a =>
      let d : Fin n := ⟨a+1,ha⟩
      let e : Fin n := ⟨a,by omega⟩
      let q := (slot m d p).2
      change Function.Injective (ready m e q) ∧ ∀ z, Valid L (ready m e q z) ∧
        value m (ready m e q z) < score (mergeWord m d p (grow m.g n z [])) 1
      constructor
      · intro z w he
        have hr := congrArg (recover m) he
        rw [ready_recover, ready_recover] at hr
        exact congrArg Prod.snd hr
      · intro z
        obtain ⟨i,hi⟩ := ready_value m e q z
        refine ⟨ready_valid m _ _ _, ?_⟩
        rw [hi]
        exact merged m d p z i 1

theorem merge_step (inv : ∀ z, m.address (route m z n) = z)
    (d : Fin n) (p : Head n X) (t : ℕ) (x : X) (b : Bool) (ht : t < n) :
    Improves m (.merge d p t x b) := by
  let ys := m.word.pack (slot m d p).1
  have len : ys.length = n := m.word.size _
  by_cases last : t+1 = n
  · obtain ⟨hf,step⟩ := finish_merge m inv d p
    have eq : improve m (.merge d p t x b) = finish m d p := by funext; simp [improve,last]
    unfold Improves
    rw [eq]
    refine ⟨hf,?_⟩
    intro z hz
    change m.g z = (x,b) at hz
    obtain ⟨hv,hs⟩ := step z
    refine ⟨hv, ?_⟩
    have he : grow m.g n z [] = grow m.g t x [b] := by
      conv => lhs; arg 2; rw [← last]
      rw [grow, hz]
    rw [he] at hs
    change value m (finish m d p z) < score (mergeWord m d p (grow m.g t x (b :: ys.drop (t+1)))) (n-t)
    rw [show ys.drop (t+1) = [] by rw [last, ← len, List.drop_length], show n-t = 1 by omega]
    exact hs
  · have pos : 0 < (ys.drop (t+1)).length := by rw [List.length_drop, len]; omega
    let c := (ys.drop (t+1)).headD false
    have eq : improve m (.merge d p t x b) = fun z => .merge d p (t+1) z c := by
      funext; simp [improve,last,c,ys]
    unfold Improves
    rw [eq]
    refine ⟨fun _ _ e => congrArg Prod.fst (congrArg output e), ?_⟩
    intro z hz
    change m.g z = (x,b) at hz
    refine ⟨show t+1 < n by omega, ?_⟩
    have hs : c :: ys.drop (t+1+1) = ys.drop (t+1) := by
      rw [← List.drop_drop, List.drop_one]; exact restore _ pos
    change score (mergeWord m d p (grow m.g (t+1) z (c :: ys.drop (t+1+1)))) (n-(t+1)) <
      score (mergeWord m d p (grow m.g t x (b :: ys.drop (t+1)))) (n-t)
    rw [hs, grow, hz]
    exact lower_stage _ (by omega)

theorem descent (inv : ∀ z, m.address (route m z n) = z) (k : Key n X) (h : Valid L k) :
    Improves m k := by
  cases k with
  | push d x b bs => exact push_step m d x b bs h
  | merge d p t x b => exact merge_step m inv d p t x b h

theorem minimum_avoids (inv : ∀ z, m.address (route m z n) = z) (k : Key n X)
    (h : Valid L k) (least : ∀ u, Valid L u → value m k ≤ value m u) :
    output k ∉ Set.range m.g := by
  obtain ⟨_,step⟩ := descent m inv k h
  rintro ⟨z,hz⟩
  obtain ⟨hv,hs⟩ := step z hz
  exact (least _ hv).not_gt hs

theorem fiber_bound (inv : ∀ z, m.address (route m z n) = z) (k : Key n X)
    (h : Valid L k) (fiber : Finset X) (before : Finset (Key n X))
    (pre : ∀ z ∈ fiber, m.g z = output k)
    (covers : ∀ u, Valid L u → value m u < value m k → u ∈ before) :
    fiber.card ≤ before.card := by
  classical
  obtain ⟨hf,step⟩ := descent m inv k h
  rw [← Finset.card_image_of_injective fiber hf]
  apply Finset.card_le_card
  intro u hu
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hu
  exact covers _ (step z (pre z hz)).1 (step z (pre z hz)).2

#print axioms descent
#print axioms minimum_avoids
#print axioms fiber_bound
end LinearAvoid
