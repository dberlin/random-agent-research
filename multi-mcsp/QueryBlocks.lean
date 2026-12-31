module

public import QueryImages

@[expose] public section
noncomputable section
namespace Multi.QueryTail
open Multi.ParityEdges Classical Finset

variable {b p : ℕ}

/-- All the actual queries may be chosen to test one positive literal;
    unused depth is filled by a constant stop query. -/
inductive Singles {b : ℕ} : ∀ {p : ℕ}, QueryTree b p → Prop where
  | leaf (w : Bool) : Singles (.leaf w)
  | idle {p : ℕ} {f : Bool → QueryTree b p} : (∀ w, Singles (f w)) → Singles (.branch (.stop false) f)
  | ask {p : ℕ} (j : Fin b) {f : Bool → QueryTree b p} : (∀ w, Singles (f w)) →
      Singles (.branch (.lit j true (.stop false)) f)

private theorem block_tree (p : ℕ) (A : Finset (Fin b)) (cap : A.card ≤ p) (s : ℕ) :
    ∃ t : QueryTree b p, Singles t ∧ ∀ x,
      evalTree t x = decide ((s + ∑ i ∈ A, (x i).toNat) % 2 = 1) := by
  induction p generalizing A s with
  | zero =>
    have h := card_eq_zero.mp (Nat.eq_zero_of_le_zero cap)
    exact ⟨.leaf (decide (s%2 = 1)),.leaf _,fun x => by simp [evalTree,h]⟩
  | succ p ih =>
    rcases eq_empty_or_nonempty A with rfl|⟨i,hi⟩
    · obtain ⟨t,one,read⟩ := ih ∅ (by simp) s
      exact ⟨.branch (.stop false) (fun _ => t),.idle (fun _ => one),read⟩
    · have limit : (A.erase i).card ≤ p := by rw [card_erase_of_mem hi]; omega
      choose sub ok read using fun w : Bool => ih (A.erase i) limit (s+w.toNat)
      refine ⟨.branch (.lit i true (.stop false)) sub,.ask i ok,fun x => ?_⟩
      have bit : evalQuery (.lit i true (.stop false)) x = x i := by simp [evalQuery]
      rw [evalTree,bit,read,← add_sum_erase _ (fun i => (x i).toNat) hi,Nat.add_assoc]

private def group (p : ℕ) (i : Fin b) : Fin ((b-1)/p+1) :=
  ⟨i.val/p,Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : i.val ≤ b-1))⟩

private theorem group_size (hp : 1 ≤ p) (j : Fin ((b-1)/p+1)) :
    #{i : Fin b | group p i = j} ≤ p := by
  refine le_trans ?_ (card_range p).le
  refine card_le_card_of_injOn (fun i : Fin b => i.val % p)
    (fun i _ => mem_range.mpr (Nat.mod_lt _ hp)) ?_
  intro i hi k hk eq
  change i.val % p = k.val % p at eq
  have same : i.val/p = k.val/p := congrArg Fin.val
    ((mem_filter.mp hi).2.trans (mem_filter.mp hk).2.symm)
  exact Fin.ext ((Nat.mod_add_div i.val p).symm.trans (by rw [eq,same,Nat.mod_add_div]))

/-- Sharpness of the order b/p: take exactly ceil(b/p) consecutive blocks.
    Even the total image has at most 2^ceil(b/p) words. -/
theorem block_parities (hb : 1 ≤ b) (hp : 1 ≤ p) :
    ∃ ts : List (QueryTree b p), ts.length = (b-1)/p+1 ∧ ts.length ≤ b ∧ (∀ t ∈ ts, Singles t) ∧
      separates ts ∧ (univ.image (strings ts)).card ≤ 2^((b-1)/p+1) := by
  let k := (b-1)/p+1
  let A := fun j : Fin k => univ.filter fun i : Fin b => group p i = j
  choose trees single eval using fun j : Fin k => block_tree p (A j) (group_size (b := b) hp j) 0
  let bits := fun (x : Cube b) j => decide ((∑ i ∈ A j, (x i).toNat) % 2 = 1)
  have form (x : Cube b) : strings (List.ofFn trees) x = List.ofFn (bits x) := by
    simp [strings,output,List.map_ofFn,Function.comp_def,run_compileTree_fst,eval,bits]
  refine ⟨List.ofFn trees,List.length_ofFn,?_,?_,?_,?_⟩
  · rw [List.length_ofFn]; unfold k; have := Nat.div_le_self (b-1) p; omega
  · intro t ht
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ht
    exact single j
  · intro x y h
    rw [form,form] at h
    have eq := List.ofFn_injective h
    have same (j : Fin k) : (∑ i ∈ A j, (x i).toNat) % 2 = (∑ i ∈ A j, (y i).toNat) % 2 := by
      have hi := decide_eq_decide.mp (congrFun eq j)
      omega
    have total (z : Cube b) : (∑ i, (z i).toNat) % 2 =
        (∑ j : Fin k, (∑ i ∈ A j, (z i).toNat) % 2) % 2 := by
      rw [← sum_nat_mod]
      exact congrArg (· % 2) (sum_fiberwise univ (group p) (fun i => (z i).toNat)).symm
    unfold parity
    rw [total x,total y,show (∑ j : Fin k, (∑ i ∈ A j, (x i).toNat) % 2) =
        ∑ j : Fin k, (∑ i ∈ A j, (y i).toNat) % 2 from sum_congr rfl (fun j _ => same j)]
  · have sub : univ.image (strings (List.ofFn trees)) ⊆
        univ.image (fun f : Fin k → Bool => List.ofFn f) := by
      intro w hw
      obtain ⟨x,_,rfl⟩ := mem_image.mp hw
      exact mem_image.mpr ⟨bits x,mem_univ _,(form x).symm⟩
    exact (card_le_card sub).trans (card_image_le.trans (by simp [k]))

end Multi.QueryTail
