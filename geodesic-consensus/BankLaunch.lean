module

public import LaunchSite

@[expose] public section
namespace GeodesicConsensus.Reference
open Finset Equiv Switch Settings
open scoped Classical
noncomputable section

variable {I B K : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
  [Fintype K] [DecidableEq K] {P k b r s : ℕ} {S : Word I}

omit [DecidableEq I] in
lemma perm_weight (x : Word I) (τ : Perm I) : ones (x ∘ τ) = ones x :=
  Equiv.sum_comp τ (fun i => (x i).toNat)

lemma conditional_comm (S z : Word I) (T y : Word K) (g : Perm K → Perm I → ℝ) :
    conditional T (fun σ => conditional S (g σ) z) y =
      conditional S (fun τ => conditional T (fun σ => g σ τ) y) z := by
  simp only [conditional,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun τ _ => sum_congr rfl fun σ _ => mul_left_comm _ _ _

namespace Bank
variable (L : Bank I B K P) (F : Word K → Bool) (C : Cuts k b P) (O : ActiveOrder S k)

omit [DecidableEq I] [DecidableEq B] [DecidableEq K] in
lemma weight (bal : ∀ t, ones (L.u t) = L.a) (n : ℕ) (x : Word I) :
    ones (L.word n x) = ones x + P * L.a := by
  have each (t : Fin P) : ones (L.oriented n t) = L.a := by
    unfold oriented
    split
    · have eq := ones_opposite (L.u t)
      rw [bal,L.size] at eq
      omega
    · exact bal t
  let g := Sum.elim x (fun z : Fin P × B => L.oriented n z.1 z.2)
  have eq : ones (L.word n x) = ∑ j, (g j).toNat := Equiv.sum_comp L.w.symm (fun j => (g j).toNat)
  rw [eq,Fintype.sum_sum_type,Fintype.sum_prod_type]
  change ones x + ∑ t, ones (L.oriented n t) = _
  simp [each]

/-- Move the entire physical layout, including its frozen exterior. -/
def pull (F : Word K → Bool) (σ : Perm K) (x : Word K) := F (x ∘ σ)

omit [Fintype K] [DecidableEq K] in
private lemma launch_eq (i : Fin C.count) (σ : Perm K) (τ : Perm I) :
    ((L.schedule (pull F σ) C O).leg i).P.launch τ =
      law (Buffer.base (L.a-L.j-1) L.H)
        ((physical (L.rule (pull F σ) (C.slot i)) L.size L.width L.room L.j).event
          (O.x (C.cut i.castSucc) ∘ τ) (τ.symm (O.add (C.cut i.castSucc)))) L.H none := by
  let D := physical (L.rule (pull F σ) (C.slot i)) L.size L.width L.room L.j
  have hi : C.cut i.castSucc < k := by have := C.bound i; omega
  change (O.turnAt hi (2*0)).test D (O.turnAt hi (2*0)).i τ none = _
  rw [O.even_turn hi 0 hi]
  change law D.base (D.event (flip (O.x (C.cut i.castSucc)) (O.add (C.cut i.castSucc)) ∘ τ)
    (τ.symm (O.add (C.cut i.castSucc)))) D.H none = _
  rw [← relabel,reverse_event]
  rfl

private lemma single (band : Band F r s) (height : L.H = s+2) (fit : L.a ≤ r)
    (offset : L.j ≤ s) (bal : ∀ t, ones (L.u t) = L.a) (population : ones S + P*L.a = r+L.j)
    (i : Fin C.count) (τ : Perm I) (y : Word K) (hy : ones y = r+L.j) :
    conditional (L.word 0 (S ∘ τ)) (fun σ => ((L.schedule (pull F σ) C O).leg i).P.launch τ) y ≤
      64*((s:ℝ)+2)^2 / (L.a+1) := by
  let t := C.slot i
  let d := C.cut i.castSucc
  let q := τ.symm (O.add d)
  have hi : d < k := by have := C.bound i; unfold d; omega
  obtain ⟨off,orig⟩ := O.insertAt d hi
  have oz : (S ∘ τ) q = false := by simp [q,orig]
  have xz : (O.x d ∘ τ) q = false := by simp [q,off]
  have wt : ones (Packet.assemble (L.expose t) (L.exterior t t.val) (L.u t) (O.x d ∘ τ)) = r+L.j := by
    rw [L.enter,L.weight bal,perm_weight,O.low d hi.le,population]
  have start : ones y = ones (Packet.assemble (L.expose t) (L.exterior t 0) (L.u t) (S ∘ τ)) := by
    rw [L.initial,L.weight bal,perm_weight,population,hy]
  have price := LaunchSite.price (L.expose t) q F band L.size (by rw [← height]; exact L.room)
    fit offset _ _ _ _ _ oz xz (bal t) wt y start
  rw [L.initial] at price
  simp_rw [L.launch_eq F C O i]
  have transfer (H : ℕ) (width : 2 ≤ H) (room : 2*H ≤ L.a) (eq : H = s+2) :
      conditional (L.word 0 (S ∘ τ)) (fun σ =>
        law (Buffer.base (L.a-L.j-1) H)
          ((physical (L.rule (pull F σ) t) L.size width room L.j).event (O.x d ∘ τ) q) H none) y ≤
          64*((s:ℝ)+2)^2 / (L.a+1) := by
    subst H
    exact price.le
  exact transfer L.H L.width L.room height

/-- The launch bound holds at every physical start. The active relabelling
is averaged inside the packet bill, not postselected on the launch. -/
theorem launches (band : Band F r s) (height : L.H = s+2) (fit : L.a ≤ r)
    (offset : L.j ≤ s) (bal : ∀ t, ones (L.u t) = L.a) (population : ones S + P*L.a = r+L.j)
    (z : Word I) (hz : ones z = ones S) (y : Word K) (hy : ones y = r+L.j) :
    conditional (L.word 0 z) (fun σ => (L.schedule (pull F σ) C O).launches z) y ≤
      (2*k : ℕ) * (64*((s:ℝ)+2)^2 / (L.a+1)) := by
  let g := fun (i : Fin C.count) (σ : Perm K) => ((L.schedule (pull F σ) C O).leg i).P.launch
  let c := 64*((s:ℝ)+2)^2 / (L.a+1)
  have each (i : Fin C.count) : conditional (L.word 0 z) (fun σ => conditional S (g i σ) z) y ≤ c := by
    rw [conditional_comm]
    apply conditional_bound S z hz
    intro τ hτ
    rw [← hτ]
    exact L.single F C O band height fit offset bal population i τ y hy
  change (∑ σ, given (L.word 0 z) y σ * ∑ i, ((2*C.extra i+2 : ℕ) : ℝ) *
    conditional S (g i σ) z) ≤ _
  rw [← C.length,Nat.cast_sum,sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  simp_rw [mul_left_comm (given (L.word 0 z) y _) (((2*C.extra i+2 : ℕ) : ℝ))]
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (each i) (Nat.cast_nonneg _)

end Bank
end
end GeodesicConsensus.Reference
