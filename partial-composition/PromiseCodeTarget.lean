module

public import PromiseCodeBundle
public import PromiseCodeHints
public import WeightedBlock

@[expose] public section
noncomputable section
namespace PartialComposition.Unbounded.PromiseCode
open Finset Majority
open scoped Classical
namespace Inner

variable {m k H N D : ℕ} {η : ℝ}

abbrev Source (m k : ℕ) := Σ _ : Fin m, Fin k
abbrev Input (m k H N : ℕ) := Source m k ⊕ (Bool × Slot m H N)
abbrev Bank (m H N : ℕ) := Bool → Strip m H N

def outputs (x : Cube (Source m k)) : Cube (Fin m) :=
  fun i => Weighted.parityBit k (fun j => x ⟨i,j⟩)

def source (x : Cube (Input m k H N)) : Cube (Source m k) := fun i => x (.inl i)
def bank (x : Cube (Input m k H N)) : Bank m H N := fun b j => x (.inr (b,j))

def pack (x : Cube (Source m k)) (v : Bank m H N) : Cube (Input m k H N) :=
  Sum.elim x (fun p => v p.1 p.2)

def side (z : Cube (Fin m)) := decide (1 ≤ weight z)

def Accept (η : ℝ) (z : Cube (Fin m)) (v : Bank m H N) (b : Bool) :=
  1 ≤ sgn b * weight z ∧ |readout (v b)-mean z| ≤ η

def target (m k H N : ℕ) (η : ℝ) : Promise (Cube (Input m k H N)) := fun x =>
  let z := outputs (source x)
  if Accept η z (bank x) (side z) then some (side z) else none

lemma accept {z : Cube (Fin m)} {b : Bool} {v : Bank m H N}
    (acc : Accept η z v b) {x : Cube (Source m k)} (e : outputs x = z) :
    target m k H N η (pack x v) = some b := by
  have h : side z = b := by
    have a := acc.1
    cases b
    · simp [sgn] at a
      simp [side,show ¬1 ≤ weight z by linarith]
    simp [sgn] at a
    simp [side,a]
  change (if Accept η (outputs x) v (side (outputs x)) then some (side (outputs x)) else none) = _
  rw [e,h,ite_eq_left acc]

lemma out_deg (i : Fin m) : Deg (bit (I:=Input m k H N)) k
    (fun x => bit i (outputs (source x))) := by
  simp only [bit,outputs,Weighted.sgn_parityBit]
  simpa only [card_univ,Fintype.card_fin] using! Deg.prod (x:=bit (I:=Input m k H N)) univ
    (fun j : Fin k => bit (.inl ⟨i,j⟩)) (fun _ _ => Deg.var _)

def hints (hm : 0 < m) : Hints (target m k H N η) m k (m*k) η where
  score x := mean (outputs (source x))
  sign x := sgn (side (outputs (source x)))
  hint b x := readout (bank x b)
  score_deg := (Deg.sum univ (fun i x => bit i (outputs (source x)))
    (fun i _ => out_deg i)).div _
  sign_deg := by
    have hd := exactDegree (ordinary (Fin m)) (fun z => sgn (side z))
    rw [Fintype.card_fin] at hd
    exact hd.subst (fun x => outputs (source x)) (fun i => out_deg i)
  hint_deg b := by
    exact affine.subst (a:=1) (y:=bit (I:=Input m k H N)) (fun x => bank x b)
      (fun i => Deg.var (x:=bit (I:=Input m k H N)) (Sum.inr (b,i)))
  legal x b h := by
    unfold target at h
    dsimp only at h
    split at h
    · rename_i ok
      cases h
      refine ⟨rfl,mean_bound _ hm,?_,ok.2⟩
      have a := ok.1
      unfold weight at a
      unfold mean
      rw [← mul_div_assoc,div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < m)]
      linarith
    contradiction

theorem exact_upper (hm : 0 < m) : udeg (ordinary _) (target m k H N η) (1/3) ≤ m*k := by
  let G : Hints (target m k H N η) m k (m*k) η := hints hm
  apply udeg_le (p:=G.sign)
  exact ⟨G.sign_deg,fun x b h => by rw [(G.legal x b h).1]; norm_num⟩

end Inner

end PartialComposition.Unbounded.PromiseCode
