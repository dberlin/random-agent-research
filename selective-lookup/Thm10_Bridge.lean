module

public import ExactFeedback
public import Theorem9Statement
public import Thm6S_Coord

/-! Equivalence of the public skeleton at probe budget zero and the binary
communication tree. Both costs are preserved, including on unused branches. -/

@[expose] public section
namespace SelectiveLookup.ReadPrice
open Thm6S
noncomputable section

namespace NoProbe
variable {E G P : Type}

private def emitted : EncProc → Bool
  | .send a _ => a
  | _ => false

private def answerBit : DecProc P → Bool
  | .send a _ | .out a => a
  | _ => false

private def encChild (a : Bool) : EncProc → EncProc
  | .send _ k => k
  | .recv k => k a
  | .halt => .halt

private def decChild (a : Bool) : DecProc P → DecProc P
  | .send _ k => k
  | .recv k => k a
  | d => d

/-- Correctness is only needed on pairs following the current skeleton.
A sender who chose the other branch need not even have a process there. -/
theorem join (T : PubTree) (e : E → EncProc) (d : G → DecProc P) :
    ∃ p : Proto E G, p.fwd = T.fwdCost ∧ p.fb = T.bwdCost ∧
      ∀ x g, EncFollows T (e x) → DecFollows T (d g) → (d g).probeDepth ≤ 0 →
        ∀ v, p.run x g = toZ (runProto v (d g) (e x)) := by
  induction T generalizing e d with
  | halt =>
    refine ⟨.leaf (fun g => toZ (answerBit (d g))),rfl,rfl,?_⟩
    intro x g _ hd hp v
    rw [Proto.run]
    generalize d g = D at hd hp ⊢
    cases hd with
    | out => rfl
    | probe => simp [DecProc.probeDepth] at hp
  | fwd f ih =>
    obtain ⟨l,hl,kl,el⟩ := ih false (encChild false ∘ e) (decChild false ∘ d)
    obtain ⟨r,hr,kr,er⟩ := ih true (encChild true ∘ e) (decChild true ∘ d)
    refine ⟨.enc (emitted ∘ e) l r,by simp only [Proto.fwd,PubTree.fwdCost,hl,hr],
      by simp only [Proto.fb,PubTree.bwdCost,kl,kr],?_⟩
    intro x g he hd hp v
    specialize el x g
    specialize er x g
    simp only [Function.comp_apply] at el er
    rw [Proto.run,Function.comp_apply]
    generalize e x = A at he el er ⊢
    generalize d g = D at hd hp el er ⊢
    cases hd with
    | probe => simp [DecProc.probeDepth] at hp
    | recv h =>
      rw [DecProc.probeDepth, max_le_iff] at hp
      cases he with
      | @send _ a _ ha =>
        cases a
        · exact el ha (h false) hp.1 v
        · exact er ha (h true) hp.2 v
  | bwd f ih =>
    obtain ⟨l,hl,kl,el⟩ := ih false (encChild false ∘ e) (decChild false ∘ d)
    obtain ⟨r,hr,kr,er⟩ := ih true (encChild true ∘ e) (decChild true ∘ d)
    refine ⟨.dec (answerBit ∘ d) l r,by simp only [Proto.fwd,PubTree.fwdCost,hl,hr],
      by simp only [Proto.fb,PubTree.bwdCost,kl,kr],?_⟩
    intro x g he hd hp v
    specialize el x g
    specialize er x g
    simp only [Function.comp_apply] at el er
    rw [Proto.run,Function.comp_apply]
    generalize e x = A at he el er ⊢
    generalize d g = D at hd hp el er ⊢
    cases he with
    | recv h =>
      cases hd with
      | probe => simp [DecProc.probeDepth] at hp
      | @send _ a _ ha =>
        cases a
        · exact el (h false) ha hp v
        · exact er (h true) ha hp v

private def bit (z : ZMod 2) : Bool := decide (z = 1)

private theorem bit_val (z : ZMod 2) : toZ (bit z) = z := by
  rcases zmod2_cases z with rfl | rfl <;> decide

theorem separate (p : Proto E G) (P : Type) :
    ∃ (T : PubTree) (e : E → EncProc) (d : G → DecProc P),
      T.fwdCost = p.fwd ∧ T.bwdCost = p.fb ∧ (∀ x, EncFollows T (e x)) ∧
      (∀ g, DecFollows T (d g)) ∧ (∀ g, (d g).probeDepth ≤ 0) ∧
      ∀ x g v, toZ (runProto v (d g) (e x)) = p.run x g := by
  induction p with
  | leaf out =>
    exact ⟨.halt,fun _ => .halt,fun g => .out (bit (out g)),rfl,rfl,
      fun _ => .halt,fun _ => .out,fun _ => le_rfl,fun _ g _ => bit_val (out g)⟩
  | enc f _ _ il ir =>
    obtain ⟨L,a,b,hl,kl,al,bl,pl,el⟩ := il
    obtain ⟨R,c,d,hr,kr,ar,br,pr,er⟩ := ir
    refine ⟨.fwd (fun u => if u then R else L),
      fun x => .send (f x) (if f x then c x else a x),
      fun g => .recv (fun u => if u then d g else b g),
      by simp [PubTree.fwdCost,Proto.fwd,hl,hr],by simp [PubTree.bwdCost,Proto.fb,kl,kr],
      ?_,?_,?_,?_⟩
    · intro x; apply EncFollows.send; cases f x
      · exact al x
      · exact ar x
    · intro g; apply DecFollows.recv; intro u; cases u
      · exact bl g
      · exact br g
    · intro g; exact max_le (pl g) (pr g)
    · intro x g v
      dsimp only
      rw [Proto.run]
      cases f x
      · exact el x g v
      · exact er x g v
  | dec f _ _ il ir =>
    obtain ⟨L,a,b,hl,kl,al,bl,pl,el⟩ := il
    obtain ⟨R,c,d,hr,kr,ar,br,pr,er⟩ := ir
    refine ⟨.bwd (fun u => if u then R else L),
      fun x => .recv (fun u => if u then c x else a x),
      fun g => .send (f g) (if f g then d g else b g),
      by simp [PubTree.fwdCost,Proto.fwd,hl,hr],by simp [PubTree.bwdCost,Proto.fb,kl,kr],
      ?_,?_,?_,?_⟩
    · intro x; apply EncFollows.recv; intro u; cases u
      · exact al x
      · exact ar x
    · intro g; apply DecFollows.send; cases f g
      · exact bl g
      · exact br g
    · intro g
      dsimp only
      cases f g
      · exact pl g
      · exact pr g
    · intro x g v
      dsimp only
      rw [Proto.run]
      cases f g
      · exact el x g v
      · exact er x g v

variable {b B : ℕ}

private theorem target (g : Table b) (x : Tuple b B) (u : Bool) :
    tableSign u = lookupSign g x ↔ toZ u = oddVec x ⬝ᵥ (toZ ∘ g) := by
  rw [tableSign_eq,lookupSign,← sum_lookup_eq]
  simp only [tableSign_eq,Function.comp_apply]
  rw [← sgn_sum]
  generalize (∑ i, toZ (g (x i))) = z
  rcases zmod2_cases z with rfl | rfl <;> cases u <;> norm_num [Thm6S.toZ, Thm6S.sgn]

theorem feasible (b B r q : ℕ) :
    (∃ T e d, Legal9 b B 0 r q T e d ∧ Exact9 e d) ↔
      Feasible (oddVec : Tuple b B → Vec (Word b)) r q := by
  constructor
  · rintro ⟨T,e,d,⟨hf,hb,he,hd,hp⟩,ha⟩
    obtain ⟨p,h,k,hp'⟩ := join T e (fun g : Vec (Word b) => d (bit ∘ g))
    refine ⟨p,h.trans_le hf,k.trans_le hb,?_⟩
    intro x g
    have ht := (target _ _ _).mp (ha (bit ∘ g) x)
    rw [show toZ ∘ (bit ∘ g) = g by funext i; exact bit_val (g i)] at ht
    exact (hp' x g (he x) (hd _) (hp _) (bits x)).trans ht
  · rintro ⟨p,h,k,ha⟩
    obtain ⟨T,e,d,hf,hb,he,hd,hp,hr⟩ := separate p (Pos b B)
    refine ⟨T,e,fun g => d (toZ ∘ g),⟨hf.trans_le h,hb.trans_le k,he,
      fun g => hd _,fun g => hp _⟩,?_⟩
    intro g x
    exact (target _ _ _).mpr ((hr x _ _).trans (ha x _))

end NoProbe

/-- The exact forward price in Theorem 9 specializes to the optimum in
Theorem 10, including degenerate empty address tuples and zero-width words. -/
theorem exactFwd_zero_probes (b B q : ℕ) :
    exactFwd b B 0 q = exactForward (oddVec : Tuple b B → Vec (Word b)) q := by
  unfold exactFwd exactForward
  congr 1
  ext r
  exact NoProbe.feasible b B r q

end
end SelectiveLookup.ReadPrice

#print axioms SelectiveLookup.ReadPrice.exactFwd_zero_probes
