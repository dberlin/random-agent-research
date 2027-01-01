module

public import PromiseSharpComplete

@[expose] public section
noncomputable section
namespace PartialComposition.Sharp
open Finset Weighted ParityReset Unbounded ProductLaw
open scoped Classical
variable {I : Type} [Fintype I] {G M : ℕ}

/-- Restriction to two legal physical strings per copy realizes actual
parity, including on the total reset function. No loss constant. -/
lemma parity_restrict {f : Promise (Cube I)} (both : Nonconstant f) (M : ℕ) :
    M ≤ bdeg (total M f) := by
  choose x hx using both
  let lift := fun (z : Cube (Fin M)) (a : Fin M × I) => x (z a.1) a.2
  have exactOut (z : Cube (Fin M)) : total M f (lift z) = parity M z := by
    rw [total,valid f (rows (lift z)) z (fun j => hx (z j))]; rfl
  have literal (a : Fin M × I) : Deg (ordinary (Fin M)).coord 1 (fun z => bit a (lift z)) := by
    let v : Bool → ℝ := fun b => bit a.2 (x b)
    let A := (v true + v false)/2
    let B := (v true - v false)/2
    have e : (fun z => bit a (lift z)) = fun z => A + B*(ordinary (Fin M)).coord a.1 z := by
      funext z
      change v (z a.1) = A+B*sgn (z a.1)
      cases z a.1 <;> simp [A,B,sgn] <;> ring
    rw [e]
    exact (Deg.constant A).add ((Deg.var a.1).smul B)
  obtain ⟨p,d,u,l⟩ := optimal (ordinary _) (total M f)
  have hd := d.subst lift (y:=(ordinary (Fin M)).coord) (a:=1) literal
  rw [mul_one] at hd
  have le : bdeg (parity M) ≤ bdeg (total M f) := by
    refine minimum (p:=fun z => p (lift z)) ⟨hd,fun _ => u _,?_⟩
    intro z b hb
    exact l _ b ((exactOut z).trans hb)
  rwa [bdeg_parity] at le

private lemma other_bit {v b : Bool} (ne : v ≠ b) : v = !b := by
  cases v <;> cases b <;> simp_all

private lemma both_of_degree {f : Promise (Cube I)} (p : 0 < bdeg f) :
    Nonconstant f := by
  intro b
  by_contra none
  apply p.not_ge
  refine minimum (p:=fun _ => sgn (!b)) ⟨Deg.const _,fun _ => (abs_sgn _).le,?_⟩
  intro x v e
  have ne : v ≠ b := fun h => none ⟨x,h ▸ e⟩
  rw [other_bit ne,← sq,sgn_sq]; norm_num

lemma gate_both (a : Signs G (100*G)) : Nonconstant (gate a) :=
  both_of_degree (f:=gate a) (gate_pos a)

private lemma zero_mean {φ : Cube I → ℝ} {A : Finset I} {n : ℕ}
    (req : Suffix.Requires φ A n) (p : 0 < n) : (∑ z, φ z) = 0 := by
  by_contra ne
  have hit : (∑ z, φ z*walsh ∅ z) ≠ 0 := by simpa [walsh] using ne
  have bad := req ∅ hit
  rw [empty_inter,card_empty] at bad
  exact p.not_ge bad

private lemma aligned_both {f : Promise (Cube I)} {φ : Cube I → ℝ}
    (align : Suffix.Aligned f φ) (zero : (∑ z, φ z) = 0) : Nonconstant f := by
  intro b
  by_contra none
  have eq (z) : φ z * sgn (!b) = |φ z| := by
    by_cases e : φ z = 0
    · simp [e]
    obtain ⟨v,hv⟩ := align.legal z e
    have ne : v ≠ b := fun t => none ⟨z,t ▸ hv⟩
    exact align.correct z _ (hv.trans (congrArg some (other_bit ne)))
  have a : ∑ z, φ z * sgn (!b) = 1 := (sum_congr rfl (fun z _ => eq z)).trans align.mass
  rw [← sum_mul,zero,zero_mul] at a
  exact zero_ne_one a

lemma seed_both (E : Concrete G) (h : 0 < G) : Nonconstant E.seed :=
  aligned_both E.aligned (zero_mean (E.order ⟨0,h⟩) (Nat.succ_pos _))

lemma degree_min (E : Concrete G) (h : 0 < G) (M : ℕ) : M ≤ finalD E M := by
  have both : Nonconstant (packed E.seed (gate (G:=G) (q:=100*G))) := by
    intro b
    obtain ⟨a,hb⟩ := seed_both E h b
    choose x hx using fun i => gate_both i (a i)
    let flat (j : Sigma (bundle (G:=G) (q:=100*G))) := x j.1 j.2
    exact ⟨flat,(composition_done E.seed gate (unpack flat) a hx).trans hb⟩
  rw [finalD_eq]
  exact parity_restrict both M

lemma outer_polynomial (E : Concrete G) (h : 0 < G) :
    let M := copies G (100*G)
    Fintype.card (AllSigns G M) ≤ (finalD E M)^2 := by
  let M := copies G (100*G)
  have p : 1 ≤ n G (100*G) := n_pos
  have le : n G (100*G) ≤ M := le_self_pow₀ p (by decide : 4 ≠ 0)
  have cap := degree_min E h M
  change Fintype.card (Fin M × Signs G (100*G)) ≤ finalD E M ^ 2
  rw [Fintype.card_prod,Fintype.card_fin,sq]
  exact Nat.mul_le_mul cap (le.trans cap)

end PartialComposition.Sharp
