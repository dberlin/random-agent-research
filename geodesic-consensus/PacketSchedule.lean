module

public import PacketCredit
public import SettingSum

@[expose] public section
namespace GeodesicConsensus.Reference.Switch
open Finset Equiv Real
open scoped Classical
noncomputable section

variable {I B K : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
  {S : Word I} {F : Word K → Bool} {m : ℕ}

/-- One packet in the full cube. The current exterior may differ from the
original exterior. Its index type may depend on which buffer is active. -/
structure Leg (F : Word K → Bool) (S : Word I) (B : Type) [Fintype B] [DecidableEq B] where
  E : Type
  w : (I ⊕ B) ⊕ E ≃ K
  u : Word E
  v : Word E
  b : Word B
  a : ℕ
  H : ℕ
  j : ℕ
  size : Fintype.card B = 2*a
  width : 2 ≤ H
  room : 2*H ≤ a
  n : ℕ
  P : Packet S (physical (fun z => F (Sum.elim z v ∘ w.symm)) size width room j) n
  chain : P.Chain

namespace Leg
variable (L : Leg F S B)

def start (s : Word I) := Packet.assemble L.w L.u L.b s

def enter (σ : Perm I) := Packet.assemble L.w L.v L.b (L.P.first ∘ σ)

def leave (σ : Perm I) := Packet.assemble L.w L.v (antipode L.b) (L.P.last ∘ σ)

def menu := physical (fun z => F (Sum.elim z L.v ∘ L.w.symm)) L.size L.width L.room L.j

def price (s : Word I) := ∑ k ∈ range (L.n+1), conditional S ((L.P.turn k).settingPrice L.menu) s

lemma nonneg (s : Word I) : 0 ≤ L.price s := by
  refine sum_nonneg fun k _ => sum_nonneg fun σ _ => mul_nonneg ?_ ((L.P.turn k).price_nonneg L.menu σ)
  unfold given; split <;> positivity

end Leg

/-- The boundary state remembers only the permutation, not a previous tag. -/
structure Schedule (F : Word K → Bool) (S : Word I) (B : Type) [Fintype B] [DecidableEq B]
    (m : ℕ) where
  leg : Fin m → Leg F S B
  origin : Word I → Word K
  boundary : Fin (m+1) → Perm I → Word K
  same : ∀ i, (leg i).start = origin
  enter : ∀ i, (leg i).enter = boundary i.castSucc
  leave : ∀ i, (leg i).leave = boundary i.succ

namespace Schedule
variable (R : Schedule F S B m)

def length := ∑ i, ((R.leg i).n+2 : ℕ)

def launches (s : Word I) := ∑ i, (((R.leg i).n+2 : ℕ) : ℝ) * conditional S (R.leg i).P.launch s

def internalCost (s : Word I) := ∑ i, (R.leg i).price s

/-- Charge null launches by the actual lengths, mismatches by the maximum.
No independence, or even agreement of alphabets across packets, is needed. -/
theorem bill [Fintype K] [DecidableEq K] (s : Word I) (weight : ones s = ones S) (b : ℕ)
    (cap : ∀ i, (R.leg i).n+2 ≤ 2*b) :
    (R.length : ℝ) ≤ W F (R.origin s) + R.launches s + 2*b*R.internalCost s := by
  let score := fun j => conditional S (fun σ => (Segment.credit F (R.origin s) (R.boundary j σ) : ℝ)) s
  have step (i : Fin m) :
      score i.castSucc + (((R.leg i).n+2 : ℕ) : ℝ) ≤
      (((R.leg i).n+2 : ℕ) : ℝ) * conditional S (R.leg i).P.launch s +
        2*b*(R.leg i).price s + score i.succ := by
    let L := R.leg i
    have paid := Packet.credit_transfer F L.w L.u L.v L.b s weight L.P L.chain
    change conditional S (fun σ => (Segment.credit F (L.start s) (L.enter σ) : ℝ)) s + _ ≤
      _ * (conditional S L.P.launch s + L.price s) +
      conditional S (fun σ => (Segment.credit F (L.start s) (L.leave σ) : ℝ)) s at paid
    unfold L at paid
    rw [R.same i,R.enter i,R.leave i,mul_add] at paid
    exact paid.trans (add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (by exact_mod_cast cap i) (L.nonneg s))) le_rfl)
  have total := sum_le_sum (s := univ) (fun i _ => step i)
  simp only [sum_add_distrib,← mul_sum] at total
  have ends : (∑ i : Fin m, score i.castSucc) + score (Fin.last m) = score 0 + ∑ i : Fin m, score i.succ :=
    (Fin.sum_univ_castSucc score).symm.trans (Fin.sum_univ_succ score)
  have initial : 0 ≤ score 0 := by
    refine sum_nonneg fun σ _ => mul_nonneg ?_ (Nat.cast_nonneg _)
    unfold given; split <;> positivity
  have final : score (Fin.last m) ≤ W F (R.origin s) := by
    obtain ⟨τ,hτ⟩ := permuted_word weight.symm
    have unit : ∑ σ, given S s σ = 1 := by rw [← hτ]; exact given_mass S τ
    calc
      _ ≤ ∑ σ, given S s σ * (W F (R.origin s) : ℝ) := by
        refine sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Segment.credit_le ..)) ?_
        unfold given; split <;> positivity
      _ = _ := by rw [← sum_mul,unit,one_mul]
  rw [length,Nat.cast_sum,launches,internalCost]
  linarith only [total,ends,initial,final]

/-- Sum the turn estimates over the dependent family of all internal turns. -/
theorem moment {p : ℝ} (hp : 1 ≤ p) :
    (layerMean (ones S) (fun s => R.internalCost s ^ p)) ^ (1/p) ≤
      ∑ i, ∑ k ∈ range ((R.leg i).n+1),
        (2*√(R.leg i).H + 2*√p) / ((R.leg i).P.turn k).scale := by
  let J := Σ i : Fin m, Fin ((R.leg i).n+1)
  let t : J → Switch S := fun z => (R.leg z.1).P.turn z.2.val
  let D : ∀ z : J, Menu I (Fin (R.leg z.1).H × Word B) := fun z => (R.leg z.1).menu
  have h := setting_sum (A := fun z : J => Fin (R.leg z.1).H × Word B) univ t D hp
  simp only [J,Fintype.sum_sigma,t,D] at h
  simp only [internalCost,Leg.price,Finset.sum_range]
  exact h

end Schedule
end
end GeodesicConsensus.Reference.Switch
