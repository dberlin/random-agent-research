module

public import CloneHeaders
public import LookupBudget
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section
noncomputable section
namespace Multi.Clone
open Finset Classical Lookup Filter
variable {n : ℕ} {E : Finset (Finset (Fin n))}

private lemma numeric {n e a d r w : ℕ} (hn : 2 ≤ n) (he : e ≤ 2*n) (ha : a ≤ 512*n^2)
    (hd : d ≤ 384*r) (hr : 1 ≤ r) (hw : w ≤ 12*r) :
    5 + e*(2*w+2*(2+n*(d+2*r+6))+6) + a*(2*w+4*r+d+12) ≤ 220000*r*n^2 := by
  have h₀ : r ≤ n*r := Nat.le_mul_of_pos_left _ (by omega)
  have h₁ := Nat.mul_le_mul_left n (show d+2*r+6 ≤ 392*r by omega)
  rw [← mul_assoc,mul_comm n 392,mul_assoc] at h₁
  have h₂ : 2*w+2*(2+n*(d+2*r+6))+6 ≤ 820*(n*r) := by omega
  have h₃ : 2*w+4*r+d+12 ≤ 424*r := by omega
  have h₄ : 1 ≤ r*n^2 := Nat.mul_pos hr (by positivity)
  calc
    _ ≤ 5*(r*n^2)+(2*n)*(820*(n*r))+(512*n^2)*(424*r) :=
      Nat.add_le_add (Nat.add_le_add (by omega) (Nat.mul_le_mul he h₂)) (Nat.mul_le_mul ha h₃)
    _ = 218733*(r*n^2) := by ring
    _ ≤ 220000*(r*n^2) := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by ring

lemma widths (hn : 2 ≤ n) (size : E.card ≤ 2*n) :
    Fintype.card (CodeBit (n^2)) ≤ 384*Nat.clog 2 n ∧
    Fintype.card (Header E) ≤ 12*Nat.clog 2 n := by
  have hr : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by decide) hn
  have h₂ : 2 ≤ n^2 := by nlinarith
  have bound : n^2 ≤ 2^(2*Nat.clog 2 n) := by
    rw [Nat.mul_comm 2, pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _
  constructor
  · have hl := (Nat.log_le_clog 2 (n^2)).trans (Nat.clog_le_of_le_pow bound)
    simp only [CodeBit,Fintype.card_prod,Fintype.card_fin]
    omega
  · simp only [Header,Addr,Fintype.card_fin]
    apply Nat.clog_le_of_le_pow
    calc
      _ ≤ 1024*n^2 := by have := (aux_spec h₂).2; nlinarith
      _ ≤ 2^10 * 2^(2*Nat.clog 2 n) := Nat.mul_le_mul_left 1024 bound
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)

private lemma priced {D K B H C V : Type} [Fintype D] [Fintype K] [Fintype B]
    [Fintype H] [Fintype C] (G : Edges V K) (S : V × B → Finset D) (A : Finset (Finset D))
    (id : K → Finset H) (auxId : Finset D → Finset H) (tag : B → Finset C)
    (hn : 2 ≤ n) (he : Fintype.card K ≤ 2*n) (ha : A.card ≤ 512*n^2)
    (hd : Fintype.card D ≤ 384*Nat.clog 2 n) (hw : Fintype.card H ≤ 12*Nat.clog 2 n)
    (hb : Fintype.card B = n) (hc : Fintype.card C = Nat.clog 2 n) :
    Fits {selected G S A id auxId tag} (220000*Nat.clog 2 n*n^2) := by
  obtain ⟨l,hl,len,read⟩ := selector G S A id auxId tag
  rw [hb,hc] at len
  refine ⟨l,hl,len.trans (numeric hn he ha hd (Nat.clog_pos (by decide) hn) hw),?_⟩
  intro f hf
  rw [mem_singleton.mp hf]
  exact read

lemma scalar_size (hn : 2 ≤ n) (size : E.card ≤ 2*n) (G : Edges (Fin n) E) :
    Fits {scalar G} (220000*Nat.clog 2 n*n^2) := by
  obtain ⟨d,w⟩ := widths hn size
  exact priced G (cloneLabels n) (aux (n^2)) edgeName (auxName E) (binaryTag n) hn
    (by rwa [Fintype.card_coe]) (aux_spec (by nlinarith : 2 ≤ n^2)).2 d w
    (Fintype.card_fin _) (Fintype.card_fin _)

/-- One guard, the original data bits, and the three shortest fields.
    The bound counts all rows, not just the valid addresses. -/
lemma polynomial_table (hn : 2 ≤ n) (size : E.card ≤ 2*n) :
    2^(1 + Fintype.card (Payload E)) ≤ ((2*n)^210)^2 := by
  have hr : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by decide) hn
  have h₂ : 2^(Nat.clog 2 n) ≤ 2*n := by
    have h := Nat.mul_le_mul_right 2 (Nat.pow_pred_clog_lt_self 2 hn).le
    rwa [← Nat.pow_succ,Nat.succ_pred_eq_of_pos hr,mul_comm n] at h
  obtain ⟨d,w⟩ := widths hn size
  have width : 1+Fintype.card (Payload E) ≤ Nat.clog 2 n * 210 * 2 := by
    simp only [Payload,Pins,Fintype.card_sum,show Fintype.card (Addr n) = Nat.clog 2 n from Fintype.card_fin _]
    omega
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) width).trans (by
    rw [pow_mul,pow_mul]; exact Nat.pow_le_pow_left (Nat.pow_le_pow_left h₂ _) _)

lemma eventually_small (z : ℕ) : ∀ᶠ n : ℕ in atTop, z * Nat.clog 2 n * n^2 ≤ n^3 := by
  filter_upwards [eventually_gt_atTop (2^(2*z+4))] with n h
  rw [pow_succ' n 2]
  exact Nat.mul_le_mul_right _ (clog_small z h)

end Multi.Clone
