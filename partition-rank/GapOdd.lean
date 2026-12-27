module

public import GapSigns
public import GapNumbers

@[expose] public section
noncomputable section
namespace PureWords.Gap
open Classical Finset

private theorem sign_sum {k h : ℕ} (hk : k = 2*h+1) :
    2 * ∑ S ∈ (univ : Finset (Fin k)).powerset.erase ∅,
      (16:ℝ)^S.card * (32^h * 16^(univ \ S).card) ≤ 2^23 * 182^k := by
  let U := (univ : Finset (Fin k)).powerset
  have per (S : Finset (Fin k)) : (16:ℝ)^S.card * (32^h * 16^(univ \ S).card) =
      32^h * 16^k := by
    rw [mul_left_comm,← pow_add,card_sdiff_of_subset (subset_univ _),
      card_univ,Nat.add_sub_of_le (card_le_univ S),Fintype.card_fin]
  simp only [per,sum_const,nsmul_eq_mul]
  have le : ((U.erase ∅).card:ℝ) ≤ 2^k := by
    have := card_le_card (erase_subset ∅ U)
    exact_mod_cast this.trans (by simp [U])
  refine (show _ ≤ 2 * (2^k * ((32:ℝ)^h * 16^k)) by gcongr).trans ?_
  subst k
  rw [pow_succ (2:ℝ),pow_mul,pow_succ (16:ℝ),pow_mul,pow_succ (182:ℝ),pow_mul]
  calc
    _ = (2^2*32*16^2:ℝ)^h * (2*2*16) := by simp only [mul_pow]; ring
    _ ≤ ((182:ℝ)^2)^h * (2^23*182) := by gcongr <;> norm_num
    _ = _ := by ring

private theorem odd_case (F : Type*) [Field F] (nz : (2:F) ≠ 0)
    (ψ : AddChar (ZMod 2) F) (hp : ψ.IsPrimitive) (k h m : ℕ) (hk : k = 2*h+1) (hh : 0 < h) :
    Raw F (m * ((2:ℕ):ℝ)^(k*256) * (2^23*((182:ℕ):ℝ)^k) * 8)
      (m * ((2:ℕ):ℝ)^(k*256) * ((256:ℕ):ℝ)^k / 4) := by
  have card : Fintype.card Letter = 256 := by norm_num [Letter,Letters,Half,ZMod.card]
  have bad : (k:ZMod 2) ≠ 0 := by
    rw [hk,Nat.cast_add,Nat.cast_mul,show ((2:ℕ):ZMod 2) = 0 by decide,zero_mul,zero_add,Nat.cast_one]
    exact one_ne_zero
  have price : 0 ≤ 2^23*(182:ℝ)^k := by positivity
  have cuts (P Q : Set (Words k Letter)) (hd : Disjoint P Q) :=
    hybrid (parity F k h) (fun s => (s:ZMod 2) = 0) (fun L => (32:ℝ)^h * 16^L)
      (sign_cut nz hk) P Q hd
  have rank := parity_rank (K := F) (G := Letter) (by omega) hk
  have bd := build (by omega) (G := Letter) (by omega) ψ hp (by simpa using nz)
    (Module.Basis.singleton (Fin 1) F) le_rfl (by decide) 0 bad (parity F k h)
    (parity_diag nz hk) rank price (fun P Q hd => by
      obtain ⟨g,hg,heq⟩ := cuts P Q hd
      have hc : Fintype.card (Half 2 4) = 16 := by norm_num [Half,ZMod.card]
      rw [hc,Nat.cast_ofNat] at hg
      exact ⟨g,hg.mono (sign_sum hk),fun i hi j hj => by rw [heq i hi j hj]; rfl⟩) m
  rw [card] at bd
  simpa only [Nat.cast_ofNat] using bd

theorem odd (F : Type*) [Field F] (nz : (2:F) ≠ 0) (r : ℕ) (hr : 2^20000000 ≤ r) : Result F r := by
  have root := negative_root nz
  refine round (F := F) (d := 182) (p := 2) (n := 256) (by decide)
    (by
      push_cast
      exact (show (2:ℝ) ≤ 182 by norm_num).trans
        (le_mul_of_one_le_left (by norm_num) (one_le_pow₀ (by norm_num))))
    (by
      push_cast
      calc
        (2:ℝ)^256 * 182 ≤ 2^256 * 2^8 := by gcongr; norm_num
        _ ≤ 2^1180 := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by decide))
    (by norm_num) ?_ r hr
  clear hr r
  intro a m _
  refine odd_case F nz _ (AddChar.zmodChar_primitive_of_primitive_root 2 root) (idx a) (2^(a+13)-1) m ?_ ?_
  · unfold idx
    rw [show a+14 = a+13+1 by omega,pow_succ]
    have : 0 < (2:ℕ)^(a+13) := by positivity
    omega
  · have : 1 < (2:ℕ)^(a+13) := one_lt_pow₀ (by decide) (by omega)
    omega

end PureWords.Gap
end
