module

public import GapPrices
public import GapLetters
public import GapNumbers

@[expose] public section
noncomputable section
namespace PureWords.Gap
open Classical Finset

variable {F K : Type*} [Field F] [Field K] {D : Type} [Fintype D] [DecidableEq D]
    {a h k : ℕ}

private theorem layer_vanish (hz : (2:K) = 0) (hq : h+1 = 2^a) (L : Finset D)
    (lo : h ≤ L.card) (hi : L.card ≤ 2*h) : Vanish (L.card-h)
      (fun s => if s ∈ L.powersetCard (L.card-h) then (1:K) else 0) := by
  intro s hs
  unfold moment
  rw [← sum_filter]
  rw [← sum_filter,filter_filter,sum_const,nsmul_eq_mul,mul_one]
  have eq : (univ.filter fun t => s ⊆ t ∧ t ∈ L.powersetCard (L.card-h)) =
      (L.powersetCard (L.card-h)).filter (s ⊆ ·) := by ext; simp [and_comm]
  rw [eq]
  by_cases hsub : s ⊆ L
  · rw [card_filter_powersetCard_subset s L _ hsub hs.le,
      show L.card-h-s.card = L.card-s.card-h by omega,Nat.choose_symm (show h ≤ L.card-s.card by omega),
      choose_layer hz hq _ (by omega),ite_eq_right (by omega)]
  · have e : (L.powersetCard (L.card-h)).filter (s ⊆ ·) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro t ht
      obtain ⟨ht,st⟩ := mem_filter.mp ht
      exact hsub (st.trans (mem_powersetCard.mp ht).1)
    rw [e,card_empty,Nat.cast_zero]

private theorem local_binary (ψ : AddChar (ZMod 3) K) (hp : ψ.IsPrimitive) (hz : (2:K) = 0)
    (hq : h+1 = 2^a) (L : Finset D) (hi : L.card ≤ 2*h) :
    Rect (fun i j : D → Letters 3 3 => ((agree L i j).card : ZMod 3) = h)
      (fun i j => ((agree L i j).card.choose h : K)) (layerPrice h L.card) := by
  let u := letter (D := D) (p := 3) (d := 3)
  have sub (i j : D → Letters 3 3) : (agree L i j).card ≤ L.card := card_filter_le ..
  by_cases lo : h ≤ L.card
  · let w (s : Finset D) := if s ∈ L.powersetCard (L.card-h) then (1:K) else 0
    have l : Layer L (L.card-h) w := by
      intro s hs; by_contra ne; exact hs (ite_eq_right (mt mem_powersetCard.mp ne))
    have hn : Fintype.card (Tri (Digits 3)) = 729 := by simp [Tri,Digits,ZMod.card]
    have hc := layer_cost u ψ hp hz hn L (layer_vanish hz hq L lo hi) l
    have hits (i j : D → Letters 3 3) : totalHits u L i j = ((agree L i j).card:ZMod 3) := by
      rw [total_hits]
      have cnt : (agree L i j).card + (misses u L i j).card = L.card := by
        simp only [misses,u,ne_eq,letter_eq,agree]; exact card_filter_add_card_filter_not _
      rw [← cnt,Nat.cast_add,add_sub_cancel_right]
    have count (i j : D → Letters 3 3) : (agree L i j).card + (misses u L i j).card = L.card := by
      simp only [misses,u,ne_eq,letter_eq,agree]; exact card_filter_add_card_filter_not _
    rw [Nat.choose_symm lo] at hc
    refine (hc.weaken ?_).cong ?_
    · intro i j e; rwa [hits,Nat.cast_sub lo,sub_sub_cancel] at e
    · intro i j
      rw [choose_layer hz hq _ ((sub i j).trans hi)]
      have := count i j
      apply if_congr _ rfl rfl
      rw [mem_powersetCard]
      exact ⟨fun e => by omega,fun _ => ⟨filter_subset _ _,by omega⟩⟩
  · refine (Rect.zero (by unfold layerPrice; positivity)).cong ?_
    intro i j; rw [Nat.choose_eq_zero_of_lt (lt_of_le_of_lt (sub i j) (not_le.mp lo)),Nat.cast_zero]

/-- All nonempty hybrid terms are supported at h modulo three, including in
fields with no primitive cubic root. -/
theorem binary (F : Type*) [Field F] (hz : (2:F) = 0) (r : ℕ) (hr : 2^20000000 ≤ r) : Result F r := by
  have nz : (3:F) ≠ 0 := by rw [show (3:F) = 2+1 by norm_num,hz,zero_add]; exact one_ne_zero
  obtain ⟨K,_,_,ψ,hp,hn,e,he,le,⟨b⟩⟩ := phases F Nat.prime_three (by decide) (by simpa using nz)
  have hz' : (2:K) = 0 := by simpa only [map_ofNat,map_zero] using congrArg (algebraMap F K) hz
  refine round (F := F) (d := 573) (p := 3) (n := 729) (by decide)
    (by
      push_cast
      exact (show (2:ℝ) ≤ 573 by norm_num).trans
        (le_mul_of_one_le_left (by norm_num) (one_le_pow₀ (by norm_num))))
    (by
      push_cast
      calc
        (3:ℝ)^729 * 573 ≤ (3^5)^146 * 2^12 := by
          rw [← pow_mul]
          exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (by decide)) (by norm_num)
            (by norm_num) (by positivity)
        _ ≤ ((2:ℝ)^8)^146 * 2^12 := by gcongr; norm_num
        _ = 2^1180 := by rw [← pow_mul,← pow_add])
    (by norm_num) ?_ r hr
  intro a m _
  let k := idx a
  let h := 2^(a+13)-1
  have hq : h+1 = 2^(a+13) := by
    unfold h
    have : 0 < (2:ℕ)^(a+13) := by positivity
    omega
  have hk : k = 2*h+1 := by
    unfold k idx
    rw [show a+14 = a+13+1 by omega,pow_succ]; omega
  have card : Fintype.card (Letters 3 3) = 729 := by simp [Letters,Half,ZMod.card]
  have bad : (k:ZMod 3) ≠ (h:ZMod 3) := by
    rw [show k = h+2^(a+13) by omega,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]
    exact fun eq => (pow_ne_zero (a+13) (show (2:ZMod 3) ≠ 0 by decide)) (add_left_cancel (eq.trans (add_zero _).symm))
  have price : 0 ≤ 2^23*(573:ℝ)^k := by positivity
  have cuts (P Q : Set (Words k (Letters 3 3))) (hd : Disjoint P Q) :=
    hybrid (fun s => (s.choose h : K)) (fun s => (s:ZMod 3) = h) (layerPrice h)
      (fun L ne => local_binary ψ hp hz' hq L (by
        have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ L,ne⟩)
        rw [card_univ,Fintype.card_fin] at lt; omega)) P Q hd
  have rank := choose_rank (F := F) (G := Letters 3 3) (by omega) hk
  have bd := build (by omega) (G := Letters 3 3) (by omega) ψ hp hn b he le (h:ZMod 3) bad
    (fun s => (s.choose h : F)) (by rw [hk,choose_diagonal hz hq]; exact one_ne_zero) rank price
    (fun P Q hd => by
      obtain ⟨g,hg,heq⟩ := cuts P Q hd
      have small := sum_layer hk
      have hc : Fintype.card (Half 3 3) = 27 := by simp [Half,ZMod.card]
      rw [hc,Nat.cast_ofNat] at hg
      exact ⟨g,hg.mono small,fun i hi j hj => by rw [heq i hi j hj,map_natCast]⟩) m
  rw [card,Nat.cast_ofNat] at bd
  exact bd

end PureWords.Gap
end
