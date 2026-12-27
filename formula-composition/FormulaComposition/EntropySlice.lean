module

public import FormulaComposition.EntropyWindow
public import FormulaComposition.EntropyCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace FormulaComposition.Entropy
open Finset Real Filter FormulaComposition.Count Blocks
open scoped Classical
noncomputable section

variable {u : ℕ}

theorem conditional_impossible (s : Finset (Source u)) (i : Fin 3) (g : Bool)
    (z : Row (Bits u)) (hs : (fiber s (key i) z).Nonempty)
    (h : ∀ R ∈ s, Middle i g R) (hl : Large (Bits u)) (he : log (alpha 3 u) ≤ 1/10^14 * info u)
    (hh : (2-1/10^11)*info u + log 1024 ≤ log (fiber s (key i) z).card)
    (hn : ((room i z).card : ℝ) ≤ exp ((1+1/10^10) * info u)) : False := by
  let q := fiber s (key i) z
  let b := xor g (z (fun _ => false))
  have hi := window_inj s i z b
  unfold Middle at h
  choose! C A B hc ha hb hA hB hp using h
  have hq : q ⊆ s := fun _ ht => (mem_fiber.mp ht).1
  have hz (R) (hr : R ∈ q) : R i = z := (mem_fiber.mp hr).2
  have hma (R) (hr : R ∈ q) : A R ∈ (room i z).image Prod.fst := by
    rw [← hz R hr]; exact room_mem (ha _ (hq hr)) (hA _ (hq hr))
  have hmb (R) (hr : R ∈ q) : B R ∈ (room i z).image Prod.fst := by
    rw [← hz R hr]; exact room_mem (hb _ (hq hr)) (hB _ (hq hr))
  refine branch_count hl hs hi hh ?_ (small_image q C (mask (window i) g) he (fun R hr => hc R (hq hr)))
    (room_small i z q A (data (window i) g) hn hma) (room_small i z q B (data (window i) g) hn hmb)
  intro R hr
  have heq : parityRow b (R (order3 i 0)) =
      parityRow g (parityRow (R i (fun _ => false)) (R (order3 i 0))) := by
    rw [hz _ hr]
    funext x; unfold parityRow b; cases g <;> cases z (fun _ => false) <;> simp
  rw [heq]
  apply invert_plot
  have he' : (fun x y => Count.bind force (C R) (Count.bind (test g) (A R) (B R)) (window i x y) false ≠
      xor (parityRow (R i (fun _ => false)) (R (order3 i 0)) x) (R (order3 i 1) y)) =
      (fun _ _ => False) := by
    funext x y; rw [hp _ (hq hr),window_xor]; simp
  rw [he']; simp [avg,prob,expUnif]

theorem middle_rare : ∀ᶠ u : ℕ in atTop,
    prob (fun R : Source u => ∃ p : Fin 3 × Bool, Middle p.1 p.2 R) ≤ exp (-(1/10^14) * info u) := by
  filter_upwards [large_eventually,log_alpha_small 3 (by norm_num : (0:ℝ) < 1/10^14),
    tickets_eventually,info_large (log (Fintype.card (Fin 3 × Bool))) (by norm_num : (0:ℝ) < 1/10^14),
    info_large (log 1024) (by norm_num : (0:ℝ) < 1/10^12),info_large (log 2) (by norm_num : (0:ℝ) < 1/10^13)]
    with u hl he ht h1 h2 h3
  rw [prob_card]; by_contra! hn
  obtain ⟨hs,hsz⟩ := prob_log hn
  obtain ⟨s,⟨i,g⟩,_,_,hp,hh⟩ := pigeon hs (fun p : Fin 3 × Bool => Middle p.1 p.2) (fun _ h => (mem_filter.mp h).2)
  norm_num only [Nat.cast_ofNat] at hsz
  obtain ⟨z,hz,hz',hm⟩ := select_fiber s i (by linarith [info_pos u]) ht h3
  exact conditional_impossible s i g z hz hp hl he (by linarith [info_pos u]) hm

end
end FormulaComposition.Entropy

#print axioms FormulaComposition.Entropy.middle_rare
