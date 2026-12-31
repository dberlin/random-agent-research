module

public import WorstProfile

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.Worst
open Finset
open scoped Classical
variable {N : ℕ} {X : Board N} {l : List ℕ}
variable {P : Group N → Moves} {w : Group N → ℝ} {t : ℕ} {enabled : Bool} {C : ℝ}

private lemma tight (r : Room N l) (hc : 0 < C) (nw : ∀ j, 0 ≤ w j)
    (low : ∑ j, w j < factor X enabled l*C) (sub : line X {targetIndex r} ⊆ heavy C w) :
    enabled = true ∧ 2 ≤ (t::l).length ∧ (heavy C w).card = amount X l ∧
      (∀ j ∈ heavy C w, w j < 26/25*C) ∧ (∀ j ∉ heavy C w, w j < C/10) := by
  have lo : amount X l ≤ (heavy C w).card := (amount_eq X r).le.trans (card_le_card sub)
  have hi := lt_of_mul_lt_mul_right ((charge nw C).trans_lt low) hc.le
  unfold factor at hi low
  have le : (amount X l:ℝ) ≤ (heavy C w).card := by exact_mod_cast lo
  have e : enabled = true ∧ l ≠ [] := by
    by_contra no
    rw [extra,ite_eq_right no,add_zero] at hi
    exact hi.not_ge le
  rw [extra,ite_eq_left e] at hi low
  have size : (heavy C w).card < amount X l + 1 := by
    have u : ((heavy C w).card:ℝ) < amount X l + 1 := by linarith only [hi]
    exact_mod_cast u
  have eq : (heavy C w).card = amount X l := by omega
  have bound (j) := remainder (C:=C) nw j
  have wide : 2 ≤ (t::l).length := by have := List.length_pos_iff.mpr e.2; simp; omega
  refine ⟨e.1,wide,eq,?_,?_⟩
  · intro j hj
    have q := bound j
    rw [eq,ite_eq_left hj] at q
    linarith only [q,low]
  intro j hj
  have q := bound j
  rw [eq,ite_eq_right hj] at q
  linarith only [q,low,hc]

lemma parent_cheap (h : Separated X) (r : Room N l) (hc : 0 < C)
    (pr : ∀ j, Profile (t::l) enabled C (w j) (P j))
    (low : ∑ j, w j < factor X enabled l*C) : hides (parent X l P) true false := by
  have a := factor_limits h r enabled
  have small : 100*(heavy C w).card < 42*groups N := by
    apply finite_count (fun j => (pr j).nonneg) hc
    push_cast
    linarith only [low,mul_lt_mul_of_pos_right a.2.1 hc,mul_pos a.1 hc]
  by_cases sub : line X {targetIndex r} ⊆ heavy C w
  · obtain ⟨on,wide,count,cap,tiny⟩ := tight (t:=t) r hc (fun j => (pr j).nonneg) low sub
    by_cases one : ∃ j ∈ heavy C w, hides (P j) true false
    · obtain ⟨j,hj,works⟩ := one
      let J := (heavy C w).erase j
      have size : J.card < amount X l := by
        have z := card_erase_add_one hj
        unfold J; omega
      have out : ¬line X {targetIndex r} ⊆ J := fun q =>
        size.not_ge ((amount_eq X r).le.trans (card_le_card q))
      refine use_filter pr ?_ (escape h r (J:=J) (by omega) out)
      intro i hi
      by_cases e : i = j
      · exact e.symm ▸ works
      apply (pr i).cheap
      exact lt_of_not_ge fun le => hi (mem_erase.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,le⟩⟩)
    obtain ⟨z,eq,all⟩ := common h small (encode N (diff N l true false 0)) sub (diff_signal r true 0)
    refine ⟨0,z,true,eq,fun j => ?_⟩
    by_cases hj : j ∈ heavy C w
    · rw [all j hj]
      exact ((pr j).pair on wide (cap j hj)).resolve_left fun q => one ⟨j,hj,q⟩
    exact (pr j).light (tiny j hj) _ _
  exact use_pins pr (escape h r small sub)

theorem step (h : Separated X) (r : Room N l) (hc : 0 < C)
    (pr : ∀ j, Profile (t::l) enabled C (w j) (P j)) :
    Profile l true (factor X enabled l*C) (∑ j, w j) (parent X l P) :=
  ⟨sum_nonneg fun j _ => (pr j).nonneg,parent_fixed pr,parent_light h r hc pr,
    parent_cheap h r hc pr,fun _ => parent_pair h r hc pr⟩

end PartialComposition.Secret.Linear.Worst
