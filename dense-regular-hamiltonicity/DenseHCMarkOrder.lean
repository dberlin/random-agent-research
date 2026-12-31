module

public import DenseHCOrbit

@[expose] public section

namespace DenseHC.Factor
open scoped Classical
open Finset

variable {V T : Type} {f : V → V}

/-- The initial part of an orbit, up to and including the first visit to any
specified vertex, gives a linear order suitable for pairing cuts. -/
structure Listing (f : V → V) where
  atPos : ℕ → V
  rank : V → ℕ
  step : ∀ i, atPos (i + 1) = f (atPos i)
  visit : ∀ v, atPos (rank v) = v
  first : ∀ i, rank (atPos i) ≤ i

namespace Listing

theorem exists_of_cycle [Nonempty V] (hc : OneCycle f) : Nonempty (Listing f) := by
  let a := Classical.arbitrary V
  let g : ℕ → V := fun i => f^[i] a
  have step : ∀ i, g (i + 1) = f (g i) := fun i => Function.iterate_succ_apply' f i a
  have hits : ∀ v, ∃ i, g i = v := by
    apply hc (fun v => ∃ i, g i = v) _ a ⟨0,rfl⟩
    rintro _ ⟨i,rfl⟩
    exact ⟨i + 1, step i⟩
  exact ⟨⟨g, fun v => Nat.find (hits v), step, fun v => Nat.find_spec (hits v),
    fun i => Nat.find_min' (hits (g i)) rfl⟩⟩

variable (d : Listing f)

theorem injective : Function.Injective d.rank := fun a b h =>
  (d.visit a).symm.trans ((congrArg d.atPos h).trans (d.visit b))

theorem early {i : ℕ} {b : V} (h : i ≤ d.rank b) : d.rank (d.atPos i) = i := by
  apply le_antisymm (d.first i)
  by_contra! he
  have hits : ∀ k, d.atPos (d.rank (d.atPos i) + k) = d.atPos (i + k) := by
    intro k
    induction k with
    | zero => exact d.visit _
    | succ k ih => rw [← Nat.add_assoc, ← Nat.add_assoc, d.step, d.step, ih]
  have eq := hits (d.rank b - i)
  rw [Nat.add_sub_of_le h, d.visit] at eq
  have e := d.first (d.rank (d.atPos i) + (d.rank b - i))
  rw [eq] at e
  omega

/-- The uncut stretch between two consecutive marks, possibly a singleton. -/
theorem between {S : Finset V} {a b : V} (h : d.rank a < d.rank b)
    (gap : ∀ x ∈ S, d.rank a < d.rank x → d.rank x < d.rank b → False)
    (P : V → Prop) (along : ∀ i ∉ S, P i ↔ P (f i)) : P (f a) ↔ P b := by
  have eq : ∀ k : ℕ, d.rank a < k → k ≤ d.rank b → (P (f a) ↔ P (d.atPos k)) := by
    intro k
    induction k with
    | zero => omega
    | succ k ih =>
      intro hk hb
      by_cases ha : d.rank a = k
      · rw [d.step, ← ha, d.visit]
      have fresh : d.atPos k ∉ S := by
        intro hmem
        have e := d.early (b := b) (by omega : k ≤ d.rank b)
        exact gap _ hmem (by omega) (by omega)
      rw [d.step]
      exact (ih (by omega) (by omega)).trans (along _ fresh)
  simpa only [d.visit] using eq _ h le_rfl

end Listing

/-- Every chosen type has two adjacent occurrences in the marked subsequence,
not necessarily adjacent in the original tour. -/
structure Paired (rank : V → ℕ) (color : V → T) (wanted : Finset T) (S : Finset V) : Prop where
  only : ∀ x ∈ S, color x ∈ wanted
  pair : ∀ t ∈ wanted, ∃ a b, a ∈ S ∧ b ∈ S ∧ color a = t ∧ color b = t ∧ rank a < rank b ∧
    (∀ x ∈ S, color x = t → x = a ∨ x = b) ∧
    (∀ x ∈ S, rank a < rank x → rank x < rank b → False)

private theorem two_positions {rank : V → ℕ} (hinj : Function.Injective rank)
    (s : Finset V) (hs : 2 ≤ s.card) : ∃ a ∈ s, ∃ b ∈ s, rank a < rank b := by
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp hs
  rcases lt_or_gt_of_ne (hinj.ne ne) with h|h
  · exact ⟨a,ha,b,hb,h⟩
  · exact ⟨b,hb,a,ha,h⟩

/-- Greedily retire the first color to occur twice, keeping enough occurrences
on the unscanned suffix for every remaining color. -/
theorem mark_pairs [Fintype V] {rank : V → ℕ} (hinj : Function.Injective rank) (color : V → T)
    (wanted : Finset T) (lo : ℕ)
    (many : ∀ t ∈ wanted, wanted.card + 1 ≤
      (univ.filter fun x => lo ≤ rank x ∧ color x = t).card) :
    ∃ S : Finset V, Paired rank color wanted S ∧ ∀ x ∈ S, lo ≤ rank x := by
  induction wanted using Finset.strongInductionOn generalizing lo with
  | _ W ih =>
    rcases W.eq_empty_or_nonempty with rfl|hw
    · exact ⟨∅, ⟨by simp, by simp⟩, by simp⟩
    let cand := univ.filter fun b => color b ∈ W ∧
      ∃ a, lo ≤ rank a ∧ rank a < rank b ∧ color a = color b
    have ne : cand.Nonempty := by
      obtain ⟨t,ht⟩ := hw
      have h := many t ht
      obtain ⟨a,ha,b,hb,hab⟩ := two_positions hinj _
        (le_trans (Nat.succ_le_succ (card_pos.mpr (show W.Nonempty from ⟨t,ht⟩))) h)
      obtain ⟨_,hla,hca⟩ := mem_filter.mp ha
      have hcb := (mem_filter.mp hb).2.2
      exact ⟨b, mem_filter.mpr ⟨mem_univ _, hcb.symm ▸ ht, a, hla, hab, hca.trans hcb.symm⟩⟩
    obtain ⟨b,hb,hmin⟩ := exists_min_image cand rank ne
    obtain ⟨_,hcb,a,hla,hab,hca⟩ := mem_filter.mp hb
    let W' := W.erase (color b)
    have suffix : ∀ t ∈ W', W'.card + 1 ≤
        (univ.filter fun x => rank b + 1 ≤ rank x ∧ color x = t).card := by
      intro t ht
      obtain ⟨neq,htW⟩ := mem_erase.mp ht
      let pre := univ.filter fun x => lo ≤ rank x ∧ rank x ≤ rank b ∧ color x = t
      have small : pre.card ≤ 1 := by
        by_contra! hl
        obtain ⟨x,hx,y,hy,hxy⟩ := two_positions hinj pre hl
        obtain ⟨_,hlx,_,hcx⟩ := mem_filter.mp hx
        obtain ⟨_,_,hby,hcy⟩ := mem_filter.mp hy
        have hc : y ∈ cand := mem_filter.mpr ⟨mem_univ _, hcy.symm ▸ htW, x, hlx, hxy,
          hcx.trans hcy.symm⟩
        have he := hinj (le_antisymm hby (hmin _ hc))
        exact neq (hcy.symm.trans (congrArg color he))
      let rest := univ.filter fun x => rank b + 1 ≤ rank x ∧ color x = t
      have sub : (univ.filter fun x => lo ≤ rank x ∧ color x = t) ⊆ pre ∪ rest := by
        intro x hx
        obtain ⟨_,hlx,hcx⟩ := mem_filter.mp hx
        by_cases le : rank x ≤ rank b
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hlx,le,hcx⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, by omega, hcx⟩)
      have bound := (many t htW).trans ((card_le_card sub).trans (card_union_le pre rest))
      have erase : W'.card + 1 = W.card := card_erase_add_one hcb
      change W'.card + 1 ≤ rest.card
      omega
    obtain ⟨S,hs,hl⟩ := ih W' (erase_ssubset hcb) _ suffix
    refine ⟨insert a (insert b S), ⟨?_, ?_⟩, ?_⟩
    · intro x hx
      simp only [mem_insert] at hx
      rcases hx with rfl|rfl|hx
      · exact hca.symm ▸ hcb
      · exact hcb
      · exact (mem_erase.mp (hs.only x hx)).2
    · intro t ht
      by_cases ht' : t = color b
      · subst t
        refine ⟨a,b,by simp,by simp,hca,rfl,hab,?_,?_⟩
        · intro x hx eq
          simp only [mem_insert] at hx
          rcases hx with rfl|rfl|hx
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact ((mem_erase.mp (hs.only _ hx)).1 eq).elim
        · intro x hx l r
          simp only [mem_insert] at hx
          rcases hx with rfl|rfl|hx
          · omega
          · omega
          · have := hl _ hx; omega
      · obtain ⟨i,j,hi,hj,ei,ej,lt,only,gap⟩ := hs.pair t (mem_erase.mpr ⟨ht',ht⟩)
        have li := hl _ hi
        refine ⟨i,j,by simp [hi],by simp [hj],ei,ej,lt,?_,?_⟩
        · intro x hx eq
          simp only [mem_insert] at hx
          rcases hx with rfl|rfl|hx
          · exact (ht' (eq.symm.trans hca)).elim
          · exact (ht' eq.symm).elim
          · exact only _ hx eq
        · intro x hx l r
          simp only [mem_insert] at hx
          rcases hx with rfl|rfl|hx
          · omega
          · omega
          · exact gap _ hx l r
    · intro x hx
      simp only [mem_insert] at hx
      rcases hx with rfl|rfl|hx
      · exact hla
      · omega
      · have := hl _ hx; omega

end DenseHC.Factor
