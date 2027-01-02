module

public import ChartEarlySignedRaised
public import ChartBoxes

@[expose] public section
noncomputable section
namespace SphericalCovering.ChartEarly.Signed.Routing
open ChartGaussian ChartGaussian.Envelope ChartGaussian.Inversion ChartGaussian.TestData
open ChartMiddle.Cost ChartMiddle.Cost.Compress Finset
open scoped Classical

variable {k : ℕ} {t : Table k}

private lemma represented (τ : Setoid (Slot k)) :
    ∃ w ∈ words (coarse k), setoidOf k w = τ := by
  have htop (i j : Slot k) : (⊤ : Setoid (Slot k)) i j ↔
      atN (coarse k) (numbering k i) = atN (coarse k) (numbering k j) := by
    have he (i : Slot k) : atN (coarse k) (numbering k i) = 0 := by
      rw [atN,List.getD,List.getElem?_eq_getElem (numbering k i).isLt]
      simp [coarse]
    rw [he,he]; exact iff_of_true trivial rfl
  by_contra! hn
  let f := fun σ => if σ = τ then (1:ℝ) else 0
  have he := part_sum (numbering k) ⊤ htop f
  have hz : ((words (coarse k)).map (fun w => f (setoidOf k w))).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
    exact ite_eq_right (hn w hw)
  rw [he] at hz
  simp [f] at hz

abbrev Tags (t : Table k) := Setoid (Slot k) → Option (Fin t.length)

def count (v : Tags t) (i : Fin t.length) := (univ.filter (fun τ => v τ = some i)).card

private lemma insert_le (v : Tags t) (i : Fin t.length) (σ : Setoid (Slot k))
    (x : Option (Fin t.length)) :
    count (t := t) (fun τ => if τ = σ then x else v τ) i ≤
      count v i + if x = some i then 1 else 0 := by
  unfold count
  split
  · refine le_trans (card_le_card ?_) (card_insert_le σ _)
    intro τ h
    by_cases he : τ = σ
    · exact mem_insert.mpr (Or.inl he)
    · exact mem_insert.mpr (Or.inr (by simpa [he] using h))
  · next hx =>
    rw [add_zero]
    apply card_le_card
    intro τ h
    by_cases he : τ = σ
    · simp [he,hx] at h
    · simpa [he] using h

private lemma route {ws : List Word} {zs : List ℕ} (hp : paired t ws zs = true)
    (hw : ws ⊆ words (coarse k)) :
    ∃ v : Tags t,
      (∀ w ∈ ws, v (setoidOf k w) = none → Vanishes (setoidOf k w)) ∧
      (∀ τ i, v τ = some i → Matches τ t[i].1) ∧
      ∀ i : Fin t.length, count v i ≤ (zs.map tag).count i.val := by
  induction ws generalizing zs with
  | nil =>
    refine ⟨fun _ => none,by simp,by simp,?_⟩
    intro i; simp [count]
  | cons w ws ih =>
    cases zs with
    | nil => simp [paired] at hp
    | cons z zs =>
      rw [paired,Bool.and_eq_true] at hp
      obtain ⟨v,hzero,hmatch,hcount⟩ := ih hp.2 (List.subset_of_cons_subset hw)
      let x : Option (Fin t.length) := if h : tag z < t.length then some ⟨tag z,h⟩ else none
      let σ := setoidOf k w
      have hx : (x = none → Vanishes σ) ∧ (∀ i, x = some i → Matches σ t[i].1) := by
        have ha := hp.1
        unfold accepts at ha
        unfold x
        split
        · next h =>
          rw [dite_eq_left h] at ha
          refine ⟨by simp,?_⟩
          intro i hi
          obtain rfl := Option.some.inj hi
          exact route_sound (hw List.mem_cons_self) ha
        · next h =>
          rw [dite_eq_right h] at ha
          exact ⟨fun _ => kills_sound ha,by simp⟩
      refine ⟨fun τ => if τ = σ then x else v τ,?_,?_,?_⟩
      · intro a ha
        dsimp only
        split
        · next he => rw [he]; exact hx.1
        · next he =>
          rcases List.mem_cons.mp ha with rfl | ha
          · exact (he rfl).elim
          · exact hzero a ha
      · intro τ i
        dsimp only
        split
        · next he => rw [he]; exact hx.2 i
        · exact hmatch τ i
      · intro i
        have he : x = some i ↔ tag z = i.val := by
          unfold x
          split
          · simp [Fin.ext_iff]
          · next h => simp [show tag z ≠ i.val from fun e => h (e.symm ▸ i.isLt)]
        apply (insert_le v i σ x).trans
        simp only [he,List.map_cons,List.count_cons,beq_iff_eq]
        exact Nat.add_le_add_right (hcount i) _

structure Allocation (t : Table k) where
  tags : Tags t
  zero : ∀ τ, tags τ = none → Vanishes τ
  matchRow : ∀ τ i, tags τ = some i → Matches τ t[i].1
  budget : ∀ i, count tags i ≤ t[i].2.1

theorem exists_route (h : ∃ zs, census t zs = true) : Nonempty (Allocation t) := by
  obtain ⟨zs,hz⟩ := h
  simp only [census,Bool.and_eq_true,decide_eq_true_eq] at hz
  obtain ⟨v,hz₁,hm,hc⟩ := route hz.1 (fun _ hw => hw)
  refine ⟨⟨v,?_,hm,fun i => (hc i).trans_eq (hz.2 i)⟩⟩
  intro τ ht
  obtain ⟨w,hw,rfl⟩ := represented τ
  exact hz₁ w hw ht

def cubic : Allocation t3 := Classical.choice (exists_route census3)
def quartic : Allocation t4 := Classical.choice (exists_route census4)

def table (v : Allocation t) : Direct.Table k :=
  ⟨t.length,fun i => t[i].1,v.tags,v.zero,v.matchRow⟩

end SphericalCovering.ChartEarly.Signed.Routing
