module

public import AdjacentReversal.Base
public import AdjacentReversal.ExactGraph
public import AdjacentReversal.Switching

@[expose] public section
namespace Multi.AdjacentReversal
noncomputable section
open Finset Classical

attribute [local instance] tableEq

/-! ### 3.6 Cubic Hamiltonian Cycle Bound and Combined Family `Y` at Cover Size `k = n/2 + d` -/

/-- A simple 3-regular graph on `n ≥ 3` vertices admits at most `3 * n * 2 ^ n`
rooted directed Hamiltonian cycles. -/
theorem cubic_hamCycle_le {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
    (hn_eq : Fintype.card V = n)
    (G : Finset (Finset V)) (hG : Graph G) (hcub : ∀ v : V, #{e ∈ G | v ∈ e} = 3)
    (hn : 3 ≤ n) :
    #{c : Fin n ≃ V |
      ∀ i : Fin n,
        ({c i, c ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩} : Finset V) ∈ G} ≤
      3 * n * 2 ^ n := by
  let nbr (v : V) : Finset V := univ.filter fun u => u ≠ v ∧ ({v, u} : Finset V) ∈ G
  have hnbr_card : ∀ v : V, (nbr v).card = 3 := by
    intro v
    rw [← hcub v]
    refine card_bij (fun u _ => ({v, u} : Finset V)) ?_ ?_ ?_
    · intro u hu
      exact mem_filter.mpr ⟨(mem_filter.mp hu).2.2, mem_insert_self v {u}⟩
    · intro u₁ hu₁ u₂ hu₂ heq
      have hne1 : u₁ ≠ v := (mem_filter.mp hu₁).2.1
      have hmem : u₁ ∈ ({v, u₂} : Finset V) := heq ▸ mem_insert_of_mem (mem_singleton_self u₁)
      simp only [mem_insert, mem_singleton] at hmem
      exact hmem.resolve_left hne1
    · intro e he
      obtain ⟨heG, hve⟩ := mem_filter.mp he
      have h2 : e.card = 2 := hG e heG
      have hcard_er : (e.erase v).card = 1 := by rw [card_erase_of_mem hve, h2]
      obtain ⟨u, hu⟩ := card_eq_one.mp hcard_er
      have hue : u ∈ e.erase v := by rw [hu]; exact mem_singleton_self u
      have huv : u ≠ v := (mem_erase.mp hue).1
      have he_eq : ({v, u} : Finset V) = e := by
        rw [← insert_erase hve, hu]
      exact ⟨u, mem_filter.mpr ⟨mem_univ _, huv, he_eq.symm ▸ heG⟩, he_eq⟩
  let Walks (v₀ v₁ : V) (k : ℕ) : Finset (Fin (k + 2) → V) :=
    univ.filter fun p =>
      p ⟨0, by omega⟩ = v₀ ∧ p ⟨1, by omega⟩ = v₁ ∧
      Function.Injective p ∧
      ∀ i : Fin (k + 1), ({p ⟨i.val, by omega⟩, p ⟨i.val + 1, by omega⟩} : Finset V) ∈ G
  have hwalks : ∀ (v₀ v₁ : V) (k : ℕ), (Walks v₀ v₁ k).card ≤ 2 ^ k := by
    intro v₀ v₁ k
    induction k with
    | zero =>
      calc (Walks v₀ v₁ 0).card ≤ 1 := card_le_one.mpr fun p hp q hq => by
            obtain ⟨hp0, hp1, _, _⟩ := (mem_filter.mp hp).2
            obtain ⟨hq0, hq1, _, _⟩ := (mem_filter.mp hq).2
            ext ⟨i, hi⟩
            interval_cases i
            · exact hp0.trans hq0.symm
            · exact hp1.trans hq1.symm
        _ = 2 ^ 0 := by simp
    | succ k ih =>
      let proj (p : Fin (k + 3) → V) : Fin (k + 2) → V := fun i => p ⟨i.val, by omega⟩
      have hproj_mem : ∀ p ∈ Walks v₀ v₁ (k + 1), proj p ∈ Walks v₀ v₁ k := by
        intro p hp
        obtain ⟨hp0, hp1, hpinj, hpedge⟩ := (mem_filter.mp hp).2
        refine mem_filter.mpr ⟨mem_univ _, hp0, hp1, fun i j hij => ?_, fun i => hpedge ⟨i.val, by omega⟩⟩
        have hv := congrArg Fin.val (hpinj hij)
        exact Fin.ext hv
      have hfibre : ∀ q ∈ Walks v₀ v₁ k,
          #{p ∈ Walks v₀ v₁ (k + 1) | proj p = q} ≤ 2 := by
        intro q hq
        obtain ⟨_, _, hqinj, hqedge⟩ := (mem_filter.mp hq).2
        let last := q ⟨k + 1, by omega⟩
        let prev := q ⟨k, by omega⟩
        have hprev_nbr : prev ∈ nbr last := by
          refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
          · intro heq
            have := congrArg Fin.val (hqinj heq)
            dsimp only at this; omega
          · rw [pair_comm]; exact hqedge ⟨k, by omega⟩
        let S : Finset V := (nbr last).erase prev
        have hS_card : S.card = 2 := by rw [card_erase_of_mem hprev_nbr, hnbr_card]
        calc #{p ∈ Walks v₀ v₁ (k + 1) | proj p = q}
            ≤ S.card := by
              refine card_le_card_of_injOn (fun p => p ⟨k + 2, by omega⟩) ?_ ?_
              · intro p hp
                obtain ⟨hpW, hpq⟩ := mem_filter.mp hp
                obtain ⟨_, _, hpinj, hpedge⟩ := (mem_filter.mp hpW).2
                have hpl : p ⟨k + 1, by omega⟩ = last := congrFun hpq ⟨k + 1, by omega⟩
                have hpp : p ⟨k, by omega⟩ = prev := congrFun hpq ⟨k, by omega⟩
                refine mem_erase.mpr ⟨?_, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩⟩
                · intro heq
                  have := congrArg Fin.val (hpinj (heq.trans hpp.symm))
                  dsimp only at this; omega
                · intro heq
                  have := congrArg Fin.val (hpinj (heq.trans hpl.symm))
                  dsimp only at this; omega
                · rw [← hpl]; exact hpedge ⟨k + 1, by omega⟩
              · intro p₁ hp₁ p₂ hp₂ heq
                have hq1 := (mem_filter.mp hp₁).2
                have hq2 := (mem_filter.mp hp₂).2
                funext ⟨i, hi⟩
                by_cases hlt : i < k + 2
                · exact (congrFun hq1 ⟨i, hlt⟩).trans (congrFun hq2 ⟨i, hlt⟩).symm
                · have hi' : i = k + 2 := by omega
                  subst hi'; exact heq
          _ = 2 := hS_card
      calc (Walks v₀ v₁ (k + 1)).card
          = ∑ q ∈ Walks v₀ v₁ k, #{p ∈ Walks v₀ v₁ (k + 1) | proj p = q} :=
            card_eq_sum_card_fiberwise hproj_mem
        _ ≤ ∑ _q ∈ Walks v₀ v₁ k, 2 := sum_le_sum hfibre
        _ = (Walks v₀ v₁ k).card * 2 := by rw [sum_const, smul_eq_mul]
        _ ≤ 2 ^ k * 2 := Nat.mul_le_mul_right 2 ih
        _ = 2 ^ (k + 1) := (pow_succ 2 k).symm
  let Ham := univ.filter fun c : Fin n ≃ V =>
    ∀ i : Fin n, ({c i, c ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩} : Finset V) ∈ G
  let Pairs := (univ : Finset V).sigma fun v₀ => nbr v₀
  have hPairs_card : Pairs.card = 3 * n := by
    rw [card_sigma, sum_congr rfl fun v₀ _ => hnbr_card v₀, sum_const, card_univ, hn_eq, smul_eq_mul, mul_comm]
  let toPair (c : Fin n ≃ V) : Σ _ : V, V := ⟨c ⟨0, by omega⟩, c ⟨1, by omega⟩⟩
  have hmem_pair : ∀ c ∈ Ham, toPair c ∈ Pairs := by
    intro c hc
    have hce := (mem_filter.mp hc).2 ⟨0, by omega⟩
    refine mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩⟩
    · intro heq; have := congrArg Fin.val (c.injective heq); dsimp only at this; omega
    · have h1 : (⟨(0 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨1, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      simpa [h1] using hce
  have hfib_ham : ∀ p ∈ Pairs, #{c ∈ Ham | toPair c = p} ≤ 2 ^ (n - 2) := by
    rintro ⟨v₀, v₁⟩ _
    refine (card_le_card_of_injOn (fun (c : Fin n ≃ V) => fun i : Fin ((n - 2) + 2) => c ⟨i.val, by omega⟩)
      ?_ ?_).trans (hwalks v₀ v₁ (n - 2))
    · intro c hc
      obtain ⟨hcH, hcp⟩ := mem_filter.mp hc
      have h0 : c ⟨0, by omega⟩ = v₀ := congrArg Sigma.fst hcp
      have h1 : c ⟨1, by omega⟩ = v₁ := by
        have := congrArg Sigma.snd hcp; simpa [toPair] using this
      refine mem_filter.mpr ⟨mem_univ _, h0, h1,
        fun i j hij => by have hv := congrArg Fin.val (c.injective hij); exact Fin.ext hv, ?_⟩
      intro i
      have hce := (mem_filter.mp hcH).2 ⟨i.val, by omega⟩
      have hmod : (⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨i.val + 1, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      simpa [hmod] using hce
    · intro c₁ _ c₂ _ heq
      ext ⟨i, hi⟩
      exact congrFun heq ⟨i, by omega⟩
  calc Ham.card = ∑ p ∈ Pairs, #{c ∈ Ham | toPair c = p} := card_eq_sum_card_fiberwise hmem_pair
    _ ≤ ∑ _p ∈ Pairs, 2 ^ (n - 2) := sum_le_sum hfib_ham
    _ = Pairs.card * 2 ^ (n - 2) := by rw [sum_const, smul_eq_mul]
    _ = 3 * n * 2 ^ (n - 2) := by rw [hPairs_card]
    _ ≤ 3 * n * 2 ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))

/-- Colour-preserving vertex permutation permuting ordinary vertices within each colour class
and fixing the extra vertices (if `η = true`). -/
def permVertex {r : ℕ} {η : Bool} (π : Fin 4 → Equiv.Perm (Fin r)) :
    Vertex r η ≃ Vertex r η :=
  Equiv.sumCongr
    { toFun := fun ⟨i, c⟩ => ⟨π c i, c⟩
      invFun := fun ⟨i, c⟩ => ⟨(π c).symm i, c⟩
      left_inv := fun ⟨i, c⟩ => by simp
      right_inv := fun ⟨i, c⟩ => by simp }
    (Equiv.refl _)

@[simp] theorem colour_permVertex {r : ℕ} {η : Bool}
    (π : Fin 4 → Equiv.Perm (Fin r)) (v : Vertex r η) :
    colour (permVertex π v) = colour v := by
  cases v with
  | inl p => rfl
  | inr j => rfl

/-- 6-vertex matching helper for the extra vertices (`e = 0` or `e ≥ 1`). -/
def sixMatch (e i : ℕ) : ℕ :=
  if e = 0 then (if i < 3 then i + 3 else i - 3)
  else match i with | 0 => 2 | 1 => 4 | 2 => 0 | 3 => 5 | 4 => 1 | _ => 3

private theorem sixMatch_lt {e i : ℕ} (hi : i < 6) : sixMatch e i < 6 := by
  unfold sixMatch; by_cases he : e = 0
  · rw [ite_eq_left he]; split_ifs <;> omega
  · rw [ite_eq_right he]; interval_cases i <;> decide

private theorem sixMatch_inv {e i : ℕ} (hi : i < 6) : sixMatch e (sixMatch e i) = i := by
  unfold sixMatch; by_cases he : e = 0
  · rw [ite_eq_left he, ite_eq_left he]; split_ifs <;> omega
  · rw [ite_eq_right he, ite_eq_right he]; interval_cases i <;> decide

private theorem sixMatch_no_next {e i : ℕ} (hi : i < 6) : sixMatch e i ≠ i + 1 := by
  unfold sixMatch; by_cases he : e = 0
  · rw [ite_eq_left he]; split_ifs <;> omega
  · rw [ite_eq_right he]; interval_cases i <;> decide

/-- Unified variable matching function on `Fin (4 * r + if η then 6 else 0)`:
- `if η then 6 else 0` extra vertices with parameter `e ≤ if η then 1 else 0`;
- `t` triangle groups of 12 vertices (`3 * t ≤ r`) with centre bijections `σ₁, σ₂ : Perm (Fin t)`;
- arbitrary matching `M_suf` on the remaining `R = r - 3 * t` blocks (`4 * R` vertices). -/
def varMatchFun (r : ℕ) (η : Bool) (e t : ℕ) (ht : 3 * t ≤ r)
    (σ₁ σ₂ : Equiv.Perm (Fin t))
    (M_suf : Fin (4 * (r - 3 * t)) → Fin (4 * (r - 3 * t)))
    (i : Fin (4 * r + if η then 6 else 0)) : Fin (4 * r + if η then 6 else 0) :=
  let b := if η then 6 else 0
  if h1 : i.val < b then
    ⟨sixMatch e i.val, by
      have hi6 : i.val < 6 := by cases η <;> simp_all [b]
      have := sixMatch_lt (e := e) hi6
      cases η <;> simp_all [b]; omega⟩
  else if h2 : i.val - b < 12 * t then
    let g : Fin t := ⟨(i.val - b) / 12, by omega⟩
    let k := (i.val - b) % 12
    match k with
    | 0 => ⟨b + 12 * g.val + 2, by omega⟩
    | 1 => ⟨b + 12 * (σ₁ g).val + 4, by omega⟩
    | 2 => ⟨b + 12 * g.val + 0, by omega⟩
    | 3 => ⟨b + 12 * g.val + 5, by omega⟩
    | 4 => ⟨b + 12 * (σ₁.symm g).val + 1, by omega⟩
    | 5 => ⟨b + 12 * g.val + 3, by omega⟩
    | 6 => ⟨b + 12 * g.val + 8, by omega⟩
    | 7 => ⟨b + 12 * (σ₂ g).val + 10, by omega⟩
    | 8 => ⟨b + 12 * g.val + 6, by omega⟩
    | 9 => ⟨b + 12 * g.val + 11, by omega⟩
    | 10 => ⟨b + 12 * (σ₂.symm g).val + 7, by omega⟩
    | _ => ⟨b + 12 * g.val + 9, by omega⟩
  else
    ⟨b + 12 * t + (M_suf ⟨i.val - b - 12 * t, by omega⟩).val, by omega⟩

private theorem varMatchFun_six {r : ℕ} {η : Bool} (e : ℕ) {t : ℕ} (ht : 3 * t ≤ r)
    (σ₁ σ₂ : Equiv.Perm (Fin t))
    (M_suf : Fin (4 * (r - 3 * t)) → Fin (4 * (r - 3 * t)))
    (i : Fin (4 * r + if η then 6 else 0)) (h1 : i.val < if η then 6 else 0) :
    (varMatchFun r η e t ht σ₁ σ₂ M_suf i).val = sixMatch e i.val := by
  unfold varMatchFun; simp only [dite_eq_left h1]

private theorem varMatchFun_tri {r : ℕ} {η : Bool} (e : ℕ) {t : ℕ} (ht : 3 * t ≤ r)
    (σ₁ σ₂ : Equiv.Perm (Fin t))
    (M_suf : Fin (4 * (r - 3 * t)) → Fin (4 * (r - 3 * t)))
    (i : Fin (4 * r + if η then 6 else 0))
    (h1 : ¬ i.val < if η then 6 else 0)
    (h2 : i.val - (if η then 6 else 0) < 12 * t) :
    let b := if η then 6 else 0
    let g : Fin t := ⟨(i.val - b) / 12, by omega⟩
    (varMatchFun r η e t ht σ₁ σ₂ M_suf i).val =
    match (i.val - b) % 12 with
    | 0 => b + 12 * g.val + 2
    | 1 => b + 12 * (σ₁ g).val + 4
    | 2 => b + 12 * g.val + 0
    | 3 => b + 12 * g.val + 5
    | 4 => b + 12 * (σ₁.symm g).val + 1
    | 5 => b + 12 * g.val + 3
    | 6 => b + 12 * g.val + 8
    | 7 => b + 12 * (σ₂ g).val + 10
    | 8 => b + 12 * g.val + 6
    | 9 => b + 12 * g.val + 11
    | 10 => b + 12 * (σ₂.symm g).val + 7
    | _ => b + 12 * g.val + 9 := by
  unfold varMatchFun
  simp only [dite_eq_right h1, dite_eq_left h2]
  set k := (i.val - if η then 6 else 0) % 12
  have hk : k < 12 := Nat.mod_lt _ (by omega)
  interval_cases k <;> rfl

private theorem varMatchFun_suf {r : ℕ} {η : Bool} (e : ℕ) {t : ℕ} (ht : 3 * t ≤ r)
    (σ₁ σ₂ : Equiv.Perm (Fin t))
    (M_suf : Fin (4 * (r - 3 * t)) → Fin (4 * (r - 3 * t)))
    (i : Fin (4 * r + if η then 6 else 0))
    (h1 : ¬ i.val < if η then 6 else 0)
    (h2 : ¬ i.val - (if η then 6 else 0) < 12 * t) :
    let b := if η then 6 else 0
    (varMatchFun r η e t ht σ₁ σ₂ M_suf i).val =
      b + 12 * t + (M_suf ⟨i.val - b - 12 * t, by omega⟩).val := by
  unfold varMatchFun; simp only [dite_eq_right h1, dite_eq_right h2]

theorem varMatchFun_inv {r : ℕ} {η : Bool} {e t : ℕ} (ht : 3 * t ≤ r)
    (σ₁ σ₂ : Equiv.Perm (Fin t))
    (M_suf : Fin (4 * (r - 3 * t)) → Fin (4 * (r - 3 * t)))
    (hMinv : ∀ x, M_suf (M_suf x) = x)
    (i : Fin (4 * r + if η then 6 else 0)) :
    varMatchFun r η e t ht σ₁ σ₂ M_suf (varMatchFun r η e t ht σ₁ σ₂ M_suf i) = i := by
  revert i
  set b := if η then 6 else 0
  have hb_eq : (if η then 6 else 0) = b := rfl
  intro i
  apply Fin.ext
  have hb6 : b = 0 ∨ b = 6 := by cases η <;> simp [b]
  by_cases h1 : i.val < b
  · have hv1 := varMatchFun_six (η := η) e ht σ₁ σ₂ M_suf i h1
    have hi6 : i.val < 6 := by omega
    have h1' : (varMatchFun r η e t ht σ₁ σ₂ M_suf i).val < b := by
      have := sixMatch_lt (e := e) hi6; omega
    have hv2 := varMatchFun_six (η := η) e ht σ₁ σ₂ M_suf (varMatchFun r η e t ht σ₁ σ₂ M_suf i) h1'
    rw [hv2, hv1, sixMatch_inv hi6]
  · by_cases h2 : i.val - b < 12 * t
    · have hv1 := varMatchFun_tri (η := η) e ht σ₁ σ₂ M_suf i h1 h2
      dsimp only at hv1
      simp only [hb_eq] at hv1
      set g : Fin t := ⟨(i.val - b) / 12, by omega⟩
      set k := (i.val - b) % 12
      have hgk : 12 * g.val + k = i.val - b := Nat.div_add_mod _ 12
      have hk12 : k < 12 := Nat.mod_lt _ (by omega)
      have hstep : ∀ (g' : Fin t) (c : ℕ), c < 12 →
          (varMatchFun r η e t ht σ₁ σ₂ M_suf i).val = b + 12 * g'.val + c →
          (varMatchFun r η e t ht σ₁ σ₂ M_suf (varMatchFun r η e t ht σ₁ σ₂ M_suf i)).val =
          match c with
          | 0 => b + 12 * g'.val + 2
          | 1 => b + 12 * (σ₁ g').val + 4
          | 2 => b + 12 * g'.val + 0
          | 3 => b + 12 * g'.val + 5
          | 4 => b + 12 * (σ₁.symm g').val + 1
          | 5 => b + 12 * g'.val + 3
          | 6 => b + 12 * g'.val + 8
          | 7 => b + 12 * (σ₂ g').val + 10
          | 8 => b + 12 * g'.val + 6
          | 9 => b + 12 * g'.val + 11
          | 10 => b + 12 * (σ₂.symm g').val + 7
          | _ => b + 12 * g'.val + 9 := by
        intro g' c hc heq
        have hv2 := varMatchFun_tri (η := η) e ht σ₁ σ₂ M_suf (varMatchFun r η e t ht σ₁ σ₂ M_suf i)
          (by omega) (by omega)
        dsimp only at hv2
        simp only [hb_eq] at hv2
        rw [hv2]
        have hd : ((varMatchFun r η e t ht σ₁ σ₂ M_suf i).val - b) / 12 = g'.val := by omega
        have hm : ((varMatchFun r η e t ht σ₁ σ₂ M_suf i).val - b) % 12 = c := by omega
        have hgeq : (⟨((varMatchFun r η e t ht σ₁ σ₂ M_suf i).val - b) / 12, by omega⟩ : Fin t) = g' :=
          Fin.ext hd
        rw [hm]
        interval_cases c <;> simp only [hd]
      interval_cases hkv : k <;>
        · simp only at hv1
          try rw [show (i.val - b) / 12 = g.val from rfl] at hv1
          rw [hstep _ _ (by omega) hv1]
          simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
          omega
    · have hv1 := varMatchFun_suf (η := η) e ht σ₁ σ₂ M_suf i h1 h2
      dsimp only at hv1; simp only [hb_eq] at hv1
      have hv2 := varMatchFun_suf (η := η) e ht σ₁ σ₂ M_suf (varMatchFun r η e t ht σ₁ σ₂ M_suf i)
        (by omega) (by omega)
      dsimp only at hv2; simp only [hb_eq] at hv2
      have hsub : (⟨(varMatchFun r η e t ht σ₁ σ₂ M_suf i).val - b - 12 * t, by omega⟩ :
          Fin (4 * (r - 3 * t))) = M_suf ⟨i.val - b - 12 * t, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hv2, hsub, hMinv]
      dsimp only; omega

/-- `varMatch` packaged as an `Equiv.Perm`. -/
def varMatchPerm {r : ℕ} {η : Bool} (e : ℕ) {t : ℕ} (ht : 3 * t ≤ r)
    (σ₁ σ₂ : Equiv.Perm (Fin t))
    (M_suf : Fin (4 * (r - 3 * t)) → Fin (4 * (r - 3 * t)))
    (hMinv : ∀ x, M_suf (M_suf x) = x) :
    Equiv.Perm (Fin (4 * r + if η then 6 else 0)) where
  toFun := varMatchFun r η e t ht σ₁ σ₂ M_suf
  invFun := varMatchFun r η e t ht σ₁ σ₂ M_suf
  left_inv := varMatchFun_inv ht σ₁ σ₂ M_suf hMinv
  right_inv := varMatchFun_inv ht σ₁ σ₂ M_suf hMinv

theorem varMatchPerm_valid {r : ℕ} {η : Bool} {e t : ℕ} (hr : 1 ≤ r) (ht : 3 * t ≤ r)
    (σ₁ σ₂ : Equiv.Perm (Fin t))
    (M_suf : Fin (4 * (r - 3 * t)) → Fin (4 * (r - 3 * t)))
    (hMinv : ∀ x, M_suf (M_suf x) = x)
    (hMprop : ∀ x, (M_suf x).val % 4 ≠ x.val % 4)
    (hMcyc : ∀ x, (M_suf x).val ≠ (x.val + 1) % (4 * (r - 3 * t)) ∧
                  x.val ≠ ((M_suf x).val + 1) % (4 * (r - 3 * t)))
    (hR_ne1 : r - 3 * t = 0 ∨ 2 ≤ r - 3 * t) :
    ValidMatching (canonPos r η) (varMatchPerm (η := η) e ht σ₁ σ₂ M_suf hMinv) := by
  set b := if η then 6 else 0
  set n := 4 * r + b
  have hb6 : b = 0 ∨ b = 6 := by cases η <;> simp [b]
  have hinv : ∀ i : Fin n, varMatchPerm (η := η) e ht σ₁ σ₂ M_suf hMinv
      (varMatchPerm (η := η) e ht σ₁ σ₂ M_suf hMinv i) = i :=
    varMatchFun_inv ht σ₁ σ₂ M_suf hMinv
  have hprop : ∀ i : Fin n,
      colour (canonPos r η i) ≠ colour (canonPos r η (varMatchPerm (η := η) e ht σ₁ σ₂ M_suf hMinv i)) := by
    intro i
    change colour (canonPos r η i) ≠ colour (canonPos r η (varMatchFun r η e t ht σ₁ σ₂ M_suf i))
    by_cases h1 : i.val < b
    · have hv := varMatchFun_six (η := η) e ht σ₁ σ₂ M_suf i h1
      cases η
      · simp [b] at h1
      · simp only [b, ite_true] at h1
        have hlt : (varMatchFun r true e t ht σ₁ σ₂ M_suf i).val < 6 := hv ▸ sixMatch_lt h1
        intro hcol
        have hfv := congrArg Fin.val hcol
        rw [canonPos_colour, canonPos_colour] at hfv
        simp only [ite_true] at hfv
        rw [ite_eq_left h1, ite_eq_left hlt, hv] at hfv
        have hi6 : i.val < 6 := h1
        by_cases he0 : e = 0
        · interval_cases i.val <;> simp [sixMatch, he0] at hfv
        · interval_cases i.val <;> simp [sixMatch, he0] at hfv
    · by_cases h2 : i.val - b < 12 * t
      · have hv := varMatchFun_tri (η := η) e ht σ₁ σ₂ M_suf i h1 h2
        dsimp only at hv
        have hb_eq : (if η then 6 else 0) = b := rfl
        simp only [hb_eq] at hv
        have hdm := Nat.div_add_mod (i.val - b) 12
        have hy1 : ¬ (varMatchFun r η e t ht σ₁ σ₂ M_suf i).val < b := by
          set k := (i.val - b) % 12
          have hk : k < 12 := Nat.mod_lt _ (by omega)
          interval_cases k <;> (simp only at hv; rw [hv]; exact Nat.not_lt.mpr (by exact Nat.le_trans (Nat.le_add_right b _) (Nat.le_add_right _ _)))
        intro hcol
        have hfv := congrArg Fin.val hcol
        rw [canonPos_colour, canonPos_colour] at hfv
        simp only [hb_eq, ite_eq_right h1, ite_eq_right hy1] at hfv
        have h12 : ∀ a x c, (a + 12 * x + c) % 4 = (a + c) % 4 := fun a x c => by omega
        have hmod : (varMatchFun r η e t ht σ₁ σ₂ M_suf i).val % 4 ≠ i.val % 4 := by
          have hi_eq : i.val = b + 12 * ((i.val - b) / 12) + (i.val - b) % 12 := by omega
          have hi_mod : i.val % 4 = (b + (i.val - b) % 12) % 4 := by
            conv_lhs => rw [hi_eq]; exact h12 b _ _
          set k := (i.val - b) % 12
          have hk : k < 12 := Nat.mod_lt _ (by omega)
          rw [hi_mod]
          interval_cases k <;> (simp only at hv; rw [hv, h12]; omega)
        rcases hb6 with hb0 | hb0 <;> (simp only [hb0] at h1 hy1 hfv hmod ⊢; omega)
      · have hv := varMatchFun_suf (η := η) e ht σ₁ σ₂ M_suf i h1 h2
        dsimp only at hv
        have hb_eq : (if η then 6 else 0) = b := rfl
        simp only [hb_eq] at hv
        have hy1 : ¬ (varMatchFun r η e t ht σ₁ σ₂ M_suf i).val < b := by
          rw [hv]; exact Nat.not_lt.mpr (Nat.le_trans (Nat.le_add_right b _) (Nat.le_add_right _ _))
        intro hcol
        have hfv := congrArg Fin.val hcol
        rw [canonPos_colour, canonPos_colour] at hfv
        simp only [hb_eq, ite_eq_right h1, ite_eq_right hy1] at hfv
        have hp := hMprop ⟨i.val - b - 12 * t, by omega⟩
        dsimp only at hp; rw [hv] at hfv
        rcases hb6 with hb0 | hb0 <;> (simp only [hb0] at h1 hy1 hfv hp ⊢; omega)
  have hno_fix : ∀ i : Fin n, varMatchPerm (η := η) e ht σ₁ σ₂ M_suf hMinv i ≠ i :=
    fun i heq => hprop i (congrArg (fun x => colour (canonPos r η x)) heq.symm)
  have hno_next : ∀ i : Fin n, (varMatchPerm (η := η) e ht σ₁ σ₂ M_suf hMinv i).val ≠ (i.val + 1) % n := by
    intro i
    change (varMatchFun r η e t ht σ₁ σ₂ M_suf i).val ≠ (i.val + 1) % n
    have hsucc : (i.val + 1) % n = if i.val + 1 < n then i.val + 1 else 0 := by
      by_cases hlt : i.val + 1 < n
      · rw [ite_eq_left hlt, Nat.mod_eq_of_lt hlt]
      · rw [ite_eq_right hlt, show i.val + 1 = n by omega, Nat.mod_self]
    rw [hsucc]
    have hb_eq : (if η then 6 else 0) = b := rfl
    by_cases h1 : i.val < b
    · rw [varMatchFun_six (η := η) e ht σ₁ σ₂ M_suf i h1, ite_eq_left (by omega : i.val + 1 < n)]
      exact sixMatch_no_next (by omega)
    · by_cases h2 : i.val - b < 12 * t
      · have hv := varMatchFun_tri (η := η) e ht σ₁ σ₂ M_suf i h1 h2
        dsimp only at hv; simp only [hb_eq] at hv; rw [hv]
        have hi_eq : i.val = b + 12 * ((i.val - b) / 12) + (i.val - b) % 12 := by omega
        have hne_step : ∀ a x y c k : ℕ, c % 12 ≠ (k + 1) % 12 →
            a + 12 * x + c ≠ a + 12 * y + k + 1 := fun a x y c k h => by omega
        have hi_mod : (i.val + 1) % 12 = (b + ((i.val - b) % 12) + 1) % 12 := by
          rw [hi_eq]; omega
        have h12 : ∀ a x c, (a + 12 * x + c) % 12 = (a + c) % 12 := fun a x c => by omega
        set k := (i.val - b) % 12
        have hk : k < 12 := Nat.mod_lt _ (by omega)
        by_cases hlt : i.val + 1 < n
        · rw [ite_eq_left hlt]
          interval_cases k <;> (
            simp only
            intro heq
            have hmod := congrArg (· % 12) heq
            rw [h12] at hmod
            rw [hi_mod] at hmod
            omega)
        · rw [ite_eq_right hlt]
          interval_cases k <;> (
            simp only
            try (rcases hb6 with hb0 | hb0 <;> (simp only [hb0] at h1 h2 hlt hi_eq ⊢; omega)))
          change b + 12 * ((i.val - b) / 12) + 9 ≠ 0; omega
      · have hv := varMatchFun_suf (η := η) e ht σ₁ σ₂ M_suf i h1 h2
        dsimp only at hv; simp only [hb_eq] at hv; rw [hv]
        have hR2 : 2 ≤ r - 3 * t := by omega
        have hmc := (hMcyc ⟨i.val - b - 12 * t, by omega⟩).1
        dsimp only at hmc
        by_cases hwrap : i.val - b - 12 * t + 1 < 4 * (r - 3 * t)
        · rw [Nat.mod_eq_of_lt hwrap] at hmc
          rw [ite_eq_left (by omega : i.val + 1 < n)]
          omega
        · rw [show i.val - b - 12 * t + 1 = 4 * (r - 3 * t) by omega, Nat.mod_self] at hmc
          rw [ite_eq_right (by omega : ¬ i.val + 1 < n)]
          omega
  have hno_prev : ∀ i : Fin n, ((varMatchPerm (η := η) e ht σ₁ σ₂ M_suf hMinv i).val + 1) % n ≠ i.val := by
    intro i heq
    have hnx := hno_next (varMatchPerm (η := η) e ht σ₁ σ₂ M_suf hMinv i)
    rw [hinv] at hnx
    exact hnx heq.symm
  exact ⟨hinv, hno_fix, hno_next, hno_prev, hprop⟩

/-- Upper bound on independence in the 6-vertex + `t`-triangle-group prefix of `varMatchPerm`. -/
private theorem varMatchPerm_prefix_indep_le {r : ℕ} {η : Bool} {e t : ℕ} (hr : 1 ≤ r) (ht : 3 * t ≤ r)
    (he : e ≤ if η then 1 else 0) (σ₁ σ₂ : Equiv.Perm (Fin t))
    (M_suf : Fin (4 * (r - 3 * t)) → Fin (4 * (r - 3 * t)))
    (hMinv : ∀ x, M_suf (M_suf x) = x)
    (I : Finset (Vertex r η))
    (hI : Indep (cycleMatchingGraph (canonPos r η) (varMatchPerm (η := η) e ht σ₁ σ₂ M_suf hMinv)) I) :
    let b := if η then 6 else 0
    let cnt (lo hi : ℕ) := #{v ∈ I | lo ≤ ((canonPos r η).symm v).val ∧ ((canonPos r η).symm v).val < hi}
    cnt 0 b ≤ (if η then 3 else 0) - e ∧ cnt b (b + 12 * t) ≤ 4 * t := by
  dsimp only
  let b := if η then 6 else 0
  let n := 4 * r + b
  have hb_def : b = if η then 6 else 0 := rfl
  have hn_def : n = 4 * r + b := rfl
  have hb6 : b = 0 ∨ b = 6 := by cases η <;> simp [b]
  have hn_pos : 0 < n := by omega
  let σ := varMatchPerm (η := η) e ht σ₁ σ₂ M_suf hMinv
  let cnt (lo hi : ℕ) := #{v ∈ I | lo ≤ ((canonPos r η).symm v).val ∧ ((canonPos r η).symm v).val < hi}
  change cnt 0 b ≤ (if η then 3 else 0) - e ∧ cnt b (b + 12 * t) ≤ 4 * t
  have no_cyc : ∀ i : Fin (4 * r + if η then 6 else 0),
      ¬ (canonPos r η i ∈ I ∧
         canonPos r η ⟨(i.val + 1) % (4 * r + if η then 6 else 0), Nat.mod_lt _ (Fin.pos i)⟩ ∈ I) := by
    intro i ⟨h1, h2⟩
    have he_mem : cycleEdge (canonPos r η) i ∈ cycleMatchingGraph (canonPos r η) σ :=
      mem_union_left _ (mem_image_of_mem _ (mem_univ i))
    exact hI _ he_mem (insert_subset_iff.mpr ⟨h1, singleton_subset_iff.mpr h2⟩)
  have no_mat' : ∀ i : Fin (4 * r + if η then 6 else 0),
      ¬ (canonPos r η i ∈ I ∧ canonPos r η (σ i) ∈ I) := by
    intro i ⟨h1, h2⟩
    have he_mem : matchEdge (canonPos r η) σ i ∈ cycleMatchingGraph (canonPos r η) σ :=
      mem_union_right _ (mem_image_of_mem _ (mem_univ i))
    exact hI _ he_mem (insert_subset_iff.mpr ⟨h1, singleton_subset_iff.mpr h2⟩)
  have cnt_add : ∀ a c d, a ≤ c → c ≤ d → cnt a d = cnt a c + cnt c d := by
    intro a c d hac hcd
    dsimp only [cnt]
    have hdisj : Disjoint
        {v ∈ I | a ≤ ((canonPos r η).symm v).val ∧ ((canonPos r η).symm v).val < c}
        {v ∈ I | c ≤ ((canonPos r η).symm v).val ∧ ((canonPos r η).symm v).val < d} :=
      disjoint_left.mpr fun v h1 h2 => by
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    rw [← card_union_of_disjoint hdisj]
    congr 1; ext v; simp only [mem_union, mem_filter]; constructor
    · rintro ⟨hv, hlo, hhi⟩; by_cases h : ((canonPos r η).symm v).val < c
      · left; exact ⟨hv, hlo, h⟩
      · right; exact ⟨hv, by omega, hhi⟩
    · rintro (⟨hv, hlo, hhi⟩ | ⟨hv, hlo, hhi⟩) <;> exact ⟨hv, by omega, by omega⟩
  have pair_le : ∀ a, a + 2 ≤ n → cnt a (a + 2) ≤ 1 := by
    intro a ha
    refine card_le_one.mpr fun u hu v hv => ?_
    obtain ⟨huI, hulo, huhi⟩ := mem_filter.mp hu
    obtain ⟨hvI, hvlo, hvhi⟩ := mem_filter.mp hv
    by_contra hne
    have hne' : ((canonPos r η).symm u).val ≠ ((canonPos r η).symm v).val :=
      fun h => hne ((canonPos r η).symm.injective (Fin.ext h))
    have hpair : (((canonPos r η).symm u).val = a ∧ ((canonPos r η).symm v).val = a + 1) ∨
        (((canonPos r η).symm v).val = a ∧ ((canonPos r η).symm u).val = a + 1) := by omega
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hu_eq : canonPos r η ⟨a, by omega⟩ = u :=
        ((canonPos r η).symm_apply_eq.mp (Fin.ext h1)).symm
      have hv_eq : canonPos r η ⟨(a + 1) % n, Nat.mod_lt _ hn_pos⟩ = v :=
        ((canonPos r η).symm_apply_eq.mp (Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt (by omega : a + 1 < n)]; exact h2))).symm
      exact no_cyc ⟨a, by omega⟩ ⟨hu_eq ▸ huI, hv_eq ▸ hvI⟩
    · have hv_eq : canonPos r η ⟨a, by omega⟩ = v :=
        ((canonPos r η).symm_apply_eq.mp (Fin.ext h1)).symm
      have hu_eq : canonPos r η ⟨(a + 1) % n, Nat.mod_lt _ hn_pos⟩ = u :=
        ((canonPos r η).symm_apply_eq.mp (Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt (by omega : a + 1 < n)]; exact h2))).symm
      exact no_cyc ⟨a, by omega⟩ ⟨hv_eq ▸ hvI, hu_eq ▸ huI⟩
  have tri_le : ∀ (a : ℕ) (ha : a + 3 ≤ n), (σ ⟨a, by omega⟩).val = a + 2 → cnt a (a + 3) ≤ 1 := by
    intro a ha hsig
    refine card_le_one.mpr fun u hu v hv => ?_
    obtain ⟨huI, hulo, huhi⟩ := mem_filter.mp hu
    obtain ⟨hvI, hvlo, hvhi⟩ := mem_filter.mp hv
    by_contra hne
    have hne' : ((canonPos r η).symm u).val ≠ ((canonPos r η).symm v).val :=
      fun h => hne ((canonPos r η).symm.injective (Fin.ext h))
    have hcases : ∀ x y : Vertex r η, x ∈ I → y ∈ I →
        a ≤ ((canonPos r η).symm x).val → ((canonPos r η).symm x).val < ((canonPos r η).symm y).val →
        ((canonPos r η).symm y).val < a + 3 → False := by
      intro x y hxI hyI hlo hlt hhi
      have hxy : (((canonPos r η).symm x).val = a ∧ ((canonPos r η).symm y).val = a + 1) ∨
          (((canonPos r η).symm x).val = a + 1 ∧ ((canonPos r η).symm y).val = a + 2) ∨
          (((canonPos r η).symm x).val = a ∧ ((canonPos r η).symm y).val = a + 2) := by omega
      rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hx_eq : canonPos r η ⟨a, by omega⟩ = x :=
          ((canonPos r η).symm_apply_eq.mp (Fin.ext h1)).symm
        have hy_eq : canonPos r η ⟨(a + 1) % n, Nat.mod_lt _ hn_pos⟩ = y :=
          ((canonPos r η).symm_apply_eq.mp (Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt (by omega : a + 1 < n)]; exact h2))).symm
        exact no_cyc ⟨a, by omega⟩ ⟨hx_eq ▸ hxI, hy_eq ▸ hyI⟩
      · have hx_eq : canonPos r η ⟨a + 1, by omega⟩ = x :=
          ((canonPos r η).symm_apply_eq.mp (Fin.ext h1)).symm
        have hy_eq : canonPos r η ⟨(a + 1 + 1) % n, Nat.mod_lt _ hn_pos⟩ = y :=
          ((canonPos r η).symm_apply_eq.mp (Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt (by omega : a + 1 + 1 < n)]; exact h2))).symm
        exact no_cyc ⟨a + 1, by omega⟩ ⟨hx_eq ▸ hxI, hy_eq ▸ hyI⟩
      · have hx_eq : canonPos r η ⟨a, by omega⟩ = x :=
          ((canonPos r η).symm_apply_eq.mp (Fin.ext h1)).symm
        have hy_eq : canonPos r η (σ ⟨a, by omega⟩) = y :=
          ((canonPos r η).symm_apply_eq.mp (Fin.ext (by rw [hsig]; exact h2))).symm
        exact no_mat' ⟨a, by omega⟩ ⟨hx_eq ▸ hxI, hy_eq ▸ hyI⟩
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · exact hcases u v huI hvI hulo hlt hvhi
    · exact hcases v u hvI huI hvlo hgt huhi
  constructor
  · cases η
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_tsub]
      have hb0 : b = 0 := rfl
      rw [hb0]
      have : cnt 0 0 = 0 := by simp [cnt]
      omega
    · simp only [↓reduceIte] at he ⊢
      have hb6' : b = 6 := rfl
      rw [hb6']
      by_cases he0 : e = 0
      · rw [he0, Nat.sub_zero]
        have h1 := cnt_add 0 2 6 (by omega) (by omega)
        have h2 := cnt_add 2 4 6 (by omega) (by omega)
        have p1 := pair_le 0 (by omega)
        have p2 := pair_le 2 (by omega)
        have p3 := pair_le 4 (by omega)
        norm_num at p1 p2 p3
        omega
      · have he1 : e = 1 := by omega
        rw [he1]
        have h1 := cnt_add 0 3 6 (by omega) (by omega)
        have t1 : cnt 0 3 ≤ 1 := tri_le 0 (by omega) (by
          have h := varMatchFun_six (η := true) e ht σ₁ σ₂ M_suf ⟨0, by omega⟩ (by simp)
          change (varMatchFun r true e t ht σ₁ σ₂ M_suf ⟨0, by omega⟩).val = 2
          rw [h]; simp [sixMatch, he1])
        have t2 : cnt 3 6 ≤ 1 := tri_le 3 (by omega) (by
          have h := varMatchFun_six (η := true) e ht σ₁ σ₂ M_suf ⟨3, by omega⟩ (by simp)
          change (varMatchFun r true e t ht σ₁ σ₂ M_suf ⟨3, by omega⟩).val = 5
          rw [h]; simp [sixMatch, he1])
        omega
  · have htri_prefix : ∀ k ≤ t, cnt b (b + 12 * k) ≤ 4 * k := by
      intro k
      induction k with
      | zero => intro _; simp [cnt]
      | succ k ih =>
        intro hk
        have hsplit := cnt_add b (b + 12 * k) (b + 12 * (k + 1)) (by omega) (by omega)
        have hstep : cnt (b + 12 * k) (b + 12 * (k + 1)) ≤ 4 := by
          have s1 := cnt_add (b + 12 * k) (b + 12 * k + 3) (b + 12 * (k + 1)) (by omega) (by omega)
          have s2 := cnt_add (b + 12 * k + 3) (b + 12 * k + 6) (b + 12 * (k + 1)) (by omega) (by omega)
          have s3 := cnt_add (b + 12 * k + 6) (b + 12 * k + 9) (b + 12 * (k + 1)) (by omega) (by omega)
          have htri_at : ∀ (off : ℕ) (hoff : off = 0 ∨ off = 3 ∨ off = 6 ∨ off = 9),
              (σ ⟨b + 12 * k + off, by omega⟩).val = b + 12 * k + off + 2 := by
            intro off hoff
            have htri := varMatchFun_tri (η := η) e ht σ₁ σ₂ M_suf ⟨b + 12 * k + off, by omega⟩
              (by dsimp only [b]; omega) (by dsimp only [b]; omega)
            dsimp only at htri
            change (varMatchFun r η e t ht σ₁ σ₂ M_suf ⟨b + 12 * k + off, by omega⟩).val = _
            rw [htri]
            have hm : (b + 12 * k + off - if η then 6 else 0) % 12 = off := by
              rcases hoff with rfl | rfl | rfl | rfl <;> omega
            have hd : (b + 12 * k + off - if η then 6 else 0) / 12 = k := by
              rcases hoff with rfl | rfl | rfl | rfl <;> omega
            rcases hoff with rfl | rfl | rfl | rfl <;> (rw [hm]; simp only; rw [hd])
          have c1 := tri_le (b + 12 * k) (by omega) (by simpa using htri_at 0 (.inl rfl))
          have c2 := tri_le (b + 12 * k + 3) (by omega) (htri_at 3 (.inr (.inl rfl)))
          have c3 := tri_le (b + 12 * k + 6) (by omega) (htri_at 6 (.inr (.inr (.inl rfl))))
          have c4 := tri_le (b + 12 * k + 9) (by omega) (htri_at 9 (.inr (.inr (.inr rfl))))
          have h6 : b + 12 * k + 3 + 3 = b + 12 * k + 6 := by omega
          have h9 : b + 12 * k + 6 + 3 = b + 12 * k + 9 := by omega
          have h12 : b + 12 * k + 9 + 3 = b + 12 * (k + 1) := by omega
          rw [h6] at c2; rw [h9] at c3; rw [h12] at c4
          omega
        have := ih (by omega)
        omega
    exact htri_prefix t le_rfl

/-- Discrete intermediate value theorem on `Fin (R + 1)`. -/
private theorem discrete_ivt {R : ℕ} (f : Fin (R + 1) → ℕ) (target : ℕ)
    (hstart : target ≤ f ⟨0, Nat.zero_lt_succ R⟩)
    (hend : f ⟨R, Nat.lt_succ_self R⟩ ≤ target)
    (hstep : ∀ j : Fin R, f ⟨j.val, by omega⟩ ≤ f ⟨j.val + 1, by omega⟩ + 1) :
    ∃ j : Fin (R + 1), f j = target := by
  suffices h : ∀ k (hk : k ≤ R), (∃ j : Fin (R + 1), f j = target) ∨ target < f ⟨k, by omega⟩ by
    rcases h R le_rfl with hex | hgt
    · exact hex
    · omega
  intro k
  induction k with
  | zero =>
    intro _
    rcases eq_or_lt_of_le hstart with heq | hlt
    · exact .inl ⟨⟨0, Nat.zero_lt_succ R⟩, heq.symm⟩
    · exact .inr hlt
  | succ k ih =>
    intro hk
    rcases ih (by omega) with hex | hgt
    · exact .inl hex
    · have hs := hstep ⟨k, by omega⟩
      dsimp only at hs
      rcases le_or_gt (f ⟨k + 1, by omega⟩) target with hle | hlt
      · exact .inl ⟨⟨k + 1, by omega⟩, by omega⟩
      · exact .inr hlt

/-- Maximum independent set size of a graph `G` on `V`. -/
noncomputable def maxIndep {V : Type} [Fintype V] [DecidableEq V] (G : Finset (Finset V)) : ℕ :=
  (univ.filter (Indep G)).sup Finset.card

theorem indep_card_le_maxIndep {V : Type} [Fintype V] [DecidableEq V]
    {G : Finset (Finset V)} {I : Finset V} (hI : Indep G I) :
    I.card ≤ maxIndep G :=
  Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_univ I, hI⟩)

theorem exists_maxIndep {V : Type} [Fintype V] [DecidableEq V] {G : Finset (Finset V)}
    (hG : Graph G) :
    ∃ I : Finset V, Indep G I ∧ I.card = maxIndep G := by
  have hne : (univ.filter (Indep G)).Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_univ ∅, fun e he hsub => by
      have h2 := hG e he
      have h0 : e = ∅ := subset_empty.mp hsub
      rw [h0] at h2; simp at h2⟩⟩
  obtain ⟨I, hImem, hImax⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  exact ⟨I, (mem_filter.mp hImem).2, hImax.symm⟩

/-- Exact minimum vertex cover size predicate `τ(G) = k`. -/
def ExactCover {V : Type} [Fintype V] [DecidableEq V] (G : Finset (Finset V)) (k : ℕ) : Prop :=
  (∃ C, Cover G C ∧ C.card = k) ∧ (∀ C, Cover G C → k ≤ C.card)

theorem exactCover_iff_sub_maxIndep {V : Type} [Fintype V] [DecidableEq V]
    {G : Finset (Finset V)} (hG : Graph G) (k : ℕ) :
    ExactCover G k ↔ Fintype.card V - maxIndep G = k := by
  have hle : maxIndep G ≤ Fintype.card V := by
    obtain ⟨I, _, hI⟩ := exists_maxIndep hG
    rw [← hI]; exact card_le_univ I
  have hcov_to_indep : ∀ C : Finset V, Cover G C → Indep G (univ \ C) := by
    intro C hC e he hsub
    obtain ⟨v, hve, hvC⟩ := hC e he
    exact (mem_sdiff.mp (hsub hve)).2 hvC
  have hindep_to_cov : ∀ I : Finset V, Indep G I → Cover G (univ \ I) := by
    intro I hI e he
    by_contra hnone
    push Not at hnone
    apply hI e he
    intro v hve
    by_contra hvI
    exact hnone v hve (mem_sdiff.mpr ⟨mem_univ v, hvI⟩)
  constructor
  · rintro ⟨⟨C₀, hC₀cov, hC₀card⟩, hmin⟩
    have h1 : Fintype.card V - maxIndep G ≤ k := by
      have hle' := indep_card_le_maxIndep (hcov_to_indep C₀ hC₀cov)
      rw [card_sdiff_of_subset (subset_univ C₀), card_univ, hC₀card] at hle'
      omega
    have h2 : k ≤ Fintype.card V - maxIndep G := by
      obtain ⟨I₀, hI₀, hI₀c⟩ := exists_maxIndep hG
      have hcard0 : (univ \ I₀).card = Fintype.card V - maxIndep G := by
        rw [card_sdiff_of_subset (subset_univ I₀), card_univ, hI₀c]
      exact (hmin _ (hindep_to_cov I₀ hI₀)).trans_eq hcard0
    omega
  · intro heq
    obtain ⟨I₀, hI₀, hI₀c⟩ := exists_maxIndep hG
    refine ⟨⟨univ \ I₀, hindep_to_cov I₀ hI₀, ?_⟩, fun C hC => ?_⟩
    · rw [card_sdiff_of_subset (subset_univ I₀), card_univ, hI₀c, heq]
    · have hle' := indep_card_le_maxIndep (hcov_to_indep C hC)
      rw [card_sdiff_of_subset (subset_univ C), card_univ] at hle'
      have hCle : C.card ≤ Fintype.card V := card_le_univ C
      omega

/-- The family `Y` of connected, properly 4-coloured, simple cubic graphs on `Vertex r η`
of exact cover size `k = 2*r + (if η then 3 else 0) + d`. -/
noncomputable def familyY (r : ℕ) (η : Bool) (d : ℕ) : Finset (Finset (Finset (Vertex r η))) :=
  univ.filter fun G =>
    Graph G ∧ Prism.Connected G ∧ Proper G ∧ (∀ v, #{e ∈ G | v ∈ e} = 3) ∧
    ExactCover G (2 * r + (if η then 3 else 0) + d)

/-- The target lower-bound coefficient `B(n, d) = 3n/2 - (50/19) * max(0, d - n/25)`. -/
def B_bound (n d : ℕ) : ℝ :=
  (3 * (n : ℝ)) / 2 - (50 / 19 : ℝ) * max 0 ((d : ℝ) - (n : ℝ) / 25)

/-- Universal Stirling lower bound: `log (j!) ≥ j * log n - n` for ALL `j : ℕ` and `n ≥ 1`. -/
theorem log_factorial_ge (j n : ℕ) (hn : 1 ≤ n) :
    (j : ℝ) * Real.log n - (n : ℝ) ≤ Real.log (j.factorial : ℝ) := by
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  · have hjpos : (0 : ℝ) < j := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj)
    have hst := stirling_lower j
    have hlog_st : (j : ℝ) * Real.log j - (j : ℝ) ≤ Real.log (j.factorial : ℝ) := by
      have h1 : Real.log ((j : ℝ) ^ j / Real.exp j) ≤ Real.log (j.factorial : ℝ) :=
        Real.log_le_log (by positivity) hst
      rw [Real.log_div (by positivity) (Real.exp_ne_zero _), Real.log_pow, Real.log_exp] at h1
      exact h1
    have hdiv : Real.log ((n : ℝ) / j) ≤ (n : ℝ) / j - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hnpos hjpos)
    rw [Real.log_div hnpos.ne' hjpos.ne'] at hdiv
    have hmul : (j : ℝ) * (Real.log n - Real.log j) ≤ (n : ℝ) - (j : ℝ) := by
      have := mul_le_mul_of_nonneg_left hdiv hjpos.le
      have hcancel : (j : ℝ) * ((n : ℝ) / j - 1) = (n : ℝ) - (j : ℝ) := by field_simp
      linarith
    linarith

/-- All yes graphs containing the same labelled Hamiltonian cycle. -/
def fixedCycleY (r : ℕ) (η : Bool) (d : ℕ) :=
  (familyY r η d).filter fun G => ∀ i, cycleEdge (canonPos r η) i ∈ G

/-- `Y` meets every isomorphism class represented in `X`; permutations need
not preserve colours, and more than one representative is permitted. -/
def Represents {V : Type} [Fintype V] [DecidableEq V]
    (Y X : Finset (Finset (Finset V))) : Prop :=
  ∀ G ∈ X, ∃ H ∈ Y, ∃ e : Equiv.Perm V, H.image (Finset.image e) = G

private def touredY (r : ℕ) (η : Bool) (d : ℕ) :=
  (familyY r η d).filter fun G => ∃ H ∈ fixedCycleY r η d,
    ∃ e : Equiv.Perm (Vertex r η), H.image (Finset.image e) = G

private theorem touredY_pos {r d : ℕ} {η : Bool} (hr : 4 ≤ r)
    (hd : d < (4 * r + if η then 6 else 0) / 6) : 0 < (touredY r η d).card := by
  have hp := exactGraph_props hr hd.le
  have h : exactGraph hr hd.le ∈ familyY r η d := mem_filter.mpr
    ⟨mem_univ _, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, exactGraph_cover hr hd.le⟩
  refine card_pos.mpr ⟨_, mem_filter.mpr ⟨h, _, mem_filter.mpr ⟨h, fun i =>
    mem_union_left _ (mem_image_of_mem _ (mem_univ i))⟩, Equiv.refl _, ?_⟩⟩
  have hid : (Finset.image (id : Vertex r η → Vertex r η)) = id := by
    funext e
    exact Finset.image_id
  simp only [Equiv.coe_refl, hid, Finset.image_id]

set_option maxHeartbeats 4000000 in
/-- The counted graphs admit a relabelling onto the fixed cycle. -/
private theorem touredY_card_lower {r : ℕ} {η : Bool} {d : ℕ} (hr : 4 ≤ r)
    (hd : d < (4 * r + if η then 6 else 0) / 6) :
    let n := 4 * r + if η then 6 else 0
    B_bound n d * Real.logb 2 n - 80050 * (n : ℝ) ≤ Real.logb 2 ((touredY r η d).card : ℝ) := by
  set b := if η then 6 else 0
  set n := 4 * r + b
  have hb6 : b = 0 ∨ b = 6 := by cases η <;> simp [b]
  have hn_ge : 16 ≤ n := by omega
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  -- Step 1: Any set `M_set` of valid matchings on `canonPos r η` with exact cover size `2*r + 3*η + d`
  -- yields `(r!)^4 * M_set.card ≤ 3 * n * 2^n * (touredY r η d).card`.
  have hlift : ∀ M_set : Finset (Equiv.Perm (Fin n)),
      (∀ σ ∈ M_set, ValidMatching (canonPos r η) σ ∧
        ExactCover (cycleMatchingGraph (canonPos r η) σ) (2 * r + (if η then 3 else 0) + d)) →
      (r.factorial) ^ 4 * M_set.card ≤ 3 * n * 2 ^ n * (touredY r η d).card := by
    intro M_set hM
    let Perms := (univ : Finset (Fin 4 → Equiv.Perm (Fin r)))
    let build (p : (Fin 4 → Equiv.Perm (Fin r)) × Equiv.Perm (Fin n)) : Finset (Finset (Vertex r η)) :=
      cycleMatchingGraph ((canonPos r η).trans (permVertex p.1)) p.2
    have hbuild_mem : ∀ p ∈ Perms ×ˢ M_set, build p ∈ touredY r η d := by
      intro ⟨π, σ⟩ hp
      have hσ := hM σ (mem_product.mp hp).2
      have hvm : ValidMatching ((canonPos r η).trans (permVertex π)) σ :=
        ⟨hσ.1.involution, hσ.1.no_fix, hσ.1.no_next, hσ.1.no_prev, fun i => by
          simpa only [Equiv.trans_apply, colour_permVertex] using hσ.1.proper_match i⟩
      have hcyc_prop : ∀ i : Fin n,
          colour (((canonPos r η).trans (permVertex π)) i) ≠
          colour (((canonPos r η).trans (permVertex π)) ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
        intro i; simpa only [Equiv.trans_apply, colour_permVertex] using canonPos_cycle_proper (by omega : 1 ≤ r) i
      have hprops := cycleMatchingGraph_props (by omega : 3 ≤ n)
        ((canonPos r η).trans (permVertex π)) σ hcyc_prop hvm
      let f := permVertex (r := r) (η := η) π
      have hG_eq : build (π, σ) = (cycleMatchingGraph (canonPos r η) σ).image (Finset.image f) := by
        ext e
        simp only [build, cycleMatchingGraph, mem_union, mem_image, mem_univ, true_and,
          cycleEdge, matchEdge, Equiv.trans_apply]
        constructor
        · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
          · exact ⟨{canonPos r η i, canonPos r η ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩},
              .inl ⟨i, rfl⟩, by simp only [Finset.image_insert, Finset.image_singleton, f]; rfl⟩
          · exact ⟨{canonPos r η i, canonPos r η (σ i)}, .inr ⟨i, rfl⟩,
              by simp only [Finset.image_insert, Finset.image_singleton, f]⟩
        · rintro ⟨e', (⟨i, rfl⟩ | ⟨i, rfl⟩), rfl⟩
          · left; exact ⟨i, by simp only [Finset.image_insert, Finset.image_singleton, f]⟩
          · right; exact ⟨i, by simp only [Finset.image_insert, Finset.image_singleton, f]⟩
      have hcov_eq : ExactCover (build (π, σ)) (2 * r + (if η then 3 else 0) + d) := by
        have hcov_iff : ∀ C : Finset (Vertex r η),
            Cover (cycleMatchingGraph (canonPos r η) σ) C ↔ Cover (build (π, σ)) (C.image f) := by
          intro C
          rw [hG_eq]
          constructor
          · intro hC e he
            rcases mem_image.mp he with ⟨e', he', rfl⟩
            obtain ⟨v, hvC, hve'⟩ := hC e' he'
            exact ⟨f v, mem_image_of_mem f hvC, mem_image_of_mem f hve'⟩
          · intro hC e' he'
            obtain ⟨u, huC, hue⟩ := hC (e'.image f) (mem_image_of_mem _ he')
            rcases mem_image.mp huC with ⟨v, hvC, rfl⟩
            rcases mem_image.mp hue with ⟨w, hwe', hfw⟩
            exact ⟨v, hvC, (f.injective hfw) ▸ hwe'⟩
        refine ⟨?_, ?_⟩
        · obtain ⟨C, hCcov, hCcard⟩ := hσ.2.1
          exact ⟨C.image f, (hcov_iff C).mp hCcov, by rw [card_image_of_injective C f.injective, hCcard]⟩
        · intro C hCcov
          have hCeq : C = (C.image f.symm).image f := by
            ext v
            simp only [mem_image]
            constructor
            · intro hv; exact ⟨f.symm v, ⟨v, hv, rfl⟩, f.apply_symm_apply v⟩
            · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; simpa using hw
          have hcov' : Cover (cycleMatchingGraph (canonPos r η) σ) (C.image f.symm) :=
            (hcov_iff _).mpr (hCeq ▸ hCcov)
          have h1 := hσ.2.2 _ hcov'
          rwa [card_image_of_injective C f.symm.injective] at h1
      have hcan := cycleMatchingGraph_props (by omega : 3 ≤ n) (canonPos r η) σ
        (canonPos_cycle_proper (by omega)) hσ.1
      have hfixed : cycleMatchingGraph (canonPos r η) σ ∈ fixedCycleY r η d :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hcan.1, hcan.2.1, hcan.2.2.1,
          hcan.2.2.2, hσ.2⟩, fun i => mem_union_left _ (mem_image_of_mem _ (mem_univ i))⟩
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hprops.1, hprops.2.1, hprops.2.2.1,
        hprops.2.2.2, hcov_eq⟩, _, hfixed, f, hG_eq.symm⟩
    have hfibre : ∀ G ∈ touredY r η d,
        #{p ∈ Perms ×ˢ M_set | build p = G} ≤ 3 * n * 2 ^ n := by
      intro G hG
      obtain ⟨hG_gr, _, _, hG_cub, _⟩ := (mem_filter.mp (mem_filter.mp hG).1).2
      have hcardV : Fintype.card (Vertex r η) = n := card_vertex r η
      let Ham := univ.filter fun c : Fin n ≃ Vertex r η =>
        ∀ i : Fin n, ({c i, c ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩} : Finset (Vertex r η)) ∈ G
      have hHam_le : Ham.card ≤ 3 * n * 2 ^ n :=
        cubic_hamCycle_le hcardV G hG_gr hG_cub (by omega)
      refine (card_le_card_of_injOn
        (fun p => (canonPos r η).trans (permVertex p.1)) ?_ ?_).trans hHam_le
      · intro ⟨π, σ⟩ hp
        obtain ⟨_, hbuild⟩ := mem_filter.mp hp
        refine mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩
        rw [← hbuild]
        exact mem_union_left _ (mem_image.mpr ⟨i, mem_univ _, rfl⟩)
      · intro ⟨π₁, σ₁⟩ hp₁ ⟨π₂, σ₂⟩ hp₂ heq
        have hπ : π₁ = π₂ := by
          funext c; ext i
          have hval := congrFun (congrArg DFunLike.coe heq) ((canonPos r η).symm (Sum.inl (i, c)))
          simp only [Equiv.trans_apply, Equiv.apply_symm_apply, permVertex, Equiv.sumCongr_apply,
            Sum.map_inl, Equiv.coe_fn_mk, Sum.inl.injEq, Prod.mk.injEq] at hval
          exact congrArg Fin.val hval.1
        subst hπ
        have hG1 : build (π₁, σ₁) = G := (mem_filter.mp hp₁).2
        have hG2 : build (π₁, σ₂) = G := (mem_filter.mp hp₂).2
        have hvm1 := (hM σ₁ (mem_product.mp (mem_filter.mp hp₁).1).2).1
        have hvm2 := (hM σ₂ (mem_product.mp (mem_filter.mp hp₂).1).2).1
        have hσ : σ₁ = σ₂ := by
          ext i
          let pos := (canonPos r η).trans (permVertex π₁)
          have hmem : matchEdge pos σ₁ i ∈ build (π₁, σ₂) := by
            rw [hG2, ← hG1]
            exact mem_union_right _ (mem_image_of_mem _ (mem_univ i))
          rcases mem_union.mp hmem with hc | hm
          · rcases mem_image.mp hc with ⟨j, _, hj⟩
            have h1 : pos i ∈ cycleEdge pos j := hj ▸ mem_insert_self _ _
            have h2 : pos (σ₁ i) ∈ cycleEdge pos j := hj ▸ mem_insert_of_mem (mem_singleton_self _)
            simp only [cycleEdge, mem_insert, mem_singleton] at h1 h2
            rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
            · exact (hvm1.no_fix i (pos.injective (h2.trans h1.symm))).elim
            · have hij := pos.injective h1
              have hnext := pos.injective h2
              exact (hvm1.no_next i (by rw [hnext, ← hij])).elim
            · have hnext := pos.injective h1
              have hij := pos.injective h2
              exact (hvm1.no_prev i (by rw [hij]; exact congrArg Fin.val hnext.symm)).elim
            · exact (hvm1.no_fix i (pos.injective (h2.trans h1.symm))).elim
          · rcases mem_image.mp hm with ⟨j, _, hj⟩
            have h1 : pos i ∈ matchEdge pos σ₂ j := hj ▸ mem_insert_self _ _
            have h2 : pos (σ₁ i) ∈ matchEdge pos σ₂ j := hj ▸ mem_insert_of_mem (mem_singleton_self _)
            simp only [matchEdge, mem_insert, mem_singleton] at h1 h2
            rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
            · exact (hvm1.no_fix i (pos.injective (h2.trans h1.symm))).elim
            · rw [pos.injective h2, ← pos.injective h1]
            · rw [pos.injective h2, ← hvm2.involution j, ← pos.injective h1]
            · exact (hvm1.no_fix i (pos.injective (h2.trans h1.symm))).elim
        rw [hσ]
    have hPerms_card : Perms.card = (r.factorial) ^ 4 := by
      simp [Perms, Fintype.card_perm, Fintype.card_fin]
    calc (r.factorial) ^ 4 * M_set.card
        = (Perms ×ˢ M_set).card := by rw [card_product, hPerms_card]
      _ = ∑ G ∈ touredY r η d, #{p ∈ Perms ×ˢ M_set | build p = G} :=
          card_eq_sum_card_fiberwise hbuild_mem
      _ ≤ ∑ _G ∈ touredY r η d, 3 * n * 2 ^ n := sum_le_sum hfibre
      _ = 3 * n * 2 ^ n * (touredY r η d).card := by rw [sum_const, smul_eq_mul, mul_comm]
  -- Step 2: Construct `M_set` in the switching regime (`3 * t_raw + 30000 ≤ r`) or cutoff regime.
  let e := min (if η then 1 else 0) d
  let D₀ := d - e
  have he_le : e ≤ if η then 1 else 0 := Nat.min_le_left _ _
  have hD₀_le : D₀ ≤ (2 * r) / 3 := by
    cases η <;> simp_all [e, D₀] <;> omega
  let t_raw := if 25 * D₀ ≤ 4 * r then 0 else (25 * D₀ - 4 * r + 37) / 38
  by_cases hswitch : 3 * t_raw + 30000 ≤ r
  · -- Regime 1: Switching construction with `t = t_raw`, `R = r - 3 * t ≥ 30000`, `l = D₀ - 2 * t`.
    let t := t_raw
    let R := r - 3 * t
    let l := D₀ - 2 * t
    have ht_le : 3 * t ≤ r := by omega
    have hR30k : 30000 ≤ R := by omega
    have h2t_le : 2 * t ≤ D₀ := by
      by_cases h0 : 25 * D₀ ≤ 4 * r
      · simp [t, t_raw, h0]
      · have ht_def : t = (25 * D₀ - 4 * r + 37) / 38 := by simp [t, t_raw, h0]
        omega
    have hl_le : 25 * l ≤ 4 * R := by
      by_cases h0 : 25 * D₀ ≤ 4 * r
      · have ht0 : t = 0 := by simp [t, t_raw, h0]
        omega
      · have ht_def : t = (25 * D₀ - 4 * r + 37) / 38 := by simp [t, t_raw, h0]
        omega
    let GoodH : Finset (SwitchHist R) := univ.filter fun h =>
      h.2.1 * h.1⁻¹ ∈ derangements R ∧
      h.2.2.2 * h.2.2.1⁻¹ ∈ derangements R ∧
      ¬ ∃ I : Finset (Fin (4 * R)),
        CycleIndep R I ∧ I.card = 2 * R - l ∧
        ∀ x ∈ I, switchMatch h ⟨R, Nat.lt_succ_self R⟩ x ∉ I
    have hGoodH_card : (R.factorial) ^ 4 ≤ 18 * GoodH.card := by
      let Init := univ.filter fun h : SwitchHist R =>
        h.2.1 * h.1⁻¹ ∈ derangements R ∧ h.2.2.2 * h.2.2.1⁻¹ ∈ derangements R
      let Bad := univ.filter fun h : SwitchHist R =>
        ∃ I : Finset (Fin (4 * R)),
          CycleIndep R I ∧ I.card = 2 * R - l ∧
          ∀ x ∈ I, switchMatch h ⟨R, Nat.lt_succ_self R⟩ x ∉ I
      have hInit_card : Init.card = (R.factorial * (derangements R).card) ^ 2 := by
        have hbij : Init.card =
            (((univ : Finset (Equiv.Perm (Fin R))) ×ˢ derangements R) ×ˢ
             ((univ : Finset (Equiv.Perm (Fin R))) ×ˢ derangements R)).card := by
          refine card_bij (fun h _ => ((h.1, h.2.1 * h.1⁻¹), (h.2.2.1, h.2.2.2 * h.2.2.1⁻¹)))
            ?_ ?_ ?_
          · intro h hh
            obtain ⟨h1, h2⟩ := (mem_filter.mp hh).2
            exact mem_product.mpr ⟨mem_product.mpr ⟨mem_univ _, h1⟩, mem_product.mpr ⟨mem_univ _, h2⟩⟩
          · rintro ⟨a1, b1, c1, d1⟩ _ ⟨a2, b2, c2, d2⟩ _ heq
            simp only [Prod.mk.injEq] at heq
            rcases heq with ⟨⟨rfl, hb⟩, ⟨rfl, hd⟩⟩
            rw [mul_right_cancel hb, mul_right_cancel hd]
          · rintro ⟨⟨a, s1⟩, ⟨c, s2⟩⟩ hmem
            refine ⟨(a, s1 * a, c, s2 * c), mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, ?_⟩
            · simpa [mul_assoc] using (mem_product.mp (mem_product.mp hmem).1).2
            · simpa [mul_assoc] using (mem_product.mp (mem_product.mp hmem).2).2
            · simp [mul_assoc]
        rw [hbij, card_product, card_product, card_univ, Fintype.card_perm,
          Fintype.card_fin, sq]
      have hder := derangement_card_ge (by omega : 2 ≤ R)
      have hInit_ge : (R.factorial) ^ 4 ≤ 9 * Init.card := by
        rw [hInit_card]
        have h1 : (R.factorial * R.factorial) ^ 2 ≤ (R.factorial * (3 * (derangements R).card)) ^ 2 :=
          Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hder) 2
        have h2 : (R.factorial * R.factorial) ^ 2 = (R.factorial) ^ 4 := by ring
        have h3 : (R.factorial * (3 * (derangements R).card)) ^ 2 =
            9 * (R.factorial * (derangements R).card) ^ 2 := by ring
        omega
      have hBad_le : 18 * Bad.card ≤ (R.factorial) ^ 4 := switching_final_bad_le hR30k hl_le
      have hsub : Init \ Bad ⊆ GoodH := fun h hh => by
        obtain ⟨hi, hnb⟩ := mem_sdiff.mp hh
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.1, (mem_filter.mp hi).2.2,
          fun hex => hnb (mem_filter.mpr ⟨mem_univ _, hex⟩)⟩
      have hdiff : Init.card - Bad.card ≤ GoodH.card :=
        (le_card_sdiff Bad Init).trans (card_le_card hsub)
      omega
    have hexists_j : ∀ (σ₁ σ₂ : Equiv.Perm (Fin t)) (h : SwitchHist R), h ∈ GoodH →
        ∃ j : Fin (R + 1),
          let M := varMatchPerm e ht_le σ₁ σ₂ (switchMatch h j) (switchMatch_inv h j)
          ValidMatching (canonPos r η) M ∧
          ExactCover (cycleMatchingGraph (canonPos r η) M) (2 * r + (if η then 3 else 0) + d) := by
      intro σ₁ σ₂ h hh
      obtain ⟨hAB, hCD, hnoBad⟩ := (mem_filter.mp hh).2
      let M_j (j : Fin (R + 1)) : Equiv.Perm (Fin n) :=
        varMatchPerm (η := η) e ht_le σ₁ σ₂ (switchMatch h j) (switchMatch_inv h j)
      let f (j : Fin (R + 1)) : ℕ :=
        maxIndep (cycleMatchingGraph (canonPos r η) (M_j j))
      let target := 2 * r + (if η then 3 else 0) - d
      have hval_j : ∀ j : Fin (R + 1), ValidMatching (canonPos r η) (M_j j) := fun j =>
        varMatchPerm_valid (by omega) ht_le σ₁ σ₂ (switchMatch h j)
          (switchMatch_inv h j) (switchMatch_proper h j)
          (switchMatch_avoids_cycle h j hAB hCD) (Or.inr (by omega))
      have hstart : target ≤ f ⟨0, Nat.zero_lt_succ R⟩ := by
        let S6 : Finset (Fin n) :=
          if η then
            if e = 0 then {⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩}
            else {⟨0, by omega⟩, ⟨3, by omega⟩}
          else ∅
        let Stri : Finset (Fin n) := univ.filter fun i =>
          b ≤ i.val ∧ i.val < b + 12 * t ∧ (i.val - b) % 3 = 0
        let Ssuf : Finset (Fin n) := univ.filter fun i =>
          b + 12 * t ≤ i.val ∧ (i.val - b - 12 * t) % 2 = 0
        let I0 : Finset (Vertex r η) := (S6 ∪ Stri ∪ Ssuf).image (canonPos r η)
        have hI0_ind : Indep (cycleMatchingGraph (canonPos r η) (M_j ⟨0, Nat.zero_lt_succ R⟩)) I0 := by
          intro edge hedge hsub
          have hmem : ∀ x : Fin n, canonPos r η x ∈ I0 ↔ x ∈ S6 ∪ Stri ∪ Ssuf := fun x => by
            simp only [I0, mem_image]
            exact ⟨fun ⟨y, hy, hxy⟩ => ((canonPos r η).injective hxy) ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
          rcases mem_union.mp hedge with hc | hm
          · rcases mem_image.mp hc with ⟨i, _, rfl⟩
            have hboth : i ∈ S6 ∪ Stri ∪ Ssuf ∧
                (⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) ∈ S6 ∪ Stri ∪ Ssuf :=
              ⟨(hmem _).mp (hsub (by simp [cycleEdge])),
               (hmem _).mp (hsub (by simp [cycleEdge]; right; rfl))⟩
            have hS6_lt : ∀ x ∈ S6, x.val < b ∧ x.val ≠ b - 1 := by
              intro x hx
              cases η
              · simp [S6] at hx
              · simp only [S6, b, ite_true] at hx ⊢
                by_cases he0 : e = 0
                · simp only [ite_eq_left he0, mem_insert, mem_singleton] at hx
                  rcases hx with rfl | rfl | rfl <;> exact ⟨by dsimp only; omega, by dsimp only; omega⟩
                · simp only [ite_eq_right he0, mem_insert, mem_singleton] at hx
                  rcases hx with rfl | rfl <;> exact ⟨by dsimp only; omega, by dsimp only; omega⟩
            have hnot_last : ∀ x ∈ S6 ∪ Stri ∪ Ssuf,
                (x.val < b → x.val ≠ b - 1) ∧
                (b ≤ x.val → x.val < b + 12 * t → (x.val - b) % 3 = 0) ∧
                (b + 12 * t ≤ x.val → (x.val - b - 12 * t) % 2 = 0) := by
              intro x hx
              simp only [mem_union, Stri, Ssuf, mem_filter, mem_univ, true_and] at hx
              rcases hx with (hx | hx) | hx
              · have := hS6_lt x hx; exact ⟨fun _ => this.2, by omega, by omega⟩
              · exact ⟨by omega, fun _ _ => hx.2.2, by omega⟩
              · exact ⟨by omega, by omega, fun _ => hx.2⟩
            obtain ⟨h1, h2⟩ := hboth
            have hp1 := hnot_last i h1
            have hp2 := hnot_last ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ h2
            by_cases hwrap : i.val + 1 < n
            · dsimp only at hp2; simp only [Nat.mod_eq_of_lt hwrap] at hp2
              by_cases hb1 : i.val < b
              · by_cases hb2 : i.val + 1 < b
                · have h1' : i ∈ S6 := by
                    simp only [mem_union, Stri, Ssuf, mem_filter, mem_univ, true_and] at h1
                    rcases h1 with (h1 | h1) | h1 <;> (try exact h1) <;> omega
                  have h2' : (⟨i.val + 1, by omega⟩ : Fin n) ∈ S6 := by
                    simp only [mem_union, Stri, Ssuf, mem_filter, mem_univ, true_and] at h2
                    rcases h2 with (h2 | h2) | h2
                    · convert h2 using 1; exact Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt hwrap])
                    · rw [Nat.mod_eq_of_lt hwrap] at h2; omega
                    · rw [Nat.mod_eq_of_lt hwrap] at h2; omega
                  cases η
                  · simp [S6] at h1'
                  · simp only [S6, ite_true] at h1' h2'
                    by_cases he0 : e = 0
                    · simp only [ite_eq_left he0, mem_insert, mem_singleton] at h1' h2'
                      rcases h1' with h1' | h1' | h1' <;> rcases h2' with h2' | h2' | h2' <;>
                        (have := congrArg Fin.val h1'; have := congrArg Fin.val h2'; dsimp only at *; omega)
                    · simp only [ite_eq_right he0, mem_insert, mem_singleton] at h1' h2'
                      rcases h1' with h1' | h1' <;> rcases h2' with h2' | h2' <;>
                        (have := congrArg Fin.val h1'; have := congrArg Fin.val h2'; dsimp only at *; omega)
                · omega
              · by_cases ht1 : i.val < b + 12 * t
                · have := hp1.2.1 (by omega) ht1
                  by_cases ht2 : i.val + 1 < b + 12 * t
                  · have := hp2.2.1 (by omega) ht2; omega
                  · omega
                · have := hp1.2.2 (by omega); have := hp2.2.2 (by omega); omega
            · have := hp1.2.2 (by omega); omega
          · rcases mem_image.mp hm with ⟨i, _, rfl⟩
            let σ0 := M_j ⟨0, Nat.zero_lt_succ R⟩
            have hboth : i ∈ S6 ∪ Stri ∪ Ssuf ∧ σ0 i ∈ S6 ∪ Stri ∪ Ssuf :=
              ⟨(hmem _).mp (hsub (by simp [matchEdge])),
               (hmem _).mp (hsub (by simp [matchEdge]; right; rfl))⟩
            obtain ⟨h1, h2⟩ := hboth
            have hS6_lt : ∀ x ∈ S6, x.val < b := by
              intro x hx
              cases η
              · simp [S6] at hx
              · simp only [S6, b, ite_true] at hx ⊢
                by_cases he0 : e = 0
                · simp only [ite_eq_left he0, mem_insert, mem_singleton] at hx
                  rcases hx with rfl | rfl | rfl <;> (dsimp only; omega)
                · simp only [ite_eq_right he0, mem_insert, mem_singleton] at hx
                  rcases hx with rfl | rfl <;> (dsimp only; omega)
            have hb_eq' : (if η then 6 else 0) = b := rfl
            by_cases hb1 : i.val < b
            · have h1' : i ∈ S6 := by
                simp only [mem_union, Stri, Ssuf, mem_filter, mem_univ, true_and] at h1
                rcases h1 with (h1 | h1) | h1 <;> (try exact h1) <;> omega
              have hval2 : (σ0 i).val = sixMatch e i.val := by
                exact varMatchFun_six (η := η) e ht_le σ₁ σ₂ (switchMatch h ⟨0, Nat.zero_lt_succ R⟩) i hb1
              have h2lt : (σ0 i).val < b := by
                rw [hval2]
                cases η
                · simp [b] at hb1
                · exact sixMatch_lt hb1
              have h2' : σ0 i ∈ S6 := by
                simp only [mem_union, Stri, Ssuf, mem_filter, mem_univ, true_and] at h2
                rcases h2 with (h2 | h2) | h2 <;> (try exact h2) <;> omega
              cases η
              · simp [S6] at h1'
              · simp only [S6, ite_true] at h1' h2'
                by_cases he0 : e = 0
                · simp only [ite_eq_left he0, mem_insert, mem_singleton] at h1' h2'
                  rcases h1' with rfl | rfl | rfl <;> rcases h2' with h2' | h2' | h2' <;>
                    (have := congrArg Fin.val h2'; rw [hval2] at this; simp [sixMatch, he0] at this)
                · simp only [ite_eq_right he0, mem_insert, mem_singleton] at h1' h2'
                  rcases h1' with rfl | rfl <;> rcases h2' with h2' | h2' <;>
                    (have := congrArg Fin.val h2'; rw [hval2] at this; simp [sixMatch, he0] at this)
            · by_cases ht1 : i.val < b + 12 * t
              · have hm1 : (i.val - b) % 3 = 0 := by
                  simp only [mem_union, Stri, Ssuf, mem_filter, mem_univ, true_and] at h1
                  rcases h1 with (h1 | h1) | h1
                  · have := hS6_lt i h1; omega
                  · exact h1.2.2
                  · omega
                have h2tri : b ≤ (σ0 i).val ∧ (σ0 i).val < b + 12 * t ∧ ((σ0 i).val - b) % 3 = 2 := by
                  have htri := varMatchFun_tri (η := η) e ht_le σ₁ σ₂
                    (switchMatch h ⟨0, Nat.zero_lt_succ R⟩) i hb1 (by omega)
                  dsimp only at htri; simp only [hb_eq'] at htri
                  change (σ0 i).val = _ at htri
                  have hdm := Nat.div_add_mod (i.val - b) 12
                  have hq : (i.val - b) / 12 < t := by omega
                  set k := (i.val - b) % 12
                  have hk : k = 0 ∨ k = 3 ∨ k = 6 ∨ k = 9 := by omega
                  have hsub_add : ∀ x c : ℕ, b + 12 * x + c - b = 12 * x + c := fun x c => by omega
                  rcases hk with hk | hk | hk | hk <;>
                    (rw [hk] at htri; simp only at htri; rw [htri];
                      refine ⟨Nat.le_trans (Nat.le_add_right b _) (Nat.le_add_right _ _),
                        by rw [add_assoc]; exact Nat.add_lt_add_left (by omega) b,
                        by rw [hsub_add]; omega⟩)
                simp only [mem_union, Stri, Ssuf, mem_filter, mem_univ, true_and] at h2
                rcases h2 with (h2 | h2) | h2
                · have := hS6_lt (σ0 i) h2; omega
                · omega
                · omega
              · have hm1 : (i.val - b - 12 * t) % 2 = 0 := by
                  simp only [mem_union, Stri, Ssuf, mem_filter, mem_univ, true_and] at h1
                  rcases h1 with (h1 | h1) | h1
                  · have := hS6_lt i h1; omega
                  · omega
                  · exact h1.2
                have h2suf : b + 12 * t ≤ (σ0 i).val ∧ ((σ0 i).val - b - 12 * t) % 2 = 1 := by
                  have hsuf := varMatchFun_suf (η := η) e ht_le σ₁ σ₂
                    (switchMatch h ⟨0, Nat.zero_lt_succ R⟩) i hb1 (by omega)
                  dsimp only at hsuf; simp only [hb_eq'] at hsuf
                  change (σ0 i).val = _ at hsuf
                  rw [hsuf]
                  refine ⟨by omega, ?_⟩
                  have hsub : b + 12 * t + (switchMatch h ⟨0, Nat.zero_lt_succ R⟩
                      ⟨i.val - b - 12 * t, by omega⟩).val - b - 12 * t =
                      (switchMatch h ⟨0, Nat.zero_lt_succ R⟩ ⟨i.val - b - 12 * t, by omega⟩).val := by omega
                  rw [hsub]
                  let idx : Fin R := ⟨(i.val - b - 12 * t) / 4, by omega⟩
                  have hm4 : (i.val - b - 12 * t) % 4 = 0 ∨ (i.val - b - 12 * t) % 4 = 2 := by omega
                  rcases hm4 with hm4 | hm4
                  · have hx : (⟨i.val - b - 12 * t, by omega⟩ : Fin (4 * R)) = ⟨4 * idx.val, by omega⟩ :=
                      Fin.ext (by dsimp only [idx]; omega)
                    rw [hx, switchMatch_0, ite_eq_right (Nat.not_lt_zero _)]; dsimp only; omega
                  · have hx : (⟨i.val - b - 12 * t, by omega⟩ : Fin (4 * R)) = ⟨4 * idx.val + 2, by omega⟩ :=
                      Fin.ext (by dsimp only [idx]; omega)
                    rw [hx, switchMatch_2, ite_eq_right (Nat.not_lt_zero _)]; dsimp only; omega
                simp only [mem_union, Stri, Ssuf, mem_filter, mem_univ, true_and] at h2
                rcases h2 with (h2 | h2) | h2
                · have := hS6_lt (σ0 i) h2; omega
                · omega
                · omega
        have hI0_card : I0.card = ((if η then 3 else 0) - e) + 4 * t + 2 * R := by
          rw [card_image_of_injective _ (canonPos r η).injective]
          have hS6_lt : ∀ x ∈ S6, x.val < b := by
            intro x hx
            cases η
            · simp [S6] at hx
            · simp only [S6, ite_true] at hx
              have hb6' : b = 6 := rfl
              rw [hb6']
              by_cases he0 : e = 0
              · simp only [ite_eq_left he0, mem_insert, mem_singleton] at hx
                rcases hx with rfl | rfl | rfl <;> (dsimp only; omega)
              · simp only [ite_eq_right he0, mem_insert, mem_singleton] at hx
                rcases hx with rfl | rfl <;> (dsimp only; omega)
          have hd1 : Disjoint S6 Stri := disjoint_left.mpr fun x h1 h2 => by
            have := (mem_filter.mp h2).2.1; have := hS6_lt x h1; omega
          have hd2 : Disjoint (S6 ∪ Stri) Ssuf := disjoint_left.mpr fun x h1 h2 => by
            have := (mem_filter.mp h2).2.1
            rcases mem_union.mp h1 with h1 | h1
            · have := hS6_lt x h1; omega
            · have := (mem_filter.mp h1).2.2.1; omega
          rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1]
          have hS6c : S6.card = (if η then 3 else 0) - e := by
            cases η
            · simp [S6]
            · simp only [S6, ite_true]
              by_cases he0 : e = 0
              · rw [ite_eq_left he0, he0, Nat.sub_zero,
                  card_insert_of_notMem (by simp [Fin.ext_iff]),
                  card_insert_of_notMem (by simp [Fin.ext_iff]), card_singleton]
              · simp only [ite_true] at he_le
                have he1 : e = 1 := by omega
                rw [ite_eq_right he0, he1,
                  card_insert_of_notMem (by simp [Fin.ext_iff]), card_singleton]
          have hStric : Stri.card = 4 * t := by
            have hbij : Stri.card = (univ : Finset (Fin (4 * t))).card := by
              refine card_bij (fun x hx => ⟨(x.val - b) / 3, by have := (mem_filter.mp hx).2; omega⟩) ?_ ?_ ?_
              · intro _ _; exact mem_univ _
              · intro x hx y hy heq
                have := (mem_filter.mp hx).2; have := (mem_filter.mp hy).2
                have hv := congrArg Fin.val heq; dsimp only at hv; exact Fin.ext (by omega)
              · intro k _
                refine ⟨⟨b + 3 * k.val, by omega⟩,
                  mem_filter.mpr ⟨mem_univ _, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩,
                  Fin.ext (by dsimp only; omega)⟩
            simpa using hbij
          have hSsufc : Ssuf.card = 2 * R := by
            have hbij : Ssuf.card = (univ : Finset (Fin (2 * R))).card := by
              refine card_bij (fun x hx => ⟨(x.val - b - 12 * t) / 2, by have := (mem_filter.mp hx).2; omega⟩) ?_ ?_ ?_
              · intro _ _; exact mem_univ _
              · intro x hx y hy heq
                have := (mem_filter.mp hx).2; have := (mem_filter.mp hy).2
                have hv := congrArg Fin.val heq; dsimp only at hv; exact Fin.ext (by omega)
              · intro k _
                refine ⟨⟨b + 12 * t + 2 * k.val, by omega⟩,
                  mem_filter.mpr ⟨mem_univ _, by dsimp only; omega, by dsimp only; omega⟩,
                  Fin.ext (by dsimp only; omega)⟩
            simpa using hbij
          rw [hS6c, hStric, hSsufc]
        have hle := indep_card_le_maxIndep hI0_ind
        change I0.card ≤ f ⟨0, Nat.zero_lt_succ R⟩ at hle
        cases η <;> simp_all [b, target, D₀, e, l, R] <;> omega
      have hend : f ⟨R, Nat.lt_succ_self R⟩ ≤ target := by
        have hGR : Graph (cycleMatchingGraph (canonPos r η) (M_j ⟨R, Nat.lt_succ_self R⟩)) :=
          (cycleMatchingGraph_props (by omega : 3 ≤ n) (canonPos r η) _
            (canonPos_cycle_proper (by omega : 1 ≤ r)) (hval_j ⟨R, Nat.lt_succ_self R⟩)).1
        obtain ⟨I, hI, hIc⟩ := exists_maxIndep hGR
        have hpref := varMatchPerm_prefix_indep_le (by omega) ht_le he_le σ₁ σ₂
          (switchMatch h ⟨R, Nat.lt_succ_self R⟩) (switchMatch_inv h ⟨R, Nat.lt_succ_self R⟩) I hI
        let I_suf : Finset (Fin (4 * R)) :=
          univ.filter fun x => canonPos r η ⟨b + 12 * t + x.val, by omega⟩ ∈ I
        have hI_split : I.card =
            #{v ∈ I | 0 ≤ ((canonPos r η).symm v).val ∧ ((canonPos r η).symm v).val < b} +
            #{v ∈ I | b ≤ ((canonPos r η).symm v).val ∧ ((canonPos r η).symm v).val < b + 12 * t} +
            I_suf.card := by
          have hsuf_eq : I_suf.card =
              #{v ∈ I | b + 12 * t ≤ ((canonPos r η).symm v).val ∧ ((canonPos r η).symm v).val < n} := by
            refine card_bij (fun x _ => canonPos r η ⟨b + 12 * t + x.val, by omega⟩) ?_ ?_ ?_
            · intro x hx
              refine mem_filter.mpr ⟨(mem_filter.mp hx).2, ?_, ?_⟩ <;>
                (rw [Equiv.symm_apply_apply]; dsimp only; omega)
            · intro x _ y _ heq
              have := congrArg Fin.val ((canonPos r η).injective heq); dsimp only at this
              exact Fin.ext (by omega)
            · intro v hv
              obtain ⟨hvI, hlo, hhi⟩ := mem_filter.mp hv
              refine ⟨⟨((canonPos r η).symm v).val - b - 12 * t, by omega⟩,
                mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
              · convert hvI using 1
                have heq : (⟨b + 12 * t + (((canonPos r η).symm v).val - b - 12 * t), by omega⟩ : Fin n) =
                    (canonPos r η).symm v := Fin.ext (by dsimp only; omega)
                rw [heq, Equiv.apply_symm_apply]
              · have heq : (⟨b + 12 * t + (((canonPos r η).symm v).val - b - 12 * t), by omega⟩ : Fin n) =
                    (canonPos r η).symm v := Fin.ext (by dsimp only; omega)
                rw [heq, Equiv.apply_symm_apply]
          rw [hsuf_eq]
          let A1 := {v ∈ I | 0 ≤ ((canonPos r η).symm v).val ∧ ((canonPos r η).symm v).val < b}
          let A2 := {v ∈ I | b ≤ ((canonPos r η).symm v).val ∧ ((canonPos r η).symm v).val < b + 12 * t}
          let A3 := {v ∈ I | b + 12 * t ≤ ((canonPos r η).symm v).val ∧ ((canonPos r η).symm v).val < n}
          have hd12 : Disjoint A1 A2 := disjoint_left.mpr fun v h1 h2 => by
            have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
          have hd123 : Disjoint (A1 ∪ A2) A3 := disjoint_left.mpr fun v h1 h2 => by
            have h2' := (mem_filter.mp h2).2
            rcases mem_union.mp h1 with h1 | h1 <;> (have := (mem_filter.mp h1).2; omega)
          rw [← card_union_of_disjoint hd12, ← card_union_of_disjoint hd123]
          congr 1; ext v; simp only [A1, A2, A3, mem_union, mem_filter]
          constructor
          · intro hv
            have hlt := ((canonPos r η).symm v).isLt
            by_cases h1 : ((canonPos r η).symm v).val < b
            · left; left; exact ⟨hv, Nat.zero_le _, h1⟩
            · by_cases h2 : ((canonPos r η).symm v).val < b + 12 * t
              · left; right; exact ⟨hv, by omega, h2⟩
              · right; exact ⟨hv, by omega, hlt⟩
          · rintro ((⟨hv, _, _⟩ | ⟨hv, _, _⟩) | ⟨hv, _, _⟩) <;> exact hv
        have hsuf_le : I_suf.card ≤ 2 * R - l := by
          by_contra hgt
          push Not at hgt
          let J0 : Finset (Fin (4 * R)) := I_suf.erase ⟨0, by omega⟩
          have hJ0_card : 2 * R - l ≤ J0.card := by
            dsimp only [J0]
            by_cases h0 : (⟨0, by omega⟩ : Fin (4 * R)) ∈ I_suf
            · have := card_erase_add_one h0; omega
            · rw [erase_eq_of_notMem h0]; omega
          obtain ⟨J, hJJ0, hJcard⟩ := exists_subset_card_eq hJ0_card
          have hJsub : J ⊆ I_suf := hJJ0.trans (erase_subset _ _)
          have hJcyc : CycleIndep R J := by
            intro x ⟨hxJ, hx1J⟩
            by_cases hwrap : x.val + 1 < 4 * R
            · have hxI : canonPos r η ⟨b + 12 * t + x.val, by omega⟩ ∈ I :=
                (mem_filter.mp (hJsub hxJ)).2
              have hx1I : canonPos r η ⟨b + 12 * t + x.val + 1, by omega⟩ ∈ I := by
                have := (mem_filter.mp (hJsub hx1J)).2
                convert this using 2; exact Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt hwrap]; omega)
              have he_mem : cycleEdge (canonPos r η) ⟨b + 12 * t + x.val, by omega⟩ ∈
                  cycleMatchingGraph (canonPos r η) (M_j ⟨R, Nat.lt_succ_self R⟩) :=
                mem_union_left _ (mem_image_of_mem _ (mem_univ _))
              refine hI _ he_mem (insert_subset_iff.mpr ⟨hxI, singleton_subset_iff.mpr ?_⟩)
              convert hx1I using 2
              exact Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt (by omega : b + 12 * t + x.val + 1 < n)])
            · have h0mem : (⟨0, by omega⟩ : Fin (4 * R)) ∈ J := by
                convert hx1J using 1
                exact Fin.ext (by dsimp only; rw [show x.val + 1 = 4 * R by omega, Nat.mod_self])
              exact (notMem_erase _ _) (hJJ0 h0mem)
          have hJav : ∀ x ∈ J, switchMatch h ⟨R, Nat.lt_succ_self R⟩ x ∉ J := by
            intro x hxJ hmxJ
            have hxI := (mem_filter.mp (hJsub hxJ)).2
            have hmxI := (mem_filter.mp (hJsub hmxJ)).2
            let i : Fin n := ⟨b + 12 * t + x.val, by omega⟩
            have hsig : M_j ⟨R, Nat.lt_succ_self R⟩ i =
                ⟨b + 12 * t + (switchMatch h ⟨R, Nat.lt_succ_self R⟩ x).val, by omega⟩ := by
              apply Fin.ext
              have hsuf := varMatchFun_suf (η := η) e ht_le σ₁ σ₂ (switchMatch h ⟨R, Nat.lt_succ_self R⟩) i
                (by dsimp only [i, b]; omega) (by dsimp only [i, b]; omega)
              dsimp only at hsuf
              have hb_eq' : (if η then 6 else 0) = b := rfl
              simp only [hb_eq'] at hsuf
              change (varMatchFun r η e t ht_le σ₁ σ₂ _ i).val = _
              rw [hsuf]
              have hx : (⟨i.val - b - 12 * t, by omega⟩ : Fin (4 * R)) = x := Fin.ext (by dsimp only [i]; omega)
              rw [hx]
            have he_mem : matchEdge (canonPos r η) (M_j ⟨R, Nat.lt_succ_self R⟩) i ∈
                cycleMatchingGraph (canonPos r η) (M_j ⟨R, Nat.lt_succ_self R⟩) :=
              mem_union_right _ (mem_image_of_mem _ (mem_univ i))
            exact hI _ he_mem (insert_subset_iff.mpr ⟨hxI, singleton_subset_iff.mpr (by rw [hsig]; exact hmxI)⟩)
          exact hnoBad ⟨J, hJcyc, hJcard, hJav⟩
        change I.card = f ⟨R, Nat.lt_succ_self R⟩ at hIc
        rw [← hIc, hI_split]
        cases η <;> simp_all [b, target, D₀, e, l, R] <;> omega
      have hstep : ∀ j : Fin R, f ⟨j.val, by omega⟩ ≤ f ⟨j.val + 1, by omega⟩ + 1 := by
        intro j
        have hGj : Graph (cycleMatchingGraph (canonPos r η) (M_j ⟨j.val, by omega⟩)) :=
          (cycleMatchingGraph_props (by omega : 3 ≤ n) (canonPos r η) _
            (canonPos_cycle_proper (by omega : 1 ≤ r)) (hval_j ⟨j.val, by omega⟩)).1
        have hGj1 : Graph (cycleMatchingGraph (canonPos r η) (M_j ⟨j.val + 1, by omega⟩)) :=
          (cycleMatchingGraph_props (by omega : 3 ≤ n) (canonPos r η) _
            (canonPos_cycle_proper (by omega : 1 ≤ r)) (hval_j ⟨j.val + 1, by omega⟩)).1
        obtain ⟨I, hI, hIc⟩ := exists_maxIndep hGj
        let emb : Fin (4 * R) ↪ Vertex r η :=
          ⟨fun x => canonPos r η ⟨b + 12 * t + x.val, by omega⟩, fun x y hxy =>
            Fin.ext (by have := congrArg Fin.val ((canonPos r η).injective hxy); dsimp only at this; omega)⟩
        let E0 : Vertex r η → Vertex r η → Prop := fun u v =>
          u ≠ v ∧ ∃ e' ∈ cycleMatchingGraph (canonPos r η) (M_j ⟨j.val + 1, by omega⟩),
            u ∈ e' ∧ v ∈ e' ∧
            (∀ x : Fin (4 * R), e' ≠ {emb x, emb (switchMatch h ⟨j.val + 1, by omega⟩ x)})
        have hI0 : ∀ u ∈ I, ∀ v ∈ I, ¬ E0 u v := by
          intro u hu v hv hE0
          rcases hE0 with ⟨huv, edge, hedge, hue, hve, hnot_suf⟩
          have hedge_j : edge ∈ cycleMatchingGraph (canonPos r η) (M_j ⟨j.val, by omega⟩) := by
            rcases mem_union.mp hedge with hc | hm
            · exact Finset.mem_union_left (univ.image (matchEdge (canonPos r η) (M_j ⟨j.val, by omega⟩))) hc
            · rcases mem_image.mp hm with ⟨i, _, rfl⟩
              by_cases hsuf : b + 12 * t ≤ i.val
              · let x : Fin (4 * R) := ⟨i.val - b - 12 * t, by omega⟩
                exfalso
                refine hnot_suf x ?_
                have hi_eq : i = ⟨b + 12 * t + x.val, by omega⟩ := Fin.ext (by dsimp only [x]; omega)
                have hsig_eq : M_j ⟨j.val + 1, by omega⟩ i =
                    ⟨b + 12 * t + (switchMatch h ⟨j.val + 1, by omega⟩ x).val, by omega⟩ := by
                  apply Fin.ext
                  have hb_eq' : (if η then 6 else 0) = b := rfl
                  have hsuf' := varMatchFun_suf (η := η) e ht_le σ₁ σ₂ (switchMatch h ⟨j.val + 1, by omega⟩) i
                    (by change ¬ i.val < b; omega) (by change ¬ i.val - b < 12 * t; omega)
                  dsimp only at hsuf'
                  simp only [hb_eq'] at hsuf'
                  change (varMatchFun r η e t ht_le σ₁ σ₂ _ i).val = _
                  rw [hsuf']
                have hL : matchEdge (canonPos r η) (M_j ⟨j.val + 1, by omega⟩) i =
                    {canonPos r η i, canonPos r η (M_j ⟨j.val + 1, by omega⟩ i)} := rfl
                have hR : ({emb x, emb (switchMatch h ⟨j.val + 1, by omega⟩ x)} : Finset (Vertex r η)) =
                    {canonPos r η ⟨b + 12 * t + x.val, by omega⟩,
                     canonPos r η ⟨b + 12 * t + (switchMatch h ⟨j.val + 1, by omega⟩ x).val, by omega⟩} := rfl
                rw [hL, hR]
                congr 1
                · exact congrArg (canonPos r η) hi_eq
                · exact congrArg (fun v => ({v} : Finset (Vertex r η))) (congrArg (canonPos r η) hsig_eq)
              · refine mem_union_right _ (mem_image.mpr ⟨i, mem_univ _, ?_⟩)
                have hsame : M_j ⟨j.val, by omega⟩ i = M_j ⟨j.val + 1, by omega⟩ i := by
                  apply Fin.ext
                  change (varMatchFun r η e t ht_le σ₁ σ₂ _ i).val = (varMatchFun r η e t ht_le σ₁ σ₂ _ i).val
                  by_cases h1 : i.val < b
                  · rw [varMatchFun_six (η := η) e ht_le _ _ _ i h1, varMatchFun_six (η := η) e ht_le _ _ _ i h1]
                  · rw [varMatchFun_tri (η := η) e ht_le _ _ _ i (by change ¬ i.val < b; exact h1) (by change i.val - b < 12 * t; omega),
                        varMatchFun_tri (η := η) e ht_le _ _ _ i (by change ¬ i.val < b; exact h1) (by change i.val - b < 12 * t; omega)]
                simp only [matchEdge, hsame]
          have hcard2 : edge.card = 2 := hGj edge hedge_j
          have hedge_uv : edge = {u, v} :=
            (eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hue, singleton_subset_iff.mpr hve⟩)
              (by rw [card_pair huv, hcard2])).symm
          exact hI edge hedge_j (by rw [hedge_uv]; exact insert_subset_iff.mpr ⟨hu, singleton_subset_iff.mpr hv⟩)
        have hIm : ∀ x : Fin (4 * R), emb x ∈ I →
            emb (switchMatch h ⟨j.val, by omega⟩ x) ∉ I := by
          intro x hx hmx
          let i : Fin n := ⟨b + 12 * t + x.val, by omega⟩
          have hsig : M_j ⟨j.val, by omega⟩ i =
              ⟨b + 12 * t + (switchMatch h ⟨j.val, by omega⟩ x).val, by omega⟩ := by
            apply Fin.ext
            have hsuf := varMatchFun_suf (η := η) e ht_le σ₁ σ₂ (switchMatch h ⟨j.val, by omega⟩) i
              (by dsimp only [i, b]; omega) (by dsimp only [i, b]; omega)
            dsimp only at hsuf
            have hb_eq' : (if η then 6 else 0) = b := rfl
            simp only [hb_eq'] at hsuf
            change (varMatchFun r η e t ht_le σ₁ σ₂ _ i).val = _
            rw [hsuf]
            have hx' : (⟨i.val - b - 12 * t, by omega⟩ : Fin (4 * R)) = x := Fin.ext (by dsimp only [i]; omega)
            rw [hx']
          have he_mem : matchEdge (canonPos r η) (M_j ⟨j.val, by omega⟩) i ∈
              cycleMatchingGraph (canonPos r η) (M_j ⟨j.val, by omega⟩) :=
            mem_union_right _ (mem_image_of_mem _ (mem_univ i))
          exact hI _ he_mem (insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr (by rw [hsig]; exact hmx)⟩)
        obtain ⟨I', _, hcard_le, hI'0, hI'm⟩ := switchMatch_step_indep E0 emb h j I hI0 hIm
        have hI'_ind : Indep (cycleMatchingGraph (canonPos r η) (M_j ⟨j.val + 1, by omega⟩)) I' := by
          intro edge hedge hsub
          by_cases hsuf : ∃ x : Fin (4 * R), edge = {emb x, emb (switchMatch h ⟨j.val + 1, by omega⟩ x)}
          · rcases hsuf with ⟨x, rfl⟩
            exact hI'm x (hsub (mem_insert_self _ _)) (hsub (mem_insert_of_mem (mem_singleton_self _)))
          · push Not at hsuf
            obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (hGj1 edge hedge)
            exact hI'0 u (hsub (mem_insert_self _ _)) v (hsub (mem_insert_of_mem (mem_singleton_self _)))
              ⟨huv, {u, v}, hedge, mem_insert_self _ _, mem_insert_of_mem (mem_singleton_self _), hsuf⟩
        have hle := indep_card_le_maxIndep hI'_ind
        change I'.card ≤ f ⟨j.val + 1, by omega⟩ at hle
        change I.card = f ⟨j.val, by omega⟩ at hIc
        rw [← hIc]; omega
      obtain ⟨jstar, hjstar⟩ := discrete_ivt f target hstart hend hstep
      refine ⟨jstar, hval_j jstar, ?_⟩
      have hGstar : Graph (cycleMatchingGraph (canonPos r η) (M_j jstar)) :=
        (cycleMatchingGraph_props (by omega : 3 ≤ n) (canonPos r η) _
          (canonPos_cycle_proper (by omega : 1 ≤ r)) (hval_j jstar)).1
      rw [exactCover_iff_sub_maxIndep hGstar, card_vertex r η]
      change n - f jstar = 2 * r + (if η then 3 else 0) + d
      rw [hjstar]; cases η <;> simp_all [n, b, target] <;> omega
    choose jstar hjstar_val hjstar_cov using hexists_j
    let Triple := (univ : Finset (Equiv.Perm (Fin t))) ×ˢ (univ : Finset (Equiv.Perm (Fin t))) ×ˢ GoodH
    let mkM (p : Equiv.Perm (Fin t) × Equiv.Perm (Fin t) × SwitchHist R) : Equiv.Perm (Fin n) :=
      if hp : p.2.2 ∈ GoodH then
        varMatchPerm e ht_le p.1 p.2.1 (switchMatch p.2.2 (jstar p.1 p.2.1 p.2.2 hp))
          (switchMatch_inv p.2.2 (jstar p.1 p.2.1 p.2.2 hp))
      else 1
    let M_set : Finset (Equiv.Perm (Fin n)) := Triple.image mkM
    have hM_props : ∀ M ∈ M_set, ValidMatching (canonPos r η) M ∧
        ExactCover (cycleMatchingGraph (canonPos r η) M) (2 * r + (if η then 3 else 0) + d) := by
      intro M hM
      rcases mem_image.mp hM with ⟨⟨σ₁, σ₂, h⟩, hp, rfl⟩
      have hh : h ∈ GoodH := (mem_product.mp (mem_product.mp hp).2).2
      simp only [mkM, dite_eq_left hh]
      exact ⟨hjstar_val σ₁ σ₂ h hh, hjstar_cov σ₁ σ₂ h hh⟩
    have hmkM_fib : ∀ M ∈ M_set, #{p ∈ Triple | mkM p = M} ≤ (R + 1) * (R.factorial) ^ 2 := by
      intro M hM
      rcases mem_image.mp hM with ⟨⟨σ₁₀, σ₂₀, h₀⟩, hp₀, rfl⟩
      have hh₀ : h₀ ∈ GoodH := (mem_product.mp (mem_product.mp hp₀).2).2
      let M_suf0 : Fin (4 * R) → Fin (4 * R) := switchMatch h₀ (jstar σ₁₀ σ₂₀ h₀ hh₀)
      have hsub_fib : {p ∈ Triple | mkM p = mkM (σ₁₀, σ₂₀, h₀)} ⊆
          (univ : Finset (Fin (R + 1))).biUnion fun j =>
            (univ.filter fun h : SwitchHist R => switchMatch h j = M_suf0).image
              fun h => (σ₁₀, σ₂₀, h) := by
        intro ⟨σ₁, σ₂, h⟩ hp
        obtain ⟨hpT, hMeq⟩ := mem_filter.mp hp
        have hh : h ∈ GoodH := (mem_product.mp (mem_product.mp hpT).2).2
        simp only [mkM, dite_eq_left hh, dite_eq_left hh₀] at hMeq
        have hfeq : (varMatchPerm (η := η) e ht_le σ₁ σ₂ (switchMatch h (jstar σ₁ σ₂ h hh))
            (switchMatch_inv h (jstar σ₁ σ₂ h hh)) : Fin n → Fin n) =
            (varMatchPerm (η := η) e ht_le σ₁₀ σ₂₀ (switchMatch h₀ (jstar σ₁₀ σ₂₀ h₀ hh₀))
            (switchMatch_inv h₀ (jstar σ₁₀ σ₂₀ h₀ hh₀)) : Fin n → Fin n) := congrArg DFunLike.coe hMeq
        have hb_eq' : (if η then 6 else 0) = b := rfl
        have hσ1 : σ₁ = σ₁₀ := by
          ext g
          have hval := congrArg Fin.val (congrFun hfeq ⟨b + 12 * g.val + 1, by omega⟩)
          have hL := varMatchFun_tri (η := η) e ht_le σ₁ σ₂ (switchMatch h (jstar σ₁ σ₂ h hh))
            ⟨b + 12 * g.val + 1, by omega⟩ (by dsimp only [b]; omega) (by dsimp only [b]; omega)
          have hR := varMatchFun_tri (η := η) e ht_le σ₁₀ σ₂₀ (switchMatch h₀ (jstar σ₁₀ σ₂₀ h₀ hh₀))
            ⟨b + 12 * g.val + 1, by omega⟩ (by dsimp only [b]; omega) (by dsimp only [b]; omega)
          dsimp only at hL hR; simp only [hb_eq'] at hL hR
          have hm : (b + 12 * g.val + 1 - b) % 12 = 1 := by omega
          have hd : (b + 12 * g.val + 1 - b) / 12 = g.val := by omega
          simp only [hm, hd, Fin.eta] at hL hR
          change (varMatchFun r η e t ht_le σ₁ σ₂ _ _).val = (varMatchFun r η e t ht_le σ₁₀ σ₂₀ _ _).val at hval
          rw [hL, hR] at hval
          have h12 := Nat.add_left_cancel (Nat.add_right_cancel hval)
          omega
        have hσ2 : σ₂ = σ₂₀ := by
          ext g
          have hval := congrArg Fin.val (congrFun hfeq ⟨b + 12 * g.val + 7, by omega⟩)
          have hL := varMatchFun_tri (η := η) e ht_le σ₁ σ₂ (switchMatch h (jstar σ₁ σ₂ h hh))
            ⟨b + 12 * g.val + 7, by omega⟩ (by dsimp only [b]; omega) (by dsimp only [b]; omega)
          have hR := varMatchFun_tri (η := η) e ht_le σ₁₀ σ₂₀ (switchMatch h₀ (jstar σ₁₀ σ₂₀ h₀ hh₀))
            ⟨b + 12 * g.val + 7, by omega⟩ (by dsimp only [b]; omega) (by dsimp only [b]; omega)
          dsimp only at hL hR; simp only [hb_eq'] at hL hR
          have hm : (b + 12 * g.val + 7 - b) % 12 = 7 := by omega
          have hd : (b + 12 * g.val + 7 - b) / 12 = g.val := by omega
          simp only [hm, hd, Fin.eta] at hL hR
          change (varMatchFun r η e t ht_le σ₁ σ₂ _ _).val = (varMatchFun r η e t ht_le σ₁₀ σ₂₀ _ _).val at hval
          rw [hL, hR] at hval
          have h12 := Nat.add_left_cancel (Nat.add_right_cancel hval)
          omega
        have hMsuf : switchMatch h (jstar σ₁ σ₂ h hh) = M_suf0 := by
          funext x
          have hval := congrArg Fin.val (congrFun hfeq ⟨b + 12 * t + x.val, by omega⟩)
          have hL := varMatchFun_suf (η := η) e ht_le σ₁ σ₂ (switchMatch h (jstar σ₁ σ₂ h hh))
            ⟨b + 12 * t + x.val, by omega⟩ (by dsimp only [b]; omega) (by dsimp only [b]; omega)
          have hR := varMatchFun_suf (η := η) e ht_le σ₁₀ σ₂₀ (switchMatch h₀ (jstar σ₁₀ σ₂₀ h₀ hh₀))
            ⟨b + 12 * t + x.val, by omega⟩ (by dsimp only [b]; omega) (by dsimp only [b]; omega)
          dsimp only at hL hR
          have hx : (⟨b + 12 * t + x.val - (if η then 6 else 0) - 12 * t, by omega⟩ : Fin (4 * R)) = x :=
            Fin.ext (by dsimp only [b]; omega)
          rw [hx] at hL hR
          change (varMatchFun r η e t ht_le σ₁ σ₂ _ _).val = (varMatchFun r η e t ht_le σ₁₀ σ₂₀ _ _).val at hval
          rw [hL, hR] at hval
          exact Fin.ext (by dsimp only [M_suf0]; omega)
        refine mem_biUnion.mpr ⟨jstar σ₁ σ₂ h hh, mem_univ _,
          mem_image.mpr ⟨h, mem_filter.mpr ⟨mem_univ _, hMsuf⟩, by rw [hσ1, hσ2]⟩⟩
      calc #{p ∈ Triple | mkM p = mkM (σ₁₀, σ₂₀, h₀)}
          ≤ ∑ j : Fin (R + 1),
              ((univ.filter fun h : SwitchHist R => switchMatch h j = M_suf0).image
                fun h => (σ₁₀, σ₂₀, h)).card :=
            (card_le_card hsub_fib).trans card_biUnion_le
        _ ≤ ∑ j : Fin (R + 1), #{h : SwitchHist R | switchMatch h j = M_suf0} :=
            sum_le_sum fun j _ => card_image_le
        _ ≤ ∑ _j : Fin (R + 1), (R.factorial) ^ 2 :=
            sum_le_sum fun j _ => switchMatch_mult_le M_suf0 j
        _ = (R + 1) * (R.factorial) ^ 2 := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    have hM_card : (t.factorial) ^ 2 * (R.factorial) ^ 4 ≤
        18 * (R + 1) * (R.factorial) ^ 2 * M_set.card := by
      have hTcard : Triple.card = (t.factorial) ^ 2 * GoodH.card := by
        dsimp only [Triple]
        rw [card_product, card_product, card_univ, Fintype.card_perm, Fintype.card_fin, sq, mul_assoc]
      have hfib_sum : Triple.card ≤ M_set.card * ((R + 1) * (R.factorial) ^ 2) := by
        calc Triple.card = ∑ M ∈ M_set, #{p ∈ Triple | mkM p = M} :=
              card_eq_sum_card_fiberwise (fun p hp => mem_image_of_mem mkM hp)
          _ ≤ ∑ _M ∈ M_set, (R + 1) * (R.factorial) ^ 2 := sum_le_sum hmkM_fib
          _ = M_set.card * ((R + 1) * (R.factorial) ^ 2) := by rw [sum_const, smul_eq_mul]
      have h1 : (t.factorial) ^ 2 * (R.factorial) ^ 4 ≤ 18 * Triple.card := by
        rw [hTcard]; nlinarith [hGoodH_card]
      nlinarith
    have hM_card' : (t.factorial) ^ 2 * (R.factorial) ^ 2 ≤ 18 * (R + 1) * M_set.card := by
      have hRf2 : 0 < (R.factorial) ^ 2 := by positivity
      have h1 : (t.factorial) ^ 2 * (R.factorial) ^ 2 * (R.factorial) ^ 2 ≤
          18 * (R + 1) * M_set.card * (R.factorial) ^ 2 := by
        calc (t.factorial) ^ 2 * (R.factorial) ^ 2 * (R.factorial) ^ 2
            = (t.factorial) ^ 2 * (R.factorial) ^ 4 := by ring
          _ ≤ 18 * (R + 1) * (R.factorial) ^ 2 * M_set.card := hM_card
          _ = 18 * (R + 1) * M_set.card * (R.factorial) ^ 2 := by ring
      exact Nat.le_of_mul_le_mul_right h1 hRf2
    have hY_nat : (r.factorial) ^ 4 * (t.factorial) ^ 2 * (R.factorial) ^ 2 ≤
        18 * (R + 1) * (3 * n * 2 ^ n) * (touredY r η d).card := by
      have hl := hlift M_set hM_props
      calc (r.factorial) ^ 4 * (t.factorial) ^ 2 * (R.factorial) ^ 2
          = (r.factorial) ^ 4 * ((t.factorial) ^ 2 * (R.factorial) ^ 2) := by ring
        _ ≤ (r.factorial) ^ 4 * (18 * (R + 1) * M_set.card) := Nat.mul_le_mul_left _ hM_card'
        _ = 18 * (R + 1) * ((r.factorial) ^ 4 * M_set.card) := by ring
        _ ≤ 18 * (R + 1) * (3 * n * 2 ^ n * (touredY r η d).card) := Nat.mul_le_mul_left _ hl
        _ = 18 * (R + 1) * (3 * n * 2 ^ n) * (touredY r η d).card := by ring
    have hY_pos : 0 < (touredY r η d).card := by
      by_contra h0
      have h0' : (touredY r η d).card = 0 := by omega
      rw [h0', mul_zero] at hY_nat
      have : 0 < (r.factorial) ^ 4 * (t.factorial) ^ 2 * (R.factorial) ^ 2 := by positivity
      omega
    have hlog_nat : 4 * Real.log (r.factorial : ℝ) + 2 * Real.log (t.factorial : ℝ) +
        2 * Real.log (R.factorial : ℝ) ≤
        Real.log (18 * (R + 1 : ℝ) * (3 * (n : ℝ) * (2 : ℝ) ^ n)) +
        Real.log ((touredY r η d).card : ℝ) := by
      generalize hYc : (touredY r η d).card = Yc at hY_nat hY_pos ⊢
      have hreal : ((r.factorial : ℝ) ^ 4 * (t.factorial : ℝ) ^ 2 * (R.factorial : ℝ) ^ 2) ≤
          (18 * (R + 1 : ℝ) * (3 * (n : ℝ) * (2 : ℝ) ^ n)) * (Yc : ℝ) := by
        exact_mod_cast hY_nat
      have h1 := Real.log_le_log (by positivity) hreal
      rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_pow, Real.log_pow, Real.log_pow] at h1
      push_cast at h1; linarith
    have hfac_r := log_factorial_ge r n (by omega)
    have hfac_t := log_factorial_ge t n (by omega)
    have hfac_R := log_factorial_ge R n (by omega)
    have hcoef : B_bound n d - 15 ≤ (4 * r + 2 * t + 2 * R : ℝ) := by
      unfold B_bound
      have h4r : (4 * r + 2 * t + 2 * R : ℝ) = 6 * (r : ℝ) - 4 * (t : ℝ) := by
        have : (R : ℝ) = (r : ℝ) - 3 * (t : ℝ) := by
          rw [Nat.cast_sub ht_le]; push_cast; ring
        linarith
      rw [h4r]
      have hn_eq : (n : ℝ) ≤ 4 * (r : ℝ) + 6 := by
        have : n ≤ 4 * r + 6 := by omega
        exact_mod_cast this
      have hn_ge4 : 4 * (r : ℝ) ≤ (n : ℝ) := by
        have : 4 * r ≤ n := by omega
        exact_mod_cast this
      have hd_D0 : (D₀ : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Nat.sub_le d e)
      have hd_D0' : (d : ℝ) ≤ (D₀ : ℝ) + 1 := by
        have : d ≤ D₀ + 1 := by
          cases η
          · simp [e, D₀]
          · simp [e, D₀]; omega
        exact_mod_cast this
      by_cases h0 : 25 * D₀ ≤ 4 * r
      · have ht0 : (t : ℝ) = 0 := by simp [t, t_raw, h0]
        rw [ht0, mul_zero, sub_zero]
        have hmax_nn : (0 : ℝ) ≤ max (0 : ℝ) ((d : ℝ) - (n : ℝ) / 25) := le_max_left _ _
        linarith
      · have ht_le' : (t : ℝ) ≤ (25 * (D₀ : ℝ) - 4 * (r : ℝ)) / 38 + 1 := by
          have h1 : 38 * t ≤ 25 * D₀ - 4 * r + 37 := by
            have ht_def : t = (25 * D₀ - 4 * r + 37) / 38 := by simp [t, t_raw, h0]
            rw [ht_def]; exact Nat.mul_div_le _ 38
          have h2 : (38 : ℝ) * t ≤ (25 * (D₀ : ℝ) - 4 * (r : ℝ)) + 37 := by
            have h3 : 4 * r ≤ 25 * D₀ := by omega
            have h4 : ((25 * D₀ - 4 * r + 37 : ℕ) : ℝ) = 25 * (D₀ : ℝ) - 4 * (r : ℝ) + 37 := by
              rw [Nat.cast_add, Nat.cast_sub h3]; push_cast; ring
            have h5 : ((38 * t : ℕ) : ℝ) ≤ ((25 * D₀ - 4 * r + 37 : ℕ) : ℝ) := by exact_mod_cast h1
            rw [h4] at h5; push_cast at h5; linarith
          linarith
        have hmax_ge : (d : ℝ) - (n : ℝ) / 25 ≤ max (0 : ℝ) ((d : ℝ) - (n : ℝ) / 25) := le_max_right _ _
        linarith [hn_eq, hn_ge4, hd_D0, ht_le', hmax_ge]
    have hover : Real.log (18 * (R + 1 : ℝ) * (3 * (n : ℝ) * (2 : ℝ) ^ n)) ≤ 4 * (n : ℝ) := by
      have hRn : (R + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : R + 1 ≤ n)
      have h1 : 18 * (R + 1 : ℝ) * (3 * (n : ℝ) * (2 : ℝ) ^ n) ≤ 54 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n := by
        have h2p : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
        have h3 : 18 * (R + 1 : ℝ) * (3 * (n : ℝ)) ≤ 54 * (n : ℝ) ^ 2 := by nlinarith
        calc 18 * (R + 1 : ℝ) * (3 * (n : ℝ) * (2 : ℝ) ^ n)
            = (18 * (R + 1 : ℝ) * (3 * (n : ℝ))) * (2 : ℝ) ^ n := by ring
          _ ≤ (54 * (n : ℝ) ^ 2) * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_right h3 h2p
      have h2 := Real.log_le_log (by positivity) h1
      have hRlog : Real.log (54 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n) =
          Real.log 54 + 2 * Real.log n + (n : ℝ) * Real.log 2 := by
        rw [Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by norm_num) (by positivity),
            Real.log_pow, Real.log_pow]
        push_cast; ring
      rw [hRlog] at h2
      have hn16 : (16 : ℝ) ≤ n := by exact_mod_cast hn_ge
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hlog54' : Real.log 54 ≤ 7 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 54 / 16)
        have h16 : Real.log 16 = 4 * Real.log 2 := by
          rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
        rw [Real.log_div (by norm_num) (by norm_num), h16] at this; linarith
      have h2logn : 2 * Real.log n ≤ n := by
        have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (n : ℝ) / 4)
        rw [Real.log_div hnpos.ne' (by norm_num)] at this
        have h4 : Real.log 4 ≤ 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num; linarith
        linarith
      have hlog2_mul : (n : ℝ) * Real.log 2 ≤ n := mul_le_of_le_one_right hnpos.le hlog2
      linarith [h2, hlog54', h2logn, hlog2_mul, hn16]
    have hlog_final : B_bound n d * Real.log n - 30 * (n : ℝ) ≤ Real.log ((touredY r η d).card : ℝ) := by
      have hlogn_le_n : Real.log n ≤ n := by linarith [Real.log_le_sub_one_of_pos hnpos]
      have hsum_fac : (4 * r + 2 * t + 2 * R : ℝ) * Real.log n - 8 * (n : ℝ) ≤
          4 * Real.log (r.factorial : ℝ) + 2 * Real.log (t.factorial : ℝ) +
          2 * Real.log (R.factorial : ℝ) := by linarith
      have hB_mul : (B_bound n d - 15) * Real.log n ≤ (4 * r + 2 * t + 2 * R : ℝ) * Real.log n :=
        mul_le_mul_of_nonneg_right hcoef hlogn_pos.le
      linarith [hlog_nat, hsum_fac, hB_mul, hover, hlogn_le_n]
    simp only [Real.logb]
    have hdiv := div_le_div_of_nonneg_right hlog_final hlog2_pos.le
    rw [sub_div, mul_div_assoc] at hdiv
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_one] at this; linarith
    have h30 : 30 * (n : ℝ) / Real.log 2 ≤ 80050 * (n : ℝ) := by
      rw [div_le_iff₀ hlog2_pos]; nlinarith
    linarith
  · -- Regime 2 (cutoff): `r < 3 * t_raw + 30000`. Use `exactParams r η d` and vary centre bijections.
    rcases hpar_eq : exactParams r η d with ⟨e', t', h', s'⟩
    have hspec := exactParams_spec hr (by omega : d ≤ n / 6)
    rw [hpar_eq] at hspec
    obtain ⟨he'1, he'2, hsum', hD0', hs'⟩ := hspec
    have he'_eq : e' = e := by
      unfold exactParams at hpar_eq
      cases η <;> simp only [Bool.false_eq_true, ↓reduceIte, e] at hpar_eq ⊢ <;>
        split_ifs at hpar_eq <;> (simp only [Prod.mk.injEq] at hpar_eq; exact hpar_eq.1.symm)
    subst he'_eq
    have ht'le : 3 * t' ≤ r := by omega
    let R' := r - 3 * t'
    have hR'_eq : R' = 2 * h' + s' := by omega
    let exM := exactMatching hr (by omega : d ≤ n / 6)
    let M_suf (x : Fin (4 * R')) : Fin (4 * R') :=
      ⟨(exM ⟨b + 12 * t' + x.val, by omega⟩).val - b - 12 * t', by
        have hlt : (exM ⟨b + 12 * t' + x.val, by omega⟩).val < 4 * r + b :=
          (exM ⟨b + 12 * t' + x.val, by omega⟩).isLt
        have hxlt := x.isLt
        dsimp only [R'] at hxlt ⊢
        rcases hb6 with hb0 | hb0 <;> (simp only [hb0] at hlt ⊢; omega)⟩
    have hb_eq : (if η then 6 else 0) = b := rfl
    have hMsuf_ge : ∀ x : Fin (4 * R'),
        b + 12 * t' ≤ (exM ⟨b + 12 * t' + x.val, by omega⟩).val := by
      intro x
      change b + 12 * t' ≤ exactMatchFun r η d (b + 12 * t' + x.val)
      dsimp only [exactMatchFun]
      rw [hpar_eq]; simp only [hb_eq]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      split_ifs <;>
        first
        | exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
        | exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    have hMsuf_val : ∀ x : Fin (4 * R'),
        b + 12 * t' + (M_suf x).val = (exM ⟨b + 12 * t' + x.val, by omega⟩).val := by
      intro x; dsimp only [M_suf]; have := hMsuf_ge x; omega
    have hex_val := exactMatching_valid hr (by omega : d ≤ n / 6)
    have hMinv : ∀ x, M_suf (M_suf x) = x := by
      intro x
      apply Fin.ext
      have h1 := hMsuf_val (M_suf x)
      have h2 := hMsuf_val x
      have h3 : (⟨b + 12 * t' + (M_suf x).val, by omega⟩ : Fin n) =
          exM ⟨b + 12 * t' + x.val, by omega⟩ := Fin.ext h2
      rw [h3, hex_val.involution] at h1
      dsimp only at h1; omega
    have hMprop : ∀ x, (M_suf x).val % 4 ≠ x.val % 4 := by
      intro x
      have hp := hex_val.proper_match ⟨b + 12 * t' + x.val, by omega⟩
      have h1 := hMsuf_val x
      have h2 : exM ⟨b + 12 * t' + x.val, by omega⟩ =
          ⟨b + 12 * t' + (M_suf x).val, by omega⟩ := Fin.ext h1.symm
      rw [h2] at hp
      intro heq; apply hp; apply Fin.ext
      rw [canonPos_colour, canonPos_colour]
      simp only [hb_eq, ite_eq_right (by omega : ¬ b + 12 * t' + x.val < b),
        ite_eq_right (by omega : ¬ b + 12 * t' + (M_suf x).val < b)]
      omega
    have hMcyc : ∀ x, (M_suf x).val ≠ (x.val + 1) % (4 * R') ∧
        x.val ≠ ((M_suf x).val + 1) % (4 * R') := by
      intro x
      have hnx := hex_val.no_next ⟨b + 12 * t' + x.val, by omega⟩
      have h1 := hMsuf_val x
      have hnot_wrap : ∀ y : Fin (4 * R'), y.val + 1 = 4 * R' → (M_suf y).val ≠ 0 := by
        intro y hy
        change exactMatchFun r η d (b + 12 * t' + y.val) - b - 12 * t' ≠ 0
        dsimp only [exactMatchFun]; rw [hpar_eq]; simp only [hb_eq]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        by_cases hdia : b + 12 * t' + y.val - b < 12 * t' + 8 * h'
        · rw [ite_eq_left hdia]
          have hs0 : s' = 0 := by omega
          have hh1 : 1 ≤ h' := by omega
          have hd : (b + 12 * t' + y.val - b - 12 * t') / 4 = 2 * h' - 1 := by omega
          have hm : (b + 12 * t' + y.val - b - 12 * t') % 4 = 3 := by omega
          rw [hd, hm]; norm_num; omega
        · rw [ite_eq_right hdia]
          have hs2 : 2 ≤ s' := by omega
          have hm : (b + 12 * t' + y.val - b - 12 * t' - 8 * h') % 4 = 3 := by omega
          rw [hm]; norm_num; omega
      have hnot_wrap0 : ∀ y : Fin (4 * R'), y.val = 0 → (M_suf y).val + 1 ≠ 4 * R' := by
        intro y hy heq
        have := hnot_wrap (M_suf y) heq
        rw [hMinv] at this; exact this hy
      constructor
      · by_cases hw : x.val + 1 < 4 * R'
        · rw [Nat.mod_eq_of_lt hw]
          have h1' : b + 12 * t' + (M_suf x).val = (exactMatching hr (by omega : d ≤ n / 6) ⟨b + 12 * t' + x.val, by omega⟩).val := h1
          rw [Nat.mod_eq_of_lt (by omega : b + 12 * t' + x.val + 1 < 4 * r + if η then 6 else 0)] at hnx
          omega
        · rw [show x.val + 1 = 4 * R' by omega, Nat.mod_self]
          exact hnot_wrap x (by omega)
      · by_cases hw : (M_suf x).val + 1 < 4 * R'
        · rw [Nat.mod_eq_of_lt hw]
          intro heq
          have hnx' := hex_val.no_next ⟨b + 12 * t' + (M_suf x).val, by omega⟩
          have hinv' := hMsuf_val (M_suf x)
          rw [hMinv] at hinv'
          have hinv'' : b + 12 * t' + x.val = (exactMatching hr (by omega : d ≤ n / 6) ⟨b + 12 * t' + (M_suf x).val, by omega⟩).val := hinv'
          rw [Nat.mod_eq_of_lt (by omega : b + 12 * t' + (M_suf x).val + 1 < 4 * r + if η then 6 else 0)] at hnx'
          omega
        · rw [show (M_suf x).val + 1 = 4 * R' by omega, Nat.mod_self]
          intro h0; exact hnot_wrap0 x h0 (by omega)
    have hR'_ne1 : R' = 0 ∨ 2 ≤ R' := by omega
    let mkM (p : Equiv.Perm (Fin t') × Equiv.Perm (Fin t')) : Equiv.Perm (Fin n) :=
      varMatchPerm e ht'le p.1 p.2 M_suf hMinv
    have hmkM_props : ∀ σ₁ σ₂ : Equiv.Perm (Fin t'),
        ValidMatching (canonPos r η) (mkM (σ₁, σ₂)) ∧
        ExactCover (cycleMatchingGraph (canonPos r η) (mkM (σ₁, σ₂)))
          (2 * r + (if η then 3 else 0) + d) := by
      intro σ₁ σ₂
      have hvm := varMatchPerm_valid (η := η) (e := e) (by omega) ht'le σ₁ σ₂ M_suf hMinv hMprop hMcyc hR'_ne1
      refine ⟨hvm, ?_⟩
      have hGgr := (cycleMatchingGraph_props (by omega : 3 ≤ n) (canonPos r η) _
        (canonPos_cycle_proper (by omega : 1 ≤ r)) hvm).1
      rw [exactCover_iff_sub_maxIndep hGgr, card_vertex r η]
      have hmax_le : maxIndep (cycleMatchingGraph (canonPos r η) (mkM (σ₁, σ₂))) ≤
          2 * r + (if η then 3 else 0) - d := by
        have hn_def : n = 4 * r + b := rfl
        have hb_def : b = if η then 6 else 0 := rfl
        have hsum_n : n = b + 12 * t' + 8 * h' + 4 * s' := by omega
        obtain ⟨I, hI, hIc⟩ := exists_maxIndep hGgr
        have hpref := varMatchPerm_prefix_indep_le (by omega) ht'le he_le σ₁ σ₂ M_suf hMinv I hI
        let cnt (lo hi : ℕ) := #{v ∈ I | lo ≤ ((canonPos r η).symm v).val ∧ ((canonPos r η).symm v).val < hi}
        have cnt_add : ∀ a c d', a ≤ c → c ≤ d' → cnt a d' = cnt a c + cnt c d' := by
          intro a c d' hac hcd
          have hdisj : Disjoint
              {v ∈ I | a ≤ ((canonPos r η).symm v).val ∧ ((canonPos r η).symm v).val < c}
              {v ∈ I | c ≤ ((canonPos r η).symm v).val ∧ ((canonPos r η).symm v).val < d'} :=
            disjoint_left.mpr fun v h1 h2 => by
              have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
          dsimp only [cnt]
          rw [← card_union_of_disjoint hdisj]
          congr 1; ext v; simp only [mem_union, mem_filter]; constructor
          · rintro ⟨hv, hlo, hhi⟩; by_cases h : ((canonPos r η).symm v).val < c
            · left; exact ⟨hv, hlo, h⟩
            · right; exact ⟨hv, by omega, hhi⟩
          · rintro (⟨hv, hlo, hhi⟩ | ⟨hv, hlo, hhi⟩) <;> exact ⟨hv, by omega, by omega⟩
        have no_cyc : ∀ i : Fin n,
            ¬ (canonPos r η i ∈ I ∧ canonPos r η ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ ∈ I) := by
          intro i ⟨h1, h2⟩
          exact hI _ (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))
            (insert_subset_iff.mpr ⟨h1, singleton_subset_iff.mpr h2⟩)
        have no_mat : ∀ i : Fin n, ¬ (canonPos r η i ∈ I ∧ canonPos r η (mkM (σ₁, σ₂) i) ∈ I) := by
          intro i ⟨h1, h2⟩
          exact hI _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))
            (insert_subset_iff.mpr ⟨h1, singleton_subset_iff.mpr h2⟩)
        have pair_le : ∀ a, a + 2 ≤ n → cnt a (a + 2) ≤ 1 := by
          intro a ha
          refine card_le_one.mpr fun u hu v hv => ?_
          obtain ⟨huI, hulo, huhi⟩ := mem_filter.mp hu
          obtain ⟨hvI, hvlo, hvhi⟩ := mem_filter.mp hv
          by_contra hne
          have hne' : ((canonPos r η).symm u).val ≠ ((canonPos r η).symm v).val :=
            fun h => hne ((canonPos r η).symm.injective (Fin.ext h))
          have hpair : (((canonPos r η).symm u).val = a ∧ ((canonPos r η).symm v).val = a + 1) ∨
              (((canonPos r η).symm v).val = a ∧ ((canonPos r η).symm u).val = a + 1) := by omega
          rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hu_eq : u = canonPos r η ⟨a, by omega⟩ :=
              (canonPos r η).symm_apply_eq.mp (Fin.ext h1)
            have hv_eq : v = canonPos r η ⟨a + 1, by omega⟩ :=
              (canonPos r η).symm_apply_eq.mp (Fin.ext h2)
            exact no_cyc ⟨a, by omega⟩ ⟨hu_eq ▸ huI, by
              simpa [Nat.mod_eq_of_lt (by omega : a + 1 < n)] using hv_eq ▸ hvI⟩
          · have hv_eq : v = canonPos r η ⟨a, by omega⟩ :=
              (canonPos r η).symm_apply_eq.mp (Fin.ext h1)
            have hu_eq : u = canonPos r η ⟨a + 1, by omega⟩ :=
              (canonPos r η).symm_apply_eq.mp (Fin.ext h2)
            exact no_cyc ⟨a, by omega⟩ ⟨hv_eq ▸ hvI, by
              simpa [Nat.mod_eq_of_lt (by omega : a + 1 < n)] using hu_eq ▸ huI⟩
        have tri_le : ∀ (a : ℕ) (_ : a + 3 ≤ n), (mkM (σ₁, σ₂) ⟨a, by omega⟩).val = a + 2 → cnt a (a + 3) ≤ 1 := by
          intro a ha hsig
          refine card_le_one.mpr fun u hu v hv => ?_
          obtain ⟨huI, hulo, huhi⟩ := mem_filter.mp hu
          obtain ⟨hvI, hvlo, hvhi⟩ := mem_filter.mp hv
          by_contra hne
          have hne' : ((canonPos r η).symm u).val ≠ ((canonPos r η).symm v).val :=
            fun h => hne ((canonPos r η).symm.injective (Fin.ext h))
          have hcases : ∀ x y : Vertex r η, x ∈ I → y ∈ I →
              a ≤ ((canonPos r η).symm x).val → ((canonPos r η).symm x).val < ((canonPos r η).symm y).val →
              ((canonPos r η).symm y).val < a + 3 → False := by
            intro x y hxI hyI hlo hlt hhi
            have hxy : (((canonPos r η).symm x).val = a ∧ ((canonPos r η).symm y).val = a + 1) ∨
                (((canonPos r η).symm x).val = a + 1 ∧ ((canonPos r η).symm y).val = a + 2) ∨
                (((canonPos r η).symm x).val = a ∧ ((canonPos r η).symm y).val = a + 2) := by omega
            rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have hx_eq : x = canonPos r η ⟨a, by omega⟩ :=
                (canonPos r η).symm_apply_eq.mp (Fin.ext h1)
              have hy_eq : y = canonPos r η ⟨a + 1, by omega⟩ :=
                (canonPos r η).symm_apply_eq.mp (Fin.ext h2)
              exact no_cyc ⟨a, by omega⟩ ⟨hx_eq ▸ hxI, by
                simpa [Nat.mod_eq_of_lt (by omega : a + 1 < n)] using hy_eq ▸ hyI⟩
            · have hx_eq : x = canonPos r η ⟨a + 1, by omega⟩ :=
                (canonPos r η).symm_apply_eq.mp (Fin.ext h1)
              have hy_eq : y = canonPos r η ⟨a + 2, by omega⟩ :=
                (canonPos r η).symm_apply_eq.mp (Fin.ext h2)
              exact no_cyc ⟨a + 1, by omega⟩ ⟨hx_eq ▸ hxI, by
                simpa [Nat.mod_eq_of_lt (by omega : a + 2 < n)] using hy_eq ▸ hyI⟩
            · have hx_eq : x = canonPos r η ⟨a, by omega⟩ :=
                (canonPos r η).symm_apply_eq.mp (Fin.ext h1)
              have hy_eq : y = canonPos r η ⟨a + 2, by omega⟩ :=
                (canonPos r η).symm_apply_eq.mp (Fin.ext h2)
              refine no_mat ⟨a, by omega⟩ ⟨hx_eq ▸ hxI, ?_⟩
              have hseq : mkM (σ₁, σ₂) ⟨a, by omega⟩ = ⟨a + 2, by omega⟩ := Fin.ext hsig
              rw [hseq]; exact hy_eq ▸ hyI
          rcases lt_or_gt_of_ne hne' with hlt | hgt
          · exact hcases u v huI hvI hulo hlt hvhi
          · exact hcases v u hvI huI hvlo hgt huhi
        have hdia_le : ∀ k ≤ h', cnt (b + 12 * t') (b + 12 * t' + 8 * k) ≤ 3 * k := by
          intro k
          induction k with
          | zero => intro _; simp [cnt]
          | succ k ih =>
            intro hk
            have hsp := cnt_add (b + 12 * t') (b + 12 * t' + 8 * k) (b + 12 * t' + 8 * (k + 1))
              (by omega) (by omega)
            let a := b + 12 * t' + 8 * k
            have h8 : cnt a (a + 8) ≤ 3 := by
              have hblk : ∀ (off : ℕ) (hoff : off = 0 ∨ off = 4),
                  cnt (a + off) (a + off + 4) ≤ 2 ∧
                  (cnt (a + off) (a + off + 4) = 2 →
                    canonPos r η ⟨a + off, by rcases hoff with rfl | rfl <;> omega⟩ ∈ I ∧
                    canonPos r η ⟨a + off + 3, by rcases hoff with rfl | rfl <;> omega⟩ ∈ I) := by
                intro off hoff
                have hoff4 : off ≤ 4 := by rcases hoff with rfl | rfl <;> omega
                have hR'_eq : 4 * R' = 8 * h' + 4 * s' := by dsimp only [R']; omega
                have hs0 : (mkM (σ₁, σ₂) ⟨a + off, by omega⟩).val = a + off + 2 := by
                  have h1 := hMsuf_val ⟨a + off - b - 12 * t', by omega⟩
                  have h2 : (mkM (σ₁, σ₂) ⟨a + off, by omega⟩).val =
                      (exM ⟨a + off, by omega⟩).val := by
                    change (varMatchFun r η e t' ht'le σ₁ σ₂ M_suf _).val = _
                    dsimp only [varMatchFun]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
                    have heq : (⟨b + 12 * t' + (a + off - b - 12 * t'), by omega⟩ : Fin n) =
                        ⟨a + off, by omega⟩ := Fin.ext (by dsimp only; omega)
                    exact h1.trans (congrArg (fun x => (exM x).val) heq)
                  rw [h2]; change exactMatchFun r η d (a + off) = a + off + 2
                  dsimp only [exactMatchFun]; rw [hpar_eq]; simp only [hb_eq]
                  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
                  have hm : (a + off - b - 12 * t') % 4 = 0 := by rcases hoff with rfl | rfl <;> omega
                  have hd : (a + off - b - 12 * t') / 4 = 2 * k + off / 4 := by rcases hoff with rfl | rfl <;> omega
                  rw [hm, hd]; rcases hoff with rfl | rfl <;> (norm_num; omega)
                have hs1 : (mkM (σ₁, σ₂) ⟨a + off + 1, by omega⟩).val = a + off + 3 := by
                  have h1 := hMsuf_val ⟨a + off + 1 - b - 12 * t', by omega⟩
                  have h2 : (mkM (σ₁, σ₂) ⟨a + off + 1, by omega⟩).val =
                      (exM ⟨a + off + 1, by omega⟩).val := by
                    change (varMatchFun r η e t' ht'le σ₁ σ₂ M_suf _).val = _
                    dsimp only [varMatchFun]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
                    have heq : (⟨b + 12 * t' + (a + off + 1 - b - 12 * t'), by omega⟩ : Fin n) =
                        ⟨a + off + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
                    exact h1.trans (congrArg (fun x => (exM x).val) heq)
                  rw [h2]; change exactMatchFun r η d (a + off + 1) = a + off + 3
                  dsimp only [exactMatchFun]; rw [hpar_eq]; simp only [hb_eq]
                  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
                  have hm : (a + off + 1 - b - 12 * t') % 4 = 1 := by rcases hoff with rfl | rfl <;> omega
                  have hd : (a + off + 1 - b - 12 * t') / 4 = 2 * k + off / 4 := by rcases hoff with rfl | rfl <;> omega
                  rw [hm, hd]; rcases hoff with rfl | rfl <;> (norm_num; omega)
                have ht3 := tri_le (a + off) (by omega) hs0
                have hsp4 := cnt_add (a + off) (a + off + 3) (a + off + 4) (by omega) (by omega)
                have hl1 : cnt (a + off + 3) (a + off + 4) ≤ 1 := card_le_one.mpr fun u hu v hv => by
                  have := (mem_filter.mp hu).2; have := (mem_filter.mp hv).2
                  exact (canonPos r η).symm.injective (Fin.ext (by omega))
                refine ⟨by omega, fun h2 => ?_⟩
                have hlast1 : cnt (a + off + 3) (a + off + 4) = 1 := by omega
                obtain ⟨v₃, hv₃⟩ := card_pos.mp (by omega : 0 < cnt (a + off + 3) (a + off + 4))
                have hv₃_eq : v₃ = canonPos r η ⟨a + off + 3, by omega⟩ :=
                  ((canonPos r η).symm_apply_eq).mp (Fin.ext (by have := (mem_filter.mp hv₃).2; dsimp only; omega))
                have h3I : canonPos r η ⟨a + off + 3, by omega⟩ ∈ I := hv₃_eq ▸ (mem_filter.mp hv₃).1
                have h1not : canonPos r η ⟨a + off + 1, by omega⟩ ∉ I := fun h1I =>
                  no_mat ⟨a + off + 1, by omega⟩ ⟨h1I, by
                    have hseq : mkM (σ₁, σ₂) ⟨a + off + 1, by omega⟩ = ⟨a + off + 3, by omega⟩ := Fin.ext hs1
                    rwa [hseq]⟩
                have h2not : canonPos r η ⟨a + off + 2, by omega⟩ ∉ I := fun h2I =>
                  no_cyc ⟨a + off + 2, by omega⟩ ⟨h2I, by
                    simpa [Nat.mod_eq_of_lt (by omega : a + off + 3 < n)] using h3I⟩
                obtain ⟨v₀, hv₀⟩ := card_pos.mp (by omega : 0 < cnt (a + off) (a + off + 3))
                have hv₀_eq : v₀ = canonPos r η ⟨a + off, by omega⟩ := by
                  obtain ⟨hv₀I, hlo, hhi⟩ := mem_filter.mp hv₀
                  have hv0 : ((canonPos r η).symm v₀).val = a + off := by
                    by_contra hne
                    have hc : ((canonPos r η).symm v₀).val = a + off + 1 ∨
                        ((canonPos r η).symm v₀).val = a + off + 2 := by omega
                    rcases hc with h1 | h2
                    · have heq : v₀ = canonPos r η ⟨a + off + 1, by omega⟩ :=
                        (canonPos r η).symm_apply_eq.mp (Fin.ext h1)
                      exact h1not (heq ▸ hv₀I)
                    · have heq : v₀ = canonPos r η ⟨a + off + 2, by omega⟩ :=
                        (canonPos r η).symm_apply_eq.mp (Fin.ext h2)
                      exact h2not (heq ▸ hv₀I)
                  exact ((canonPos r η).symm_apply_eq).mp (Fin.ext hv0)
                exact ⟨hv₀_eq ▸ (mem_filter.mp hv₀).1, h3I⟩
              have hsp8 := cnt_add a (a + 4) (a + 8) (by omega) (by omega)
              have b1 := hblk 0 (.inl rfl)
              have b2 := hblk 4 (.inr rfl)
              have hb1 : cnt a (a + 4) ≤ 2 := by simpa using b1.1
              have hb2 : cnt (a + 4) (a + 8) ≤ 2 := by
                simpa [show a + 4 + 4 = a + 8 by omega] using b2.1
              by_contra hgt
              have h1eq : cnt (a + 0) (a + 0 + 4) = 2 := by
                have : cnt (a + 0) (a + 0 + 4) = cnt a (a + 4) := by simp
                rw [this]; omega
              have h2eq : cnt (a + 4) (a + 4 + 4) = 2 := by
                have : cnt (a + 4) (a + 4 + 4) = cnt (a + 4) (a + 8) := by congr 1
                rw [this]; omega
              exact no_cyc ⟨a + 3, by omega⟩ ⟨(b1.2 h1eq).2, by
                simpa [Nat.mod_eq_of_lt (by omega : a + 4 < n)] using (b2.2 h2eq).1⟩
            have h8eq : b + 12 * t' + 8 * (k + 1) = a + 8 := by dsimp only [a]; ring
            have hih_k := ih (by omega)
            have ha_eq : b + 12 * t' + 8 * k = a := rfl
            rw [h8eq, ha_eq] at hsp
            rw [ha_eq] at hih_k
            rw [h8eq]; omega
        have hsuf_le : ∀ k ≤ s', cnt (b + 12 * t' + 8 * h') (b + 12 * t' + 8 * h' + 4 * k) ≤ 2 * k := by
          intro k
          induction k with
          | zero => intro _; simp [cnt]
          | succ k ih =>
            intro hk
            have hsp := cnt_add (b + 12 * t' + 8 * h') (b + 12 * t' + 8 * h' + 4 * k)
              (b + 12 * t' + 8 * h' + 4 * (k + 1)) (by omega) (by omega)
            have h4 := cnt_add (b + 12 * t' + 8 * h' + 4 * k) (b + 12 * t' + 8 * h' + 4 * k + 2)
              (b + 12 * t' + 8 * h' + 4 * (k + 1)) (by omega) (by omega)
            have p1 := pair_le (b + 12 * t' + 8 * h' + 4 * k) (by omega)
            have p2 := pair_le (b + 12 * t' + 8 * h' + 4 * k + 2) (by omega)
            have heq4 : b + 12 * t' + 8 * h' + 4 * k + 2 + 2 = b + 12 * t' + 8 * h' + 4 * (k + 1) := by omega
            rw [heq4] at p2
            have := ih (by omega); omega
        have htot : I.card = cnt 0 n := by
          symm; apply card_filter_eq_iff.mpr
          intro v _; exact ⟨Nat.zero_le _, ((canonPos r η).symm v).isLt⟩
        have h1 := cnt_add 0 b n (by omega) (by omega)
        have h2 := cnt_add b (b + 12 * t') n (by omega) (by omega)
        have h3 := cnt_add (b + 12 * t') (b + 12 * t' + 8 * h') n (by omega) (by omega)
        have hd := hdia_le h' le_rfl
        have hs := hsuf_le s' le_rfl
        have hneq : b + 12 * t' + 8 * h' + 4 * s' = n := by omega
        rw [hneq] at hs
        rw [← hIc, htot]
        have hpref1 : cnt 0 b ≤ (if η then 3 else 0) - e := hpref.1
        have hpref2 : cnt b (b + 12 * t') ≤ 4 * t' := hpref.2
        have he3 : e ≤ if η then 3 else 0 := by by_cases hη : η = true <;> simp [hη] at he'1 ⊢ <;> omega
        omega
      have hmax_ge : 2 * r + (if η then 3 else 0) - d ≤
          maxIndep (cycleMatchingGraph (canonPos r η) (mkM (σ₁, σ₂))) := by
        have hn_def : n = 4 * r + b := rfl
        have hb_def : b = if η then 6 else 0 := rfl
        have hsum_n : n = b + 12 * t' + 8 * h' + 4 * s' := by omega
        have hR'_eq : 4 * R' = 8 * h' + 4 * s' := by dsimp only [R']; omega
        let S6 : Finset (Fin n) :=
          if η then
            if e = 0 then {⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩}
            else {⟨0, by omega⟩, ⟨3, by omega⟩}
          else ∅
        let Stri : Finset (Fin n) := univ.filter fun i =>
          b ≤ i.val ∧ i.val < b + 12 * t' ∧ (i.val - b) % 3 = 0
        let Sdia : Finset (Fin n) := univ.filter fun i =>
          b + 12 * t' ≤ i.val ∧ i.val < b + 12 * t' + 8 * h' ∧
          ((i.val - b - 12 * t') % 8 = 0 ∨ (i.val - b - 12 * t') % 8 = 3 ∨ (i.val - b - 12 * t') % 8 = 5)
        let Ssuf : Finset (Fin n) := univ.filter fun i =>
          b + 12 * t' + 8 * h' ≤ i.val ∧ (i.val - b - 12 * t' - 8 * h') % 2 = 0
        let I0 : Finset (Vertex r η) := (S6 ∪ Stri ∪ Sdia ∪ Ssuf).image (canonPos r η)
        have hI0_ind : Indep (cycleMatchingGraph (canonPos r η) (mkM (σ₁, σ₂))) I0 := by
          intro edge hedge hsub
          obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (hGgr edge hedge)
          have hu1 : u ∈ I0 := hsub (mem_insert_self _ _)
          have hv1 : v ∈ I0 := hsub (mem_insert_of_mem (mem_singleton_self _))
          rcases mem_image.mp hu1 with ⟨i, hi, rfl⟩
          rcases mem_image.mp hv1 with ⟨j, hj, rfl⟩
          have hne_ij : i ≠ j := fun h => huv (congrArg (canonPos r η) h)
          have hprop_x : ∀ x ∈ S6 ∪ Stri ∪ Sdia ∪ Ssuf,
              (x.val < b → x.val ≠ b - 1) ∧
              (b ≤ x.val → x.val < b + 12 * t' → (x.val - b) % 3 = 0) ∧
              (b + 12 * t' ≤ x.val → x.val < b + 12 * t' + 8 * h' →
                (x.val - b - 12 * t') % 8 = 0 ∨ (x.val - b - 12 * t') % 8 = 3 ∨
                (x.val - b - 12 * t') % 8 = 5) ∧
              (b + 12 * t' + 8 * h' ≤ x.val → (x.val - b - 12 * t' - 8 * h') % 2 = 0) := by
            intro x hx
            simp only [mem_union, S6, Stri, Sdia, Ssuf, mem_filter, mem_univ, true_and] at hx
            rcases hx with ((hx | hx) | hx) | hx
            · by_cases hη : η = true
              · simp only [hη, ↓reduceIte] at hx
                have hb6' : b = 6 := by simp [b, hη]
                split_ifs at hx <;> simp only [mem_insert, mem_singleton] at hx <;>
                  (rcases hx with rfl | rfl | rfl <;>
                    refine ⟨by dsimp only; omega, by dsimp only; omega,
                      by dsimp only; omega, by dsimp only; omega⟩)
              · simp [hη] at hx
            · exact ⟨by omega, fun _ _ => hx.2.2, by omega, by omega⟩
            · exact ⟨by omega, by omega, fun _ _ => hx.2.2, by omega⟩
            · exact ⟨by omega, by omega, by omega, fun _ => hx.2⟩
          rcases mem_union.mp hedge with hc | hm
          · rcases mem_image.mp hc with ⟨k, _, hk⟩
            have h1 : canonPos r η i ∈ cycleEdge (canonPos r η) k := hk ▸ mem_insert_self _ _
            have h2 : canonPos r η j ∈ cycleEdge (canonPos r η) k := hk ▸ mem_insert_of_mem (mem_singleton_self _)
            simp only [cycleEdge, mem_insert, mem_singleton] at h1 h2
            have hadj : (j.val = (i.val + 1) % n) ∨ (i.val = (j.val + 1) % n) := by
              rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
              · exact (hne_ij ((canonPos r η).injective (h1.trans h2.symm))).elim
              · left; rw [(canonPos r η).injective h1]; exact congrArg Fin.val ((canonPos r η).injective h2)
              · right; rw [(canonPos r η).injective h2]; exact congrArg Fin.val ((canonPos r η).injective h1)
              · exact (hne_ij ((canonPos r η).injective (h1.trans h2.symm))).elim
            have hno_adj : ∀ x ∈ S6 ∪ Stri ∪ Sdia ∪ Ssuf, ∀ y ∈ S6 ∪ Stri ∪ Sdia ∪ Ssuf,
                y.val ≠ (x.val + 1) % n := by
              intro x hx y hy
              have px := hprop_x x hx; have py := hprop_x y hy
              by_cases hwrap : x.val + 1 < n
              · rw [Nat.mod_eq_of_lt hwrap]
                by_cases h1 : x.val < b
                · by_cases h1' : x.val + 1 < b
                  · intro heq
                    have hx6 : x ∈ S6 := by
                      simp only [mem_union, Stri, Sdia, Ssuf, mem_filter, mem_univ, true_and] at hx
                      rcases hx with ((hx | hx) | hx) | hx <;> (try exact hx) <;> omega
                    have hy6 : y ∈ S6 := by
                      simp only [mem_union, Stri, Sdia, Ssuf, mem_filter, mem_univ, true_and] at hy
                      rcases hy with ((hy | hy) | hy) | hy <;> (try exact hy) <;> omega
                    by_cases hη : η = true
                    · simp only [S6, hη, ↓reduceIte] at hx6 hy6
                      split_ifs at hx6 hy6 <;> simp only [mem_insert, mem_singleton] at hx6 hy6 <;>
                        (rcases hx6 with rfl | rfl | rfl <;> rcases hy6 with rfl | rfl | rfl <;>
                          (dsimp only at heq; omega))
                    · simp [S6, hη] at hx6
                  · have := px.1 h1; omega
                · by_cases h2 : x.val < b + 12 * t'
                  · have := px.2.1 (by omega) h2
                    intro heq; by_cases h2' : x.val + 1 < b + 12 * t'
                    · have := py.2.1 (by omega) (by omega); omega
                    · omega
                  · by_cases h3 : x.val < b + 12 * t' + 8 * h'
                    · have := px.2.2.1 (by omega) h3
                      intro heq; by_cases h3' : x.val + 1 < b + 12 * t' + 8 * h'
                      · have := py.2.2.1 (by omega) (by omega); omega
                      · omega
                    · have := px.2.2.2 (by omega); intro heq; have := py.2.2.2 (by omega); omega
              · by_cases hs0 : s' = 0
                · by_cases hh0 : h' = 0
                  · by_cases ht0 : t' = 0
                    · omega
                    · have := px.2.1 (by omega) (by omega); omega
                  · have := px.2.2.1 (by omega) (by omega); omega
                · have := px.2.2.2 (by omega); omega
            rcases hadj with h | h
            · exact hno_adj i hi j hj h
            · exact hno_adj j hj i hi h
          · rcases mem_image.mp hm with ⟨k, _, hk⟩
            have h1 : canonPos r η i ∈ matchEdge (canonPos r η) (mkM (σ₁, σ₂)) k := hk ▸ mem_insert_self _ _
            have h2 : canonPos r η j ∈ matchEdge (canonPos r η) (mkM (σ₁, σ₂)) k := hk ▸ mem_insert_of_mem (mem_singleton_self _)
            simp only [matchEdge, mem_insert, mem_singleton] at h1 h2
            have hmat : mkM (σ₁, σ₂) i = j := by
              rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
              · exact (hne_ij ((canonPos r η).injective (h1.trans h2.symm))).elim
              · rw [(canonPos r η).injective h1, (canonPos r η).injective h2]
              · rw [(canonPos r η).injective h1, hvm.involution, (canonPos r η).injective h2]
              · exact (hne_ij ((canonPos r η).injective (h1.trans h2.symm))).elim
            have pi := hprop_x i hi; have pj := hprop_x j hj
            by_cases h1 : i.val < b
            · have hi6 : i ∈ S6 := by
                simp only [mem_union, Stri, Sdia, Ssuf, mem_filter, mem_univ, true_and] at hi
                rcases hi with ((hi | hi) | hi) | hi <;> (try exact hi) <;> omega
              by_cases hη : η = true
              · have hb6' : b = 6 := by simp [b, hη]
                have hval_j : j.val = sixMatch e i.val := by
                  rw [← hmat]; change (varMatchFun r η e t' ht'le σ₁ σ₂ M_suf i).val = _
                  dsimp only [varMatchFun]; rw [dite_eq_left h1]
                have hj6 : j ∈ S6 := by
                  have hjlt : j.val < 6 := hval_j ▸ sixMatch_lt (by omega)
                  simp only [mem_union, Stri, Sdia, Ssuf, mem_filter, mem_univ, true_and] at hj
                  rcases hj with ((hj | hj) | hj) | hj <;> (try exact hj) <;> omega
                simp only [S6, hη, ↓reduceIte] at hi6 hj6
                by_cases he0 : e = 0
                · simp only [ite_eq_left he0, mem_insert, mem_singleton] at hi6 hj6
                  rcases hi6 with rfl | rfl | rfl <;> rcases hj6 with rfl | rfl | rfl <;>
                    simp [sixMatch, he0] at hval_j
                · simp only [ite_eq_right he0, mem_insert, mem_singleton] at hi6 hj6
                  rcases hi6 with rfl | rfl <;> rcases hj6 with rfl | rfl <;>
                    simp [sixMatch, he0] at hval_j
              · simp [S6, hη] at hi6
            · by_cases h2 : i.val < b + 12 * t'
              · have hm := pi.2.1 (by omega) h2
                have hmj : b ≤ j.val ∧ j.val < b + 12 * t' ∧ (j.val - b) % 3 = 2 := by
                  have hjv : j.val = (varMatchFun r η e t' ht'le σ₁ σ₂ M_suf i).val := by rw [← hmat]; rfl
                  rw [hjv]
                  dsimp only [varMatchFun]
                  rw [dite_eq_right h1, dite_eq_left (by omega)]
                  simp only [hb_eq]
                  have hk : (i.val - b) % 12 = 0 ∨ (i.val - b) % 12 = 3 ∨
                      (i.val - b) % 12 = 6 ∨ (i.val - b) % 12 = 9 := by omega
                  rcases hk with hk | hk | hk | hk <;> (rw [hk]; simp only [Fin.val_mk]; omega)
                have := pj.2.1 hmj.1 hmj.2.1; omega
              · have hmv : j.val = exactMatchFun r η d i.val := by
                  rw [← hmat]; change (varMatchFun r η e t' ht'le σ₁ σ₂ M_suf i).val = _
                  dsimp only [varMatchFun]
                  rw [dite_eq_right h1, dite_eq_right (by omega)]
                  have hv := hMsuf_val ⟨i.val - b - 12 * t', by omega⟩
                  have heq : (⟨b + 12 * t' + (i.val - b - 12 * t'), by omega⟩ : Fin n) = i :=
                    Fin.ext (by dsimp only; omega)
                  exact hv.trans (congrArg (fun x => (exM x).val) heq)
                dsimp only [exactMatchFun] at hmv
                rw [hpar_eq] at hmv; simp only [hb_eq] at hmv
                have h2' : ¬ i.val - b < 12 * t' := by omega
                rw [ite_eq_right h1, ite_eq_right h2'] at hmv
                by_cases h3 : i.val < b + 12 * t' + 8 * h'
                · have h3' : i.val - b < 12 * t' + 8 * h' := by omega
                  rw [ite_eq_left h3'] at hmv
                  have hi8 := pi.2.2.1 (by omega) h3
                  have hq : (i.val - b - 12 * t') / 4 < 2 * h' := by omega
                  have hm4_lt : (i.val - b - 12 * t') % 4 < 4 := Nat.mod_lt _ (by omega)
                  have hj_in : b + 12 * t' ≤ j.val ∧ j.val < b + 12 * t' + 8 * h' := by
                    by_cases hlt2 : (i.val - b - 12 * t') % 4 < 2
                    · rw [ite_eq_left hlt2] at hmv; omega
                    · rw [ite_eq_right hlt2] at hmv; omega
                  have hj8 := pj.2.2.1 hj_in.1 hj_in.2
                  rcases hi8 with hm8 | hm8 | hm8
                  · have hm4 : (i.val - b - 12 * t') % 4 = 0 := by omega
                    rw [hm4] at hmv; rw [ite_eq_left (show (0 : ℕ) < 2 by decide)] at hmv; omega
                  · have hm4 : (i.val - b - 12 * t') % 4 = 3 := by omega
                    rw [hm4] at hmv; rw [ite_eq_right (show ¬ (3 : ℕ) < 2 by decide)] at hmv; omega
                  · have hm4 : (i.val - b - 12 * t') % 4 = 1 := by omega
                    rw [hm4] at hmv; rw [ite_eq_left (show (1 : ℕ) < 2 by decide)] at hmv; omega
                · have h3' : ¬ i.val - b < 12 * t' + 8 * h' := by omega
                  rw [ite_eq_right h3'] at hmv
                  have hi2 := pi.2.2.2 (by omega)
                  have hm4 : (i.val - b - 12 * t' - 8 * h') % 4 = 0 ∨
                      (i.val - b - 12 * t' - 8 * h') % 4 = 2 := by omega
                  rcases hm4 with hm4 | hm4
                  · rw [hm4, ite_eq_left rfl] at hmv
                    have hj_in : b + 12 * t' + 8 * h' ≤ j.val := by omega
                    have hj2 := pj.2.2.2 hj_in; omega
                  · rw [hm4] at hmv
                    rw [ite_eq_right (show (2 : ℕ) ≠ 0 by decide),
                      ite_eq_right (show (2 : ℕ) ≠ 1 by decide),
                      ite_eq_left (show (2 : ℕ) = 2 by rfl)] at hmv
                    have hj_in : b + 12 * t' + 8 * h' ≤ j.val := by omega
                    have hj2 := pj.2.2.2 hj_in; omega
        have hI0_card : I0.card = ((if η then 3 else 0) - e) + 4 * t' + 3 * h' + 2 * s' := by
          rw [card_image_of_injective _ (canonPos r η).injective]
          have hS6_lt : ∀ x ∈ S6, x.val < b := by
            intro x hx
            by_cases hη : η = true
            · have hb6' : b = 6 := by simp [b, hη]
              simp only [S6, hη, ↓reduceIte] at hx
              split_ifs at hx <;> simp only [mem_insert, mem_singleton] at hx <;>
                (rcases hx with rfl | rfl | rfl <;> dsimp only <;> omega)
            · simp [S6, hη] at hx
          have hd1 : Disjoint S6 Stri := disjoint_left.mpr fun x h1 h2 => by
            have := hS6_lt x h1; have := (mem_filter.mp h2).2.1; omega
          have hd2 : Disjoint (S6 ∪ Stri) Sdia := disjoint_left.mpr fun x h1 h2 => by
            have := (mem_filter.mp h2).2.1
            rcases mem_union.mp h1 with h1 | h1
            · have := hS6_lt x h1; omega
            · have := (mem_filter.mp h1).2.2.1; omega
          have hd3 : Disjoint (S6 ∪ Stri ∪ Sdia) Ssuf := disjoint_left.mpr fun x h1 h2 => by
            have := (mem_filter.mp h2).2.1
            rcases mem_union.mp h1 with h1 | h1
            · rcases mem_union.mp h1 with h1 | h1
              · have := hS6_lt x h1; omega
              · have := (mem_filter.mp h1).2.2.1; omega
            · have := (mem_filter.mp h1).2.2.1; omega
          rw [card_union_of_disjoint hd3, card_union_of_disjoint hd2, card_union_of_disjoint hd1]
          have hS6c : S6.card = (if η then 3 else 0) - e := by
            by_cases hη : η = true
            · simp only [S6, hη, ↓reduceIte]
              by_cases he0 : e = 0
              · rw [ite_eq_left he0, he0]
                rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
                · intro h; simp only [mem_singleton, Fin.mk.injEq] at h; omega
                · intro h; simp only [mem_insert, mem_singleton, Fin.mk.injEq] at h; omega
              · have he1 : e = 1 := by simp [hη] at he_le; omega
                rw [ite_eq_right he0, he1]
                rw [card_insert_of_notMem, card_singleton]
                intro h; simp only [mem_singleton, Fin.mk.injEq] at h; omega
            · simp [S6, hη]
          have hStric : Stri.card = 4 * t' := by
            have hbij : Stri.card = (univ : Finset (Fin (4 * t'))).card := by
              refine card_bij (fun x hx => ⟨(x.val - b) / 3, by have := (mem_filter.mp hx).2; omega⟩) ?_ ?_ ?_
              · intro _ _; exact mem_univ _
              · intro x hx y hy heq
                have := (mem_filter.mp hx).2; have := (mem_filter.mp hy).2
                have hv := congrArg Fin.val heq; dsimp only at hv
                have := Nat.div_add_mod (x.val - b) 3
                have := Nat.div_add_mod (y.val - b) 3
                exact Fin.ext (by omega)
              · intro k _
                refine ⟨⟨b + 3 * k.val, by omega⟩,
                  mem_filter.mpr ⟨mem_univ _, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩,
                  Fin.ext (by dsimp only; omega)⟩
            simpa using hbij
          have hSdiac : Sdia.card = 3 * h' := by
            have hbij : Sdia.card = (univ : Finset (Fin h' × Fin 3)).card := by
              refine card_bij (fun x hx => (⟨(x.val - b - 12 * t') / 8, by have := (mem_filter.mp hx).2; omega⟩,
                if (x.val - b - 12 * t') % 8 = 0 then ⟨0, by omega⟩
                else if (x.val - b - 12 * t') % 8 = 3 then ⟨1, by omega⟩
                else ⟨2, by omega⟩)) ?_ ?_ ?_
              · intro _ _; exact mem_univ _
              · intro x hx y hy heq
                have hx' := (mem_filter.mp hx).2; have hy' := (mem_filter.mp hy).2
                have h1 := congrArg (fun p => p.1.val) heq
                have h2 := congrArg (fun p => p.2.val) heq
                dsimp only at h1 h2
                have hdx := Nat.div_add_mod (x.val - b - 12 * t') 8
                have hdy := Nat.div_add_mod (y.val - b - 12 * t') 8
                rcases hx'.2.2 with hx8 | hx8 | hx8 <;> rcases hy'.2.2 with hy8 | hy8 | hy8 <;>
                  (simp only [hx8, hy8] at h2; try norm_num at h2) <;>
                  exact Fin.ext (by omega)
              · rintro ⟨g, c⟩ _
                let off := if c.val = 0 then 0 else if c.val = 1 then 3 else 5
                have hoff_le : off ≤ 5 := by dsimp only [off]; split_ifs <;> omega
                refine ⟨⟨b + 12 * t' + 8 * g.val + off, by omega⟩,
                  mem_filter.mpr ⟨mem_univ _, by dsimp only; omega, by dsimp only; omega, ?_⟩, ?_⟩
                · dsimp only
                  have hc3 : c.val = 0 ∨ c.val = 1 ∨ c.val = 2 := by omega
                  rcases hc3 with hc | hc | hc
                  · have : off = 0 := by simp [off, hc]
                    rw [this]; omega
                  · have : off = 3 := by simp [off, hc]
                    rw [this]; omega
                  · have : off = 5 := by simp [off, hc]
                    rw [this]; omega
                · have hc3 : c.val = 0 ∨ c.val = 1 ∨ c.val = 2 := by omega
                  rcases hc3 with hc | hc | hc
                  · have hoff0 : off = 0 := by simp [off, hc]
                    have hsub : b + 12 * t' + 8 * g.val + off - b - 12 * t' = 8 * g.val := by omega
                    refine Prod.ext (Fin.ext (by dsimp only; rw [hsub]; omega))
                      (Fin.ext (by dsimp only; rw [hsub, Nat.mul_mod_right]; simp [hc]))
                  · have hoff3 : off = 3 := by simp [off, hc]
                    have hsub : b + 12 * t' + 8 * g.val + off - b - 12 * t' = 8 * g.val + 3 := by omega
                    refine Prod.ext (Fin.ext (by dsimp only; rw [hsub]; omega))
                      (Fin.ext (by dsimp only; rw [hsub, Nat.mul_add_mod]; simp [hc]))
                  · have hoff5 : off = 5 := by simp [off, hc]
                    have hsub : b + 12 * t' + 8 * g.val + off - b - 12 * t' = 8 * g.val + 5 := by omega
                    refine Prod.ext (Fin.ext (by dsimp only; rw [hsub]; omega))
                      (Fin.ext (by dsimp only; rw [hsub, Nat.mul_add_mod]; simp [hc]))
            simpa [mul_comm] using hbij
          have hSsufc : Ssuf.card = 2 * s' := by
            have hbij : Ssuf.card = (univ : Finset (Fin (2 * s'))).card := by
              refine card_bij (fun x hx => ⟨(x.val - b - 12 * t' - 8 * h') / 2, by have := (mem_filter.mp hx).2; omega⟩) ?_ ?_ ?_
              · intro _ _; exact mem_univ _
              · intro x hx y hy heq
                have := (mem_filter.mp hx).2; have := (mem_filter.mp hy).2
                have hv := congrArg Fin.val heq; dsimp only at hv
                have := Nat.div_add_mod (x.val - b - 12 * t' - 8 * h') 2
                have := Nat.div_add_mod (y.val - b - 12 * t' - 8 * h') 2
                exact Fin.ext (by omega)
              · intro k _
                refine ⟨⟨b + 12 * t' + 8 * h' + 2 * k.val, by omega⟩,
                  mem_filter.mpr ⟨mem_univ _, by dsimp only; omega, by dsimp only; omega⟩,
                  Fin.ext (by dsimp only; omega)⟩
            simpa using hbij
          rw [hS6c, hStric, hSdiac, hSsufc]
        have hle := indep_card_le_maxIndep hI0_ind
        rw [hI0_card] at hle; omega
      have hmax_eq : maxIndep (cycleMatchingGraph (canonPos r η) (mkM (σ₁, σ₂))) =
          2 * r + (if η then 3 else 0) - d := by omega
      rw [hmax_eq]; cases η <;> simp_all [b, n] <;> omega
    have hmkM_inj : Function.Injective mkM := by
      rintro ⟨σ₁, σ₂⟩ ⟨τ₁, τ₂⟩ heq
      have hfeq := congrArg DFunLike.coe heq
      have h1 : σ₁ = τ₁ := by
        ext g
        have hval := congrArg Fin.val (congrFun hfeq ⟨b + 12 * g.val + 1, by omega⟩)
        have hL := varMatchFun_tri (η := η) e ht'le σ₁ σ₂ M_suf ⟨b + 12 * g.val + 1, by omega⟩
          (by dsimp only [b]; omega) (by dsimp only [b]; omega)
        have hR := varMatchFun_tri (η := η) e ht'le τ₁ τ₂ M_suf ⟨b + 12 * g.val + 1, by omega⟩
          (by dsimp only [b]; omega) (by dsimp only [b]; omega)
        dsimp only at hL hR; simp only [hb_eq] at hL hR
        have hm : (b + 12 * g.val + 1 - b) % 12 = 1 := by omega
        have hd : (b + 12 * g.val + 1 - b) / 12 = g.val := by omega
        simp only [hm, hd, Fin.eta] at hL hR
        change (varMatchFun r η e t' ht'le σ₁ σ₂ M_suf _).val = (varMatchFun r η e t' ht'le τ₁ τ₂ M_suf _).val at hval
        rw [hL, hR] at hval
        have h12 := Nat.add_left_cancel (Nat.add_right_cancel hval)
        omega
      have h2 : σ₂ = τ₂ := by
        ext g
        have hval := congrArg Fin.val (congrFun hfeq ⟨b + 12 * g.val + 7, by omega⟩)
        have hL := varMatchFun_tri (η := η) e ht'le σ₁ σ₂ M_suf ⟨b + 12 * g.val + 7, by omega⟩
          (by dsimp only [b]; omega) (by dsimp only [b]; omega)
        have hR := varMatchFun_tri (η := η) e ht'le τ₁ τ₂ M_suf ⟨b + 12 * g.val + 7, by omega⟩
          (by dsimp only [b]; omega) (by dsimp only [b]; omega)
        dsimp only at hL hR; simp only [hb_eq] at hL hR
        have hm : (b + 12 * g.val + 7 - b) % 12 = 7 := by omega
        have hd : (b + 12 * g.val + 7 - b) / 12 = g.val := by omega
        simp only [hm, hd, Fin.eta] at hL hR
        change (varMatchFun r η e t' ht'le σ₁ σ₂ M_suf _).val = (varMatchFun r η e t' ht'le τ₁ τ₂ M_suf _).val at hval
        rw [hL, hR] at hval
        have h12 := Nat.add_left_cancel (Nat.add_right_cancel hval)
        omega
      rw [h1, h2]
    let M_set : Finset (Equiv.Perm (Fin n)) :=
      ((univ : Finset (Equiv.Perm (Fin t') × Equiv.Perm (Fin t')))).image mkM
    have hM_card : M_set.card = (t'.factorial) ^ 2 := by
      rw [card_image_of_injective _ hmkM_inj, card_univ, Fintype.card_prod,
        Fintype.card_perm, Fintype.card_fin, sq]
    have hY_nat : (r.factorial) ^ 4 * (t'.factorial) ^ 2 ≤ 3 * n * 2 ^ n * (touredY r η d).card := by
      rw [← hM_card]
      exact hlift M_set fun M hM => by
        rcases mem_image.mp hM with ⟨⟨σ₁, σ₂⟩, _, rfl⟩
        exact hmkM_props σ₁ σ₂
    have hY_pos : 0 < (touredY r η d).card := by
      by_contra h0
      have h0' : (touredY r η d).card = 0 := by omega
      rw [h0', mul_zero] at hY_nat
      have : 0 < (r.factorial) ^ 4 * (t'.factorial) ^ 2 := by positivity
      omega
    have hlog_nat : 4 * Real.log (r.factorial : ℝ) + 2 * Real.log (t'.factorial : ℝ) ≤
        Real.log (3 * (n : ℝ) * (2 : ℝ) ^ n) + Real.log ((touredY r η d).card : ℝ) := by
      generalize hYc : (touredY r η d).card = Yc at hY_nat hY_pos ⊢
      have hreal : ((r.factorial : ℝ) ^ 4 * (t'.factorial : ℝ) ^ 2) ≤
          (3 * (n : ℝ) * (2 : ℝ) ^ n) * (Yc : ℝ) := by exact_mod_cast hY_nat
      have h1 := Real.log_le_log (by positivity) hreal
      rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_pow, Real.log_pow] at h1
      push_cast at h1; linarith
    have hfac_r := log_factorial_ge r n (by omega)
    have hfac_t' := log_factorial_ge t' n (by omega)
    have hcoef : B_bound n d - 80000 ≤ (4 * r + 2 * t' : ℝ) := by
      unfold B_bound
      have h3D0 : 2 * r ≤ 3 * D₀ + 60000 := by
        by_cases h0 : 25 * D₀ ≤ 4 * r
        · have ht0 : t_raw = 0 := by simp [t_raw, h0]
          omega
        · have ht_def : t_raw = (25 * D₀ - 4 * r + 37) / 38 := by simp [t_raw, h0]
          omega
      have h2t' : D₀ ≤ 2 * t' + 3 := by
        have hdef : exactParams r η d = (e, t', h', s') := hpar_eq
        dsimp only [exactParams] at hdef
        split_ifs at hdef <;> (simp only [Prod.mk.injEq] at hdef; rcases hdef with ⟨_, rfl, rfl, rfl⟩; omega)
      have hn_le : (n : ℝ) ≤ 4 * (r : ℝ) + 6 := by
        have : n ≤ 4 * r + 6 := by omega
        exact_mod_cast this
      have hn_ge4 : 4 * (r : ℝ) ≤ (n : ℝ) := by
        have : 4 * r ≤ n := by omega
        exact_mod_cast this
      have hd_D0 : (D₀ : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Nat.sub_le d e)
      have h3D0' : 2 * (r : ℝ) ≤ 3 * (D₀ : ℝ) + 60000 := by exact_mod_cast h3D0
      have h2t'' : (D₀ : ℝ) ≤ 2 * (t' : ℝ) + 3 := by exact_mod_cast h2t'
      have hmax_ge : (d : ℝ) - (n : ℝ) / 25 ≤ max (0 : ℝ) ((d : ℝ) - (n : ℝ) / 25) := le_max_right _ _
      linarith
    have hover : Real.log (3 * (n : ℝ) * (2 : ℝ) ^ n) ≤ 3 * (n : ℝ) := by
      rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by norm_num) hnpos.ne', Real.log_pow]
      have hlog3 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
      have hlogn : Real.log n ≤ n := by linarith [Real.log_le_sub_one_of_pos hnpos]
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hn16 : (16 : ℝ) ≤ n := by exact_mod_cast hn_ge
      nlinarith
    simp only [Real.logb]
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_one] at this; linarith
    have hlogn_le_n : Real.log n / Real.log 2 ≤ n := by
      rw [div_le_iff₀ hlog2_pos]
      have hpow : (n : ℝ) ≤ (2 : ℝ) ^ n := by
        have hnat : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
        exact_mod_cast hnat
      have h1 := Real.log_le_log hnpos hpow
      rwa [Real.log_pow] at h1
    have hlog_tight : (B_bound n d - 80000) * (Real.log n / Real.log 2) - 18 * (n : ℝ) ≤
        Real.log ((touredY r η d).card : ℝ) / Real.log 2 := by
      have h1 : (B_bound n d - 80000) * Real.log n - 9 * (n : ℝ) ≤
          Real.log ((touredY r η d).card : ℝ) := by
        have hsum_fac : (4 * r + 2 * t' : ℝ) * Real.log n - 6 * (n : ℝ) ≤
            4 * Real.log (r.factorial : ℝ) + 2 * Real.log (t'.factorial : ℝ) := by linarith
        have hB_mul : (B_bound n d - 80000) * Real.log n ≤ (4 * r + 2 * t' : ℝ) * Real.log n :=
          mul_le_mul_of_nonneg_right hcoef hlogn_pos.le
        linarith
      have h2 := div_le_div_of_nonneg_right h1 hlog2_pos.le
      rw [sub_div, mul_div_assoc] at h2
      have h9 : 9 * (n : ℝ) / Real.log 2 ≤ 18 * (n : ℝ) := by
        rw [div_le_iff₀ hlog2_pos]; nlinarith
      linarith
    nlinarith

/-- Lower bound on `|familyY r η d|`: for `r ≥ 4` and `d < (4*r + if η then 6 else 0)/6`,
`log₂ |familyY| ≥ B(n, d) * log₂ n - 80050 * n`. -/
theorem familyY_card_lower {r : ℕ} {η : Bool} {d : ℕ} (hr : 4 ≤ r)
    (hd : d < (4 * r + if η then 6 else 0) / 6) :
    let n := 4 * r + if η then 6 else 0
    B_bound n d * Real.logb 2 n - 80050 * (n : ℝ) ≤ Real.logb 2 ((familyY r η d).card : ℝ) := by
  have h := touredY_card_lower hr hd
  exact h.trans (Real.logb_le_logb_of_le (by norm_num)
    (Nat.cast_pos.mpr (touredY_pos hr hd)) (Nat.cast_le.mpr (card_le_card (filter_subset _ _))))

/-- A collection of representatives loses at most `log₂(n!) ≤ n log₂ n`. -/
private theorem representatives_card_lower {r d : ℕ} {η : Bool} (hr : 4 ≤ r)
    (hd : d < (4 * r + if η then 6 else 0) / 6)
    (Y : Finset (Finset (Finset (Vertex r η))))
    (rep : Represents Y (touredY r η d)) :
    let n := 4 * r + if η then 6 else 0
    0 < Y.card ∧ (B_bound n d - n) * Real.logb 2 n - 80050 * (n : ℝ) ≤ Real.logb 2 Y.card := by
  intro n
  let relabel := fun z : Finset (Finset (Vertex r η)) × Equiv.Perm (Vertex r η) =>
    z.1.image (Finset.image z.2)
  have sub : touredY r η d ⊆ (Y ×ˢ univ).image relabel := by
    intro G hG
    obtain ⟨H, hH, e, he⟩ := rep G hG
    exact mem_image.mpr ⟨(H, e), mem_product.mpr ⟨hH, mem_univ _⟩, he⟩
  have hcard := (card_le_card sub).trans card_image_le
  rw [card_product, card_univ, Fintype.card_perm, card_vertex] at hcard
  have hn : 0 < n := by dsimp [n]; omega
  have ht := touredY_pos hr hd
  have hY : 0 < Y.card := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hcard; omega
  refine ⟨hY, ?_⟩
  have hbound : (↑(touredY r η d).card : ℝ) ≤ (Y.card : ℝ) * (n : ℝ) ^ n := by
    exact_mod_cast hcard.trans (Nat.mul_le_mul_left _ (Nat.factorial_le_pow n))
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (Nat.cast_pos.mpr ht) hbound
  have hy0 : (Y.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hY).ne'
  have hn0 : (n : ℝ) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_pos.mpr hn).ne'
  rw [Real.logb_mul hy0 hn0, Real.logb_pow] at hlog
  have hlow : B_bound n d * Real.logb 2 n - 80050 * (n : ℝ) ≤
      Real.logb 2 (touredY r η d).card := touredY_card_lower hr hd
  linarith

/-! ### 3.7 Single-Output Counting Bound and Lower Tail for `F_G` and `F_G^*` -/

/-- Logarithmic form of `Multi.Counting.single`: on a finite input domain `D`,
the number of truth tables `f : Table D` with `Fits {f} s` is at most
`2 ^ (s * log₂ n + 30 * n)` whenever `Fintype.card D + 1 + s ≤ 4 * n` and `s ≤ 2 * n`. -/
theorem counting_single_log_le {D : Type} [Fintype D] (A : Finset (Table D))
    (s n : ℕ) (hn : 4 ≤ n) (hs : s ≤ 2 * n) (hN : Fintype.card D + 1 + s ≤ 4 * n)
    (hreal : ∀ f ∈ A, Fits {f} s) (hApos : 0 < A.card) :
    Real.logb 2 (A.card : ℝ) ≤ (s : ℝ) * Real.logb 2 n + 30 * (n : ℝ) := by
  have hcnt := Multi.Counting.single A s hreal
  let N := Fintype.card D + 1 + s
  have hN1 : 1 ≤ N := by omega
  have hreal_mono : ∀ k ≤ s,
      ((3 * (N : ℝ) ^ 2) ^ k) / (k.factorial : ℝ) ≤
      ((3 * (N : ℝ) ^ 2) ^ s) / (s.factorial : ℝ) := by
    intro k hk
    suffices h : ∀ d, k + d ≤ s →
        ((3 * (N : ℝ) ^ 2) ^ k) / (k.factorial : ℝ) ≤
        ((3 * (N : ℝ) ^ 2) ^ (k + d)) / ((k + d).factorial : ℝ) by
      simpa [Nat.add_sub_of_le hk] using h (s - k) (by omega)
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      refine (ih (by omega)).trans ?_
      rw [show k + (d + 1) = (k + d) + 1 by omega, pow_succ, Nat.factorial_succ, Nat.cast_mul]
      have hkd_le : ((k + d + 1 : ℕ) : ℝ) ≤ 3 * (N : ℝ) ^ 2 := by
        have h1 : k + d + 1 ≤ N := by omega
        have h2 : N ≤ 3 * N ^ 2 := by nlinarith
        exact_mod_cast h1.trans h2
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hfac_pos : (0 : ℝ) ≤ ((k + d).factorial : ℝ) := by positivity
      have hpow_pos : (0 : ℝ) ≤ (3 * (N : ℝ) ^ 2) ^ (k + d) := by positivity
      calc (3 * (N : ℝ) ^ 2) ^ (k + d) * (((k + d + 1 : ℕ) : ℝ) * ((k + d).factorial : ℝ))
          ≤ (3 * (N : ℝ) ^ 2) ^ (k + d) * ((3 * (N : ℝ) ^ 2) * ((k + d).factorial : ℝ)) := by gcongr
        _ = (3 * (N : ℝ) ^ 2) ^ (k + d) * (3 * (N : ℝ) ^ 2) * ((k + d).factorial : ℝ) := by ring
  have hA_real : (A.card : ℝ) ≤
      ((s + 1 : ℝ) * (N : ℝ)) * ((3 * (N : ℝ) ^ 2) ^ s / (s.factorial : ℝ)) := by
    have h1 : (A.card : ℝ) ≤ ∑ j ∈ range (s + 1),
        (((Fintype.card D + 1 + j) * (3 * (Fintype.card D + 1 + j) ^ 2) ^ j / j.factorial : ℕ) : ℝ) := by
      exact_mod_cast hcnt
    refine h1.trans ?_
    have h2 : ∑ j ∈ range (s + 1),
        (((Fintype.card D + 1 + j) * (3 * (Fintype.card D + 1 + j) ^ 2) ^ j / j.factorial : ℕ) : ℝ) ≤
        ∑ _j ∈ range (s + 1), (N : ℝ) * ((3 * (N : ℝ) ^ 2) ^ s / (s.factorial : ℝ)) := by
      refine sum_le_sum fun j hj => ?_
      have hjs : j ≤ s := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hdiv : (((Fintype.card D + 1 + j) * (3 * (Fintype.card D + 1 + j) ^ 2) ^ j / j.factorial : ℕ) : ℝ) ≤
          (((Fintype.card D + 1 + j) * (3 * (Fintype.card D + 1 + j) ^ 2) ^ j : ℕ) : ℝ) / (j.factorial : ℝ) :=
        Nat.cast_div_le
      refine hdiv.trans ?_
      push_cast
      rw [mul_div_assoc]
      have hnj : (Fintype.card D + 1 + j : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : Fintype.card D + 1 + j ≤ N)
      have h3 : (Fintype.card D + 1 + j : ℝ) * ((3 * (Fintype.card D + 1 + j : ℝ) ^ 2) ^ j / (j.factorial : ℝ)) ≤
          (N : ℝ) * ((3 * (N : ℝ) ^ 2) ^ j / (j.factorial : ℝ)) := by gcongr
      exact h3.trans (mul_le_mul_of_nonneg_left (hreal_mono j hjs) (by positivity))
    refine h2.trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    push_cast; ring_nf; exact le_rfl
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one] at this; linarith
  have hlogA : Real.log (A.card : ℝ) ≤ (s : ℝ) * Real.log n + 15 * (n : ℝ) := by
    have h1 := Real.log_le_log (Nat.cast_pos.mpr hApos) hA_real
    have h3N : Real.log (3 * (N : ℝ) ^ 2) = Real.log 3 + 2 * Real.log (N : ℝ) := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num
    rw [Real.log_mul (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity),
        Real.log_pow, h3N] at h1
    have hN_le : (N : ℝ) ≤ 4 * (n : ℝ) := by exact_mod_cast hN
    have hs_le : (s : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hs
    have hlogN : Real.log (N : ℝ) ≤ Real.log 4 + Real.log n := by
      calc Real.log (N : ℝ) ≤ Real.log (4 * (n : ℝ)) := Real.log_le_log (by positivity) hN_le
        _ = Real.log 4 + Real.log n := Real.log_mul (by norm_num) hnpos.ne'
    have hlog_pre : Real.log ((s + 1 : ℝ) * (N : ℝ)) ≤ 3 * (n : ℝ) := by
      have hsn : (s + 1 : ℝ) * (N : ℝ) ≤ (3 * (n : ℝ)) * (4 * (n : ℝ)) := by
        have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith
      have h2 := Real.log_le_log (by positivity) hsn
      have h12 : Real.log (3 * (n : ℝ) * (4 * (n : ℝ))) = Real.log 12 + 2 * Real.log n := by
        rw [show (3 * (n : ℝ)) * (4 * (n : ℝ)) = 12 * (n : ℝ) ^ 2 by ring,
          Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num
      rw [h12] at h2
      have hlog12 : Real.log 12 ≤ 4 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 12 / 4)
        have h4 : Real.log 4 ≤ 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [Real.log_div (by norm_num) (by norm_num)] at this; linarith
      have hlogn : Real.log n ≤ n := by linarith [Real.log_le_sub_one_of_pos hnpos]
      have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hfac := log_factorial_ge s n (by omega)
    have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlog3 : Real.log 3 ≤ 3 / 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
      rw [Real.log_div (by norm_num) (by norm_num)] at this; linarith
    have hlog4_le : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num; linarith
    nlinarith
  rw [Real.logb, Real.logb]
  have hdiv := div_le_div_of_nonneg_right hlogA hlog2_pos.le
  rw [add_div, mul_div_assoc] at hdiv
  have h15 : 15 * (n : ℝ) / Real.log 2 ≤ 30 * (n : ℝ) := by
    rw [div_le_iff₀ hlog2_pos]; nlinarith
  linarith

/-- Common two-encoding estimate for a subfamily with a logarithmic count. -/
private theorem subfamily_tail {r : ℕ} {η : Bool} {m d : ℕ}
    (hr : 4 ≤ r) (Y : Finset (Finset (Finset (Vertex r η)))) (sub : Y ⊆ familyY r η d)
    (hY_pos : 0 < Y.card) (B : ℝ)
    (hB_le : B ≤ (3 * ((4 * r + if η then 6 else 0 : ℕ) : ℝ)) / 2)
    (hY_low : B * Real.logb 2 (4 * r + if η then 6 else 0 : ℕ) -
      80050 * ((4 * r + if η then 6 else 0 : ℕ) : ℝ) ≤ Real.logb 2 Y.card)
    (hm_fit : 2 * Fintype.card (GridBit m) + 1 + 2 * (4 * r + if η then 6 else 0) ≤
      4 * (4 * r + if η then 6 else 0))
    (cell : Vertex r η → Grid m) (hcell : ValidCells cell)
    (s : ℕ) (hs_le : (s : ℝ) ≤ B -
      80082 * ((4 * r + if η then 6 else 0 : ℕ) : ℝ) /
        Real.logb 2 ((4 * r + if η then 6 else 0 : ℕ) : ℝ)) :
    let Bad := Y.filter fun G =>
      Fits {edgeOr (label cell) G} s ∨ Fits {maskedEdgeOr (label cell) G} s
    (Bad.card : ℝ) ≤ (Y.card : ℝ) * (2 : ℝ) ^ (-((4 * r + if η then 6 else 0 : ℕ) : ℤ)) := by
  let n := 4 * r + if η then 6 else 0
  let Bad1 := Y.filter fun G => Fits {edgeOr (label cell) G} s
  let Bad2 := Y.filter fun G => Fits {maskedEdgeOr (label cell) G} s
  let Bad := Y.filter fun G =>
    Fits {edgeOr (label cell) G} s ∨ Fits {maskedEdgeOr (label cell) G} s
  have hBad_sub : Bad ⊆ Bad1 ∪ Bad2 := fun G hG => by
    obtain ⟨hGY, h1 | h2⟩ := mem_filter.mp hG
    · exact mem_union_left _ (mem_filter.mpr ⟨hGY, h1⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hGY, h2⟩)
  have hBad_card : Bad.card ≤ Bad1.card + Bad2.card :=
    (card_le_card hBad_sub).trans (card_union_le Bad1 Bad2)
  have hn16 : 16 ≤ n := by cases η <;> simp [n] <;> omega
  change B ≤ (3 * (n : ℝ)) / 2 at hB_le
  change B * Real.logb 2 n - 80050 * (n : ℝ) ≤ Real.logb 2 Y.card at hY_low
  have hlogb_pos : 0 < Real.logb 2 n :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n))
  have hs_le' : (s : ℝ) ≤ B - 80082 * (n : ℝ) / Real.logb 2 n := hs_le
  have hs_2n : s ≤ 2 * n := by
    have hnonneg : (0 : ℝ) ≤ 80082 * (n : ℝ) / Real.logb 2 n := by positivity
    have hs_real : (s : ℝ) ≤ 2 * (n : ℝ) := by linarith
    exact_mod_cast hs_real
  have hsep : Sep2 (label cell) := label_sep2 hcell
  have hBad1_le : (Bad1.card : ℝ) ≤ (2 : ℝ) ^ ((s : ℝ) * Real.logb 2 n + 30 * (n : ℝ)) := by
    rcases eq_or_ne Bad1.card 0 with h0 | hpos
    · rw [h0, Nat.cast_zero]; positivity
    · let A1 : Finset (Table (GridBit m)) := Bad1.image (edgeOr (label cell))
      have hA1_card : A1.card = Bad1.card := by
        refine card_image_of_injOn fun G₁ hG₁ G₂ hG₂ heq => ?_
        have h1 := (mem_filter.mp (sub (mem_filter.mp hG₁).1)).2
        have h2 := (mem_filter.mp (sub (mem_filter.mp hG₂).1)).2
        exact edgeOr_injective hsep h1.1 h1.2.2.1 h2.1 h2.2.2.1 heq
      have hA1_pos : 0 < A1.card := by rw [hA1_card]; exact Nat.pos_of_ne_zero hpos
      have hD1 : Fintype.card (GridBit m) + 1 + s ≤ 4 * n := by omega
      have hlog := counting_single_log_le A1 s n (by omega) hs_2n hD1
        (fun f hf => by rcases mem_image.mp hf with ⟨G, hG, rfl⟩; exact (mem_filter.mp hG).2)
        hA1_pos
      rw [hA1_card] at hlog
      calc (Bad1.card : ℝ) = (2 : ℝ) ^ (Real.logb 2 (Bad1.card : ℝ)) :=
            (Real.rpow_logb (by norm_num) (by norm_num) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hpos))).symm
        _ ≤ (2 : ℝ) ^ ((s : ℝ) * Real.logb 2 n + 30 * (n : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog
  have hBad2_le : (Bad2.card : ℝ) ≤ (2 : ℝ) ^ ((s : ℝ) * Real.logb 2 n + 30 * (n : ℝ)) := by
    rcases eq_or_ne Bad2.card 0 with h0 | hpos
    · rw [h0, Nat.cast_zero]; positivity
    · let A2 : Finset (Table (GridBit m ⊕ GridBit m)) := Bad2.image (maskedEdgeOr (label cell))
      have hA2_card : A2.card = Bad2.card := by
        refine card_image_of_injOn fun G₁ hG₁ G₂ hG₂ heq => ?_
        have h1 := (mem_filter.mp (sub (mem_filter.mp hG₁).1)).2
        have h2 := (mem_filter.mp (sub (mem_filter.mp hG₂).1)).2
        exact maskedEdgeOr_injective hsep h1.1 h1.2.2.1 h2.1 h2.2.2.1 heq
      have hA2_pos : 0 < A2.card := by rw [hA2_card]; exact Nat.pos_of_ne_zero hpos
      have hD2 : Fintype.card (GridBit m ⊕ GridBit m) + 1 + s ≤ 4 * n := by
        rw [Fintype.card_sum]; omega
      have hlog := counting_single_log_le A2 s n (by omega) hs_2n hD2
        (fun f hf => by rcases mem_image.mp hf with ⟨G, hG, rfl⟩; exact (mem_filter.mp hG).2)
        hA2_pos
      rw [hA2_card] at hlog
      calc (Bad2.card : ℝ) = (2 : ℝ) ^ (Real.logb 2 (Bad2.card : ℝ)) :=
            (Real.rpow_logb (by norm_num) (by norm_num) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hpos))).symm
        _ ≤ (2 : ℝ) ^ ((s : ℝ) * Real.logb 2 n + 30 * (n : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog
  have hY_rpow : (2 : ℝ) ^ (B * Real.logb 2 n - 80050 * (n : ℝ)) ≤ (Y.card : ℝ) := by
    calc (2 : ℝ) ^ (B * Real.logb 2 n - 80050 * (n : ℝ))
        ≤ (2 : ℝ) ^ (Real.logb 2 (Y.card : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hY_low
      _ = (Y.card : ℝ) := Real.rpow_logb (by norm_num) (by norm_num) (Nat.cast_pos.mpr hY_pos)
  have hexp_le : (s : ℝ) * Real.logb 2 n + 30 * (n : ℝ) + 1 ≤
      (B * Real.logb 2 n - 80050 * (n : ℝ)) - (n : ℝ) := by
    have hmul : (s : ℝ) * Real.logb 2 n ≤
        (B - 80082 * (n : ℝ) / Real.logb 2 n) * Real.logb 2 n :=
      mul_le_mul_of_nonneg_right hs_le' hlogb_pos.le
    rw [sub_mul, div_mul_cancel₀ _ hlogb_pos.ne'] at hmul
    have hn16' : (16 : ℝ) ≤ n := by exact_mod_cast hn16
    linarith
  calc (Bad.card : ℝ) ≤ (Bad1.card : ℝ) + (Bad2.card : ℝ) := by exact_mod_cast hBad_card
    _ ≤ (2 : ℝ) ^ ((s : ℝ) * Real.logb 2 n + 30 * (n : ℝ)) +
        (2 : ℝ) ^ ((s : ℝ) * Real.logb 2 n + 30 * (n : ℝ)) := add_le_add hBad1_le hBad2_le
    _ = (2 : ℝ) ^ ((s : ℝ) * Real.logb 2 n + 30 * (n : ℝ) + 1) := by
        rw [Real.rpow_add (by norm_num) ((s : ℝ) * Real.logb 2 n + 30 * (n : ℝ)) 1,
          Real.rpow_one]; ring
    _ ≤ (2 : ℝ) ^ ((B * Real.logb 2 n - 80050 * (n : ℝ)) - (n : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
    _ = (2 : ℝ) ^ (B * Real.logb 2 n - 80050 * (n : ℝ)) * (2 : ℝ) ^ (-(n : ℤ)) := by
        rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num),
          zpow_neg, zpow_natCast, Real.rpow_natCast]
    _ ≤ (Y.card : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) := by gcongr

/-- Lower tail for `F_G` and `F_G^*` on `familyY r η d`:
at threshold `s ≤ B(n, d) - 80082 * n / log₂ n`, the fraction of graphs in `familyY r η d`
for which either `edgeOr (label cell) G` or `maskedEdgeOr (label cell) G` has circuit size `≤ s`
is at most `2 ^ (-n)`. -/
theorem adjacent_lower_tail {r : ℕ} {η : Bool} {m d : ℕ}
    (hr : 4 ≤ r) (hd : d < (4 * r + if η then 6 else 0) / 6)
    (hm_fit : 2 * Fintype.card (GridBit m) + 1 + 2 * (4 * r + if η then 6 else 0) ≤
      4 * (4 * r + if η then 6 else 0))
    (cell : Vertex r η → Grid m) (hcell : ValidCells cell)
    (s : ℕ) (hs_le : (s : ℝ) ≤ B_bound (4 * r + if η then 6 else 0) d -
      80082 * ((4 * r + if η then 6 else 0 : ℕ) : ℝ) /
        Real.logb 2 ((4 * r + if η then 6 else 0 : ℕ) : ℝ)) :
    let Y := familyY r η d
    let Bad := Y.filter fun G =>
      Fits {edgeOr (label cell) G} s ∨ Fits {maskedEdgeOr (label cell) G} s
    (Bad.card : ℝ) ≤ (Y.card : ℝ) * (2 : ℝ) ^ (-((4 * r + if η then 6 else 0 : ℕ) : ℤ)) := by
  have sub : touredY r η d ⊆ familyY r η d := filter_subset _ _
  have hpos := (touredY_pos hr hd).trans_le (card_le_card sub)
  refine subfamily_tail (d := d) hr (familyY r η d) (fun _ h => h) hpos _ ?_ (familyY_card_lower hr hd)
    hm_fit cell hcell s hs_le
  unfold B_bound
  exact sub_le_self _ (by positivity)

/-- Both the canonical cycle and any set meeting every isomorphism class
retain the two-encoding tail with coefficient `B(n,d) - n`. -/
theorem adjacent_variant_tail {r : ℕ} {η : Bool} {m d : ℕ}
    (hr : 4 ≤ r) (hd : d < (4 * r + if η then 6 else 0) / 6)
    (hm_fit : 2 * Fintype.card (GridBit m) + 1 + 2 * (4 * r + if η then 6 else 0) ≤
      4 * (4 * r + if η then 6 else 0))
    (cell : Vertex r η → Grid m) (hcell : ValidCells cell)
    (s : ℕ) (hs : (s : ℝ) ≤ B_bound (4 * r + if η then 6 else 0) d -
      ((4 * r + if η then 6 else 0 : ℕ) : ℝ) -
      80082 * ((4 * r + if η then 6 else 0 : ℕ) : ℝ) /
        Real.logb 2 ((4 * r + if η then 6 else 0 : ℕ) : ℝ)) :
    let n := 4 * r + if η then 6 else 0
    let good := fun Y : Finset (Finset (Finset (Vertex r η))) =>
      0 < Y.card ∧ (B_bound n d - n) * Real.logb 2 n - 80050 * (n : ℝ) ≤ Real.logb 2 Y.card ∧
      (↑(Y.filter fun G => Fits {edgeOr (label cell) G} s ∨
        Fits {maskedEdgeOr (label cell) G} s).card : ℝ) ≤ (Y.card : ℝ) * (2 : ℝ) ^ (-(n : ℤ))
    good (fixedCycleY r η d) ∧
      ∀ Y ⊆ familyY r η d, Represents Y (familyY r η d) → good Y := by
  intro n good
  have transfer (Y : Finset (Finset (Finset (Vertex r η)))) (sub : Y ⊆ familyY r η d)
      (rep : Represents Y (touredY r η d)) : good Y := by
    obtain ⟨pos, low⟩ := representatives_card_lower hr hd Y rep
    refine ⟨pos, low, subfamily_tail hr Y sub pos (B_bound n d - n) ?_ low hm_fit cell hcell s hs⟩
    exact (sub_le_self _ (Nat.cast_nonneg n)).trans (by unfold B_bound; exact sub_le_self _ (by positivity))
  exact ⟨transfer _ (filter_subset _ _) (fun _ h => (mem_filter.mp h).2),
    fun Y sub rep => transfer Y sub (fun G h => rep G (mem_filter.mp h).1)⟩

#check adjacent_variant_tail
#print axioms adjacent_variant_tail

end
end Multi.AdjacentReversal
