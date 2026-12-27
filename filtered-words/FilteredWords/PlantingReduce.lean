module

public import FilteredWords.PlantingPlant

@[expose] public section

set_option linter.unusedSectionVars false

/-! # The planted law (note §3): reduction, factorization, and display (3)

The planted expectation of `f` is `E[D_Q f]`. For a set `Q` of gates with planted parses `e`
whose planted children are again planted (`pl_PlantOK`):

* `pl_reduce`: if `f` depends only on the coins of a downward closed set `S`, then
  `E[D_Q f] = E[D_{Q ∩ S} f]` (integrate out a planted gate of maximal rank outside `S` with
  `ThinProps.mean`; "on ordinary tapes missing a required child the product of previous ratios is
  already zero");
* `pl_Ex_D`: `E[D_Q] = 1`;
* `pl_factor`: functions of disjoint downward closed coin sets are independent under the planted
  law ("children in a product have disjoint downward gate sets ... their lists stay independent");
* `pl_EC_ne`: the planted expected candidate measure is `Gop` of the planted expected measures;
* `pl_EX_notin`, `pl_EX_in`, `pl_a_le`: display (3), `M_g ≤ B_g + a_g[e_g]` and
  `a_g ≤ B_g(L)/K` for every linear test `L` live on `e_g`. -/

namespace FilteredWords

open Finset

namespace Program

variable {F V Pos Sym G Pc : Type*} [Field F] [AddCommGroup V] [Module F V]
variable (P : Program F V Pos Sym G Pc)
variable [Fintype G] [DecidableEq G] [Fintype Pos] [DecidableEq Pos] [Fintype Pc] [DecidableEq Pc]
variable (hP : P.WF) (wt : Pos → Sym → ℝ)

/-- Planting data: at every gate of `Q` a valid parse `e g` at `g` with nonzero state (positive
position weight at leaves) whose children are the planted parses of their gates, also in `Q`. -/
structure pl_PlantOK (Q : Finset G) (e : G → Tree Pc) : Prop where
  valid : ∀ g ∈ Q, P.Valid (e g) ∧ P.gate (e g) = g
  nz : ∀ g ∈ Q, P.vec (e g) ≠ 0
  leafpos : ∀ g ∈ Q, ∀ π, e g = .leaf π → 0 < wordWeight wt (P.leafWord π)
  child_un : ∀ g ∈ Q, ∀ π t₁, e g = .un π t₁ → P.gate t₁ ∈ Q ∧ e (P.gate t₁) = t₁
  child_bin : ∀ g ∈ Q, ∀ π t₁ t₂, e g = .bin π t₁ t₂ →
    (P.gate t₁ ∈ Q ∧ e (P.gate t₁) = t₁) ∧ (P.gate t₂ ∈ Q ∧ e (P.gate t₂) = t₂)

/-- `Q'` contains the gates of the planted children of its gates. -/
def pl_Closed (Q' : Finset G) (e : G → Tree Pc) : Prop :=
  ∀ g ∈ Q', (∀ π t₁, e g = .un π t₁ → P.gate t₁ ∈ Q') ∧
    (∀ π t₁ t₂, e g = .bin π t₁ t₂ → P.gate t₁ ∈ Q' ∧ P.gate t₂ ∈ Q')

variable {P wt}

lemma pl_PlantOK.closed {Q : Finset G} {e : G → Tree Pc} (h : P.pl_PlantOK wt Q e) :
    P.pl_Closed Q e :=
  fun g hg => ⟨fun π t₁ he => (h.child_un g hg π t₁ he).1,
    fun π t₁ t₂ he => ⟨(h.child_bin g hg π t₁ t₂ he).1.1, (h.child_bin g hg π t₁ t₂ he).2.1⟩⟩

lemma pl_PlantOK.edge_un {Q : Finset G} {e : G → Tree Pc} (h : P.pl_PlantOK wt Q e) {g : G}
    (hg : g ∈ Q) {π : Pc} {t₁ : Tree Pc} (he : e g = .un π t₁) : P.Edge g (P.gate t₁) := by
  obtain ⟨hv, hgt⟩ := h.valid g hg
  rw [he] at hv hgt
  obtain ⟨h1, h2, -⟩ := P.pl_valid_un.1 hv
  rw [h2, ← hgt]
  exact P.pl_edge_child1 (π := π) (by omega)

lemma pl_PlantOK.edge_bin {Q : Finset G} {e : G → Tree Pc} (h : P.pl_PlantOK wt Q e) {g : G}
    (hg : g ∈ Q) {π : Pc} {t₁ t₂ : Tree Pc} (he : e g = .bin π t₁ t₂) :
    P.Edge g (P.gate t₁) ∧ P.Edge g (P.gate t₂) := by
  obtain ⟨hv, hgt⟩ := h.valid g hg
  rw [he] at hv hgt
  obtain ⟨h1, h2, h3, -⟩ := P.pl_valid_bin.1 hv
  rw [h2, h3, ← hgt]
  exact ⟨P.pl_edge_child1 (π := π) (by omega), P.pl_edge_child2 h1⟩

lemma pl_down_closed (g : G) : ∀ h ∈ P.pl_down g, P.pl_down h ⊆ P.pl_down g :=
  fun _ hh => P.pl_down_trans hh

include hP in
lemma pl_sdown_closed (g : G) : ∀ h ∈ P.pl_sdown g, P.pl_down h ⊆ P.pl_sdown g :=
  fun _ hh => P.pl_sdown_trans hP hh

variable (P wt)
variable {W : Type*} [AddCommGroup W] [Module F W] {K : ℝ}
  {thin : (n : ℕ) → List (Tree Pc × ℝ) → Coin n → List (Tree Pc × ℝ)}
  (hthin : ThinProps F V W P.vec K thin)

lemma pl_rho_zero {e : G → Tree Pc} {c : G} {t : Tree Pc} (hec : e c = t) (hgt : P.gate t = c)
    (ω : P.Tape hP) (h0 : P.pl_mu hP wt thin ω t = 0) : P.pl_rho hP wt thin e ω c = 0 := by
  unfold pl_rho pl_mu at *
  rw [hec, ← hgt, h0, zero_div]

include hthin

/-- One step of the reduction: integrate out the coin of a planted gate `m` on which nothing else
depends. -/
lemma pl_Ex_D_erase (hwt : ∀ i a, 0 ≤ wt i a) {Q : Finset G} {e : G → Tree Pc}
    (hok : P.pl_PlantOK wt Q e) {Q' : Finset G} (hQ' : Q' ⊆ Q) (hcl : P.pl_Closed Q' e) {m : G}
    (hm : m ∈ Q') {S : Finset G} {f : P.Tape hP → ℝ} (hf : pl_DepOn S f) (hmS : m ∉ S)
    (hdown : ∀ g ∈ Q'.erase m, m ∉ P.pl_down g) :
    Ex (fun ω => P.pl_D hP wt thin Q' e ω * f ω) =
      Ex (fun ω => P.pl_D hP wt thin (Q'.erase m) e ω * f ω) := by
  have hmQ := hQ' hm
  set A : P.Tape hP → ℝ := fun ω => P.pl_D hP wt thin (Q'.erase m) e ω * f ω with hAdef
  set y : P.Tape hP → ℝ :=
    fun ω => meas (P.cand wt m (fun h => P.procX hP wt thin ω h)) (e m) with hydef
  set T : Finset G := (S ∪ (Q'.erase m).biUnion P.pl_down) ∪ P.pl_sdown m with hTdef
  have hmT : m ∉ T := by
    rw [hTdef, mem_union, mem_union, mem_biUnion, not_or, not_or, not_exists]
    exact ⟨⟨hmS, fun g ⟨hg, hmg⟩ => hdown g hg hmg⟩, P.pl_not_mem_sdown m⟩
  have hA' : pl_DepOn T (fun ω => A ω / y ω) := by
    intro ω ω' hω
    have h1 : A ω = A ω' := by
      simp only [hAdef]
      congr 1
      · exact P.pl_D_dep hP wt thin (Q'.erase m) e (S := T) (fun g hg x hx =>
          mem_union_left _ (mem_union_right _ (mem_biUnion.2 ⟨g, hg, hx⟩))) ω ω' hω
      · exact hf ω ω' fun i hi => hω i (mem_union_left _ (mem_union_left _ hi))
    have h2 : y ω = y ω' := P.pl_C_dep hP wt thin m (φ := fun L => meas L (e m)) ω ω'
      fun i hi => hω i (mem_union_right _ hi)
    beta_reduce
    rw [h1, h2]
  have e1 : ∀ ω, P.pl_D hP wt thin Q' e ω * f ω =
      (A ω / y ω) * meas (P.procX hP wt thin ω m) (e m) := by
    intro ω
    simp only [hAdef, hydef, pl_D]
    rw [← mul_prod_erase Q' _ hm]
    unfold pl_rho
    ring
  -- if the planted candidate at `m` is missing then some planted child is missing
  have hzero : ∀ ω, y ω = 0 → A ω = 0 := by
    intro ω hy
    obtain ⟨hv, hgm⟩ := hok.valid m hmQ
    have hnz := hok.nz m hmQ
    have hyC : y ω = P.pl_muC hP wt thin ω (e m) := by
      simp only [hydef]; unfold pl_muC; rw [hgm]
    rw [hyC, P.pl_muC_ne hP wt hthin hwt ω hv hnz] at hy
    have hmult := P.pl_mult_pos hv
    have kill : ∀ t₁, P.Edge m (P.gate t₁) → P.gate t₁ ∈ Q' → e (P.gate t₁) = t₁ →
        P.pl_mu hP wt thin ω t₁ = 0 → A ω = 0 := by
      intro t₁ hed hin het h0
      have hne : P.gate t₁ ≠ m := fun h => by
        have := P.pl_edge_rank hP hed; rw [h] at this; omega
      simp only [hAdef, pl_D]
      rw [Finset.prod_eq_zero (mem_erase.2 ⟨hne, hin⟩)
        (P.pl_rho_zero hP wt het rfl ω h0), zero_mul]
    rcases he : e m with π | ⟨π, t₁⟩ | ⟨π, t₁, t₂⟩
    · rw [he, pl_Gop_leaf] at hy
      have hlp := hok.leafpos m hmQ π he
      rw [he] at hmult
      exfalso
      exact (mul_pos (inv_pos.2 (by exact_mod_cast hmult)) hlp).ne' hy
    · rw [he, pl_Gop_un] at hy
      rw [he] at hmult
      have h0 : P.pl_mu hP wt thin ω t₁ = 0 := by
        rcases mul_eq_zero.1 hy with h | h
        · exact absurd h (inv_ne_zero (by exact_mod_cast hmult.ne'))
        · exact h
      exact kill t₁ (hok.edge_un hmQ he) ((hcl m hm).1 π t₁ he) (hok.child_un m hmQ π t₁ he).2 h0
    · rw [he, pl_Gop_bin] at hy
      rw [he] at hmult
      have hed := hok.edge_bin hmQ he
      have hc := hok.child_bin m hmQ π t₁ t₂ he
      have hcl' := (hcl m hm).2 π t₁ t₂ he
      rcases mul_eq_zero.1 hy with h | h
      · exact absurd h (inv_ne_zero (by exact_mod_cast hmult.ne'))
      rcases mul_eq_zero.1 h with h0 | h0
      · exact kill t₁ hed.1 hcl'.1 hc.1.2 h0
      · exact kill t₂ hed.2 hcl'.2 hc.2.2 h0
  calc Ex (fun ω => P.pl_D hP wt thin Q' e ω * f ω)
      = Ex (fun ω => (A ω / y ω) * meas (P.procX hP wt thin ω m) (e m)) := Ex_congr e1
    _ = Ex (fun ω => (A ω / y ω) * y ω) := P.pl_Ex_mean hP wt hthin m hmT hA' (e m)
    _ = Ex A := Ex_congr fun ω => by
        by_cases hy : y ω = 0
        · rw [hy, mul_zero, hzero ω hy]
        · exact div_mul_cancel₀ _ hy

/-- Reduction of the planted law to the planted gates inside a downward closed coin set. -/
theorem pl_reduce (hwt : ∀ i a, 0 ≤ wt i a) {Q : Finset G} {e : G → Tree Pc}
    (hok : P.pl_PlantOK wt Q e) {S : Finset G} (hS : ∀ h ∈ S, P.pl_down h ⊆ S)
    {f : P.Tape hP → ℝ} (hf : pl_DepOn S f) :
    Ex (fun ω => P.pl_D hP wt thin Q e ω * f ω) =
      Ex (fun ω => P.pl_D hP wt thin (Q ∩ S) e ω * f ω) := by
  suffices H : ∀ n (Q' : Finset G), (Q' \ S).card = n → Q ∩ S ⊆ Q' → Q' ⊆ Q →
      P.pl_Closed Q' e →
      Ex (fun ω => P.pl_D hP wt thin Q' e ω * f ω) =
        Ex (fun ω => P.pl_D hP wt thin (Q ∩ S) e ω * f ω) from
    H _ Q rfl inter_subset_left Subset.rfl hok.closed
  intro n
  induction n with
  | zero =>
    intro Q' hc h1 h2 _
    have : Q' = Q ∩ S := by
      refine Subset.antisymm (fun x hx => mem_inter.2 ⟨h2 hx, ?_⟩) h1
      by_contra hxS
      have : x ∈ Q' \ S := mem_sdiff.2 ⟨hx, hxS⟩
      rw [card_eq_zero.1 hc] at this
      exact absurd this (Finset.notMem_empty x)
    rw [this]
  | succ n ih =>
    intro Q' hc h1 h2 hcl
    have hne : (Q' \ S).Nonempty := card_pos.1 (by omega)
    obtain ⟨m, hmQS, hmax⟩ := exists_max_image (Q' \ S) P.rank hne
    obtain ⟨hmQ', hmS⟩ := mem_sdiff.1 hmQS
    have hdown : ∀ g ∈ Q'.erase m, m ∉ P.pl_down g := by
      intro g hg hmg
      obtain ⟨hgm, hgQ'⟩ := mem_erase.1 hg
      by_cases hgS : g ∈ S
      · exact hmS (hS g hgS hmg)
      · have h3 := hmax g (mem_sdiff.2 ⟨hgQ', hgS⟩)
        have h4 := P.pl_reach_rank_lt hP ((P.pl_mem_down).1 hmg) hgm
        omega
    rw [P.pl_Ex_D_erase hP wt hthin hwt hok h2 hcl hmQ' hf hmS hdown]
    -- a gate with planted child `m` would lie outside `S` above `m`
    have nochild : ∀ g ∈ Q', P.Edge g m → False := by
      intro g hgQ' hed
      by_cases hgS : g ∈ S
      · exact hmS (hS g hgS ((P.pl_mem_down).2 (Relation.ReflTransGen.single hed)))
      · have h3 := hmax g (mem_sdiff.2 ⟨hgQ', hgS⟩)
        have h4 := P.pl_edge_rank hP hed
        omega
    refine ih (Q'.erase m) ?_ ?_ ((erase_subset _ _).trans h2) ?_
    · rw [erase_sdiff_comm, card_erase_of_mem hmQS, hc]; rfl
    · intro x hx
      refine mem_erase.2 ⟨fun h => hmS (h ▸ (mem_inter.1 hx).2), h1 hx⟩
    · intro g hg
      obtain ⟨_, hgQ'⟩ := mem_erase.1 hg
      refine ⟨fun π t₁ he => ?_, fun π t₁ t₂ he => ?_⟩
      · have hc1 := (hcl g hgQ').1 π t₁ he
        refine mem_erase.2 ⟨fun h => nochild g hgQ' ?_, hc1⟩
        rw [← h]; exact hok.edge_un (h2 hgQ') he
      · have hc1 := (hcl g hgQ').2 π t₁ t₂ he
        have hed := hok.edge_bin (h2 hgQ') he
        refine ⟨mem_erase.2 ⟨fun h => nochild g hgQ' ?_, hc1.1⟩,
          mem_erase.2 ⟨fun h => nochild g hgQ' ?_, hc1.2⟩⟩
        · rw [← h]; exact hed.1
        · rw [← h]; exact hed.2

lemma pl_Ex_D (hwt : ∀ i a, 0 ≤ wt i a) {Q : Finset G} {e : G → Tree Pc}
    (hok : P.pl_PlantOK wt Q e) : Ex (fun ω => P.pl_D hP wt thin Q e ω) = 1 := by
  have := P.pl_reduce hP wt hthin hwt hok (S := ∅) (by simp) (pl_DepOn_const ∅ (1 : ℝ))
  simp only [mul_one, inter_empty] at this
  rw [this]
  simp [pl_D, Ex_const]

/-- Independence under the planted law of functions of disjoint downward closed coin sets. -/
theorem pl_factor (hwt : ∀ i a, 0 ≤ wt i a) {Q : Finset G} {e : G → Tree Pc}
    (hok : P.pl_PlantOK wt Q e) {S₁ S₂ : Finset G} (h₁ : ∀ h ∈ S₁, P.pl_down h ⊆ S₁)
    (h₂ : ∀ h ∈ S₂, P.pl_down h ⊆ S₂) (hd : Disjoint S₁ S₂) {f₁ f₂ : P.Tape hP → ℝ}
    (hf₁ : pl_DepOn S₁ f₁) (hf₂ : pl_DepOn S₂ f₂) :
    Ex (fun ω => P.pl_D hP wt thin Q e ω * (f₁ ω * f₂ ω)) =
      Ex (fun ω => P.pl_D hP wt thin Q e ω * f₁ ω) * Ex (fun ω => P.pl_D hP wt thin Q e ω * f₂ ω) := by
  have hS : ∀ h ∈ S₁ ∪ S₂, P.pl_down h ⊆ S₁ ∪ S₂ := by
    intro h hh
    rcases mem_union.1 hh with hh | hh
    · exact (h₁ h hh).trans subset_union_left
    · exact (h₂ h hh).trans subset_union_right
  have hf : pl_DepOn (S₁ ∪ S₂) (fun ω => f₁ ω * f₂ ω) :=
    pl_DepOn_mul (pl_DepOn_mono subset_union_left hf₁) (pl_DepOn_mono subset_union_right hf₂)
  rw [P.pl_reduce hP wt hthin hwt hok hS hf, P.pl_reduce hP wt hthin hwt hok h₁ hf₁,
    P.pl_reduce hP wt hthin hwt hok h₂ hf₂]
  have hdQ : Disjoint (Q ∩ S₁) (Q ∩ S₂) :=
    Finset.disjoint_of_subset_left inter_subset_right
      (Finset.disjoint_of_subset_right inter_subset_right hd)
  have e1 : ∀ ω, P.pl_D hP wt thin (Q ∩ (S₁ ∪ S₂)) e ω * (f₁ ω * f₂ ω) =
      (P.pl_D hP wt thin (Q ∩ S₁) e ω * f₁ ω) * (P.pl_D hP wt thin (Q ∩ S₂) e ω * f₂ ω) := by
    intro ω
    unfold pl_D
    rw [inter_union_distrib_left, prod_union hdQ]
    ring
  rw [Ex_congr e1]
  refine pl_Ex_indep S₁ ?_ ?_
  · exact pl_DepOn_mul (P.pl_D_dep hP wt thin _ e fun g hg => h₁ g (mem_inter.1 hg).2) hf₁
  · refine pl_DepOn_mono (fun x hx => ?_) (pl_DepOn_mul
      (P.pl_D_dep hP wt thin _ e fun g hg => h₂ g (mem_inter.1 hg).2) hf₂)
    exact mem_sdiff.2 ⟨mem_univ _, fun h => Finset.disjoint_left.1 hd h hx⟩

/-! ## Display (3) -/

/-- Planted expected measures. -/
noncomputable def pl_M (Q : Finset G) (e : G → Tree Pc) (t : Tree Pc) : ℝ :=
  Ex (fun ω => P.pl_D hP wt thin Q e ω * P.pl_mu hP wt thin ω t)

lemma pl_M_nonneg (Q : Finset G) (e : G → Tree Pc) (t : Tree Pc) :
    0 ≤ P.pl_M hP wt Q e t (thin := thin) :=
  Ex_nonneg fun ω => mul_nonneg (P.pl_D_nonneg hP wt hthin Q e ω) (P.pl_mu_nonneg hP wt hthin ω t)

/-- The planted expected candidate measure (`B` of the note) is `Gop` of the planted expected
measures ("a nonnegative sum of linear maps and products on parse masses, by disjoint
independence"). -/
theorem pl_EC_ne (hwt : ∀ i a, 0 ≤ wt i a) {Q : Finset G} {e : G → Tree Pc}
    (hok : P.pl_PlantOK wt Q e) {t : Tree Pc} (hv : P.Valid t) (hvt : P.vec t ≠ 0) :
    Ex (fun ω => P.pl_D hP wt thin Q e ω * P.pl_muC hP wt thin ω t) =
      P.Gop wt (P.pl_M hP wt Q e (thin := thin)) t := by
  have e1 : ∀ ω, P.pl_D hP wt thin Q e ω * P.pl_muC hP wt thin ω t =
      P.pl_D hP wt thin Q e ω * P.Gop wt (P.pl_mu hP wt thin ω) t := fun ω => by
    rw [P.pl_muC_ne hP wt hthin hwt ω hv hvt]
  rw [Ex_congr e1]
  cases t with
  | leaf π =>
    simp only [pl_Gop_leaf]
    rw [Ex_mul_const, P.pl_Ex_D hP wt hthin hwt hok, one_mul]
  | un π t₁ =>
    simp only [pl_Gop_un]
    have e2 : ∀ ω, P.pl_D hP wt thin Q e ω *
        (((P.mult (P.owner π) (P.word t₁) : ℕ) : ℝ)⁻¹ * P.pl_mu hP wt thin ω t₁) =
        ((P.mult (P.owner π) (P.word t₁) : ℕ) : ℝ)⁻¹ *
          (P.pl_D hP wt thin Q e ω * P.pl_mu hP wt thin ω t₁) := fun ω => by ring
    rw [Ex_congr e2, Ex_const_mul]
    rfl
  | bin π t₁ t₂ =>
    obtain ⟨h1, h2, h3, -, -⟩ := P.pl_valid_bin.1 hv
    simp only [pl_Gop_bin]
    have e2 : ∀ ω, P.pl_D hP wt thin Q e ω *
        (((P.mult (P.owner π) (P.word (.bin π t₁ t₂)) : ℕ) : ℝ)⁻¹ *
          (P.pl_mu hP wt thin ω t₁ * P.pl_mu hP wt thin ω t₂)) =
        ((P.mult (P.owner π) (P.word (.bin π t₁ t₂)) : ℕ) : ℝ)⁻¹ *
          (P.pl_D hP wt thin Q e ω * (P.pl_mu hP wt thin ω t₁ * P.pl_mu hP wt thin ω t₂)) :=
      fun ω => by ring
    rw [Ex_congr e2, Ex_const_mul]
    congr 1
    refine P.pl_factor hP wt hthin hwt hok (P.pl_down_closed _) (P.pl_down_closed _) ?_
      (P.pl_mu_dep hP wt thin t₁) (P.pl_mu_dep hP wt thin t₂)
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [pl_mem_down, h2] at hx1
    rw [pl_mem_down, h3] at hx2
    exact P.pl_reach_children_disj hP h1 hx1 hx2

lemma pl_EC_zero {Q : Finset G} {e : G → Tree Pc} {t : Tree Pc} (hvt : P.vec t = 0) :
    Ex (fun ω => P.pl_D hP wt thin Q e ω * P.pl_muC hP wt thin ω t) = 0 := by
  simp only [P.pl_muC_zero hP wt _ hvt, mul_zero]
  simp [Ex]

lemma pl_EC_le_Gop (hwt : ∀ i a, 0 ≤ wt i a) {Q : Finset G} {e : G → Tree Pc}
    (hok : P.pl_PlantOK wt Q e) {t : Tree Pc} (hv : P.Valid t) :
    Ex (fun ω => P.pl_D hP wt thin Q e ω * P.pl_muC hP wt thin ω t) ≤
      P.Gop wt (P.pl_M hP wt Q e (thin := thin)) t := by
  by_cases hvt : P.vec t = 0
  · rw [P.pl_EC_zero hP wt hthin hvt]
    exact P.pl_Gop_nonneg hwt (P.pl_M_nonneg hP wt hthin Q e) t
  · exact (P.pl_EC_ne hP wt hthin hwt hok hv hvt).le

omit hthin in
lemma pl_inter_down_notin {Q : Finset G} {g : G} (hg : g ∉ Q) :
    Q ∩ P.pl_down g = Q ∩ P.pl_sdown g := by
  ext x
  simp only [mem_inter, pl_sdown, mem_erase]
  constructor
  · rintro ⟨hx, hd⟩; exact ⟨hx, fun h => hg (h ▸ hx), hd⟩
  · rintro ⟨hx, -, hd⟩; exact ⟨hx, hd⟩

omit hthin in
lemma pl_inter_down_in {Q : Finset G} {g : G} (hg : g ∈ Q) :
    Q ∩ P.pl_down g = insert g (Q ∩ P.pl_sdown g) := by
  ext x
  simp only [mem_inter, pl_sdown, mem_erase, mem_insert]
  constructor
  · rintro ⟨hx, hd⟩
    by_cases h : x = g
    · exact Or.inl h
    · exact Or.inr ⟨hx, h, hd⟩
  · rintro (rfl | ⟨hx, -, hd⟩)
    · exact ⟨hg, P.pl_self_mem_down x⟩
    · exact ⟨hx, hd⟩

/-- At an unplanted gate the planted expected measure is the expected candidate measure. -/
theorem pl_EX_notin (hwt : ∀ i a, 0 ≤ wt i a) {Q : Finset G} {e : G → Tree Pc}
    (hok : P.pl_PlantOK wt Q e) {t : Tree Pc} (hg : P.gate t ∉ Q) :
    P.pl_M hP wt Q e t (thin := thin) =
      Ex (fun ω => P.pl_D hP wt thin Q e ω * P.pl_muC hP wt thin ω t) := by
  unfold pl_M
  rw [P.pl_reduce hP wt hthin hwt hok (P.pl_down_closed _) (P.pl_mu_dep hP wt thin t),
    P.pl_reduce hP wt hthin hwt hok (P.pl_sdown_closed hP _) (P.pl_muC_dep hP wt thin t),
    P.pl_inter_down_notin hg]
  exact P.pl_Ex_mean hP wt hthin (P.gate t) (P.pl_not_mem_sdown _)
    (P.pl_D_dep hP wt thin _ e fun x hx => P.pl_sdown_trans hP (mem_inter.1 hx).2) t

/-- The excess at a planted gate on a tape. -/
noncomputable def pl_excAt (e : G → Tree Pc) (ω : P.Tape hP) (g : G) : ℝ :=
  P.pl_exc hthin (P.nPar hP g) (P.cand wt g (fun h => P.procX hP wt thin ω h)) (e g)

/-- At a planted gate: `M_g ≤ B_g + a_g [e_g]` (display (3)). -/
theorem pl_EX_in (hwt : ∀ i a, 0 ≤ wt i a) {Q : Finset G} {e : G → Tree Pc}
    (hok : P.pl_PlantOK wt Q e) {t : Tree Pc} (hg : P.gate t ∈ Q) :
    P.pl_M hP wt Q e t (thin := thin) ≤
      Ex (fun ω => P.pl_D hP wt thin Q e ω * P.pl_muC hP wt thin ω t) +
        if t = e (P.gate t) then
          Ex (fun ω => P.pl_D hP wt thin Q e ω * P.pl_excAt hP wt hthin e ω (P.gate t))
        else 0 := by
  set g := P.gate t with hgdef
  set B : P.Tape hP → ℝ := fun ω => P.pl_D hP wt thin (Q ∩ P.pl_sdown g) e ω with hBdef
  have hBdep : pl_DepOn (P.pl_sdown g) B :=
    P.pl_D_dep hP wt thin _ e fun x hx => P.pl_sdown_trans hP (mem_inter.1 hx).2
  have hB0 : ∀ ω, 0 ≤ B ω := fun ω => P.pl_D_nonneg hP wt hthin _ e ω
  have hnot : g ∉ Q ∩ P.pl_sdown g := fun h => P.pl_not_mem_sdown g (mem_inter.1 h).2
  unfold pl_M
  rw [P.pl_reduce hP wt hthin hwt hok (P.pl_down_closed _) (P.pl_mu_dep hP wt thin t),
    P.pl_inter_down_in hg]
  have e1 : ∀ ω, P.pl_D hP wt thin (insert g (Q ∩ P.pl_sdown g)) e ω * P.pl_mu hP wt thin ω t =
      B ω * (meas (P.procX hP wt thin ω g) (e g) * meas (P.procX hP wt thin ω g) t /
        meas (P.cand wt g (fun h => P.procX hP wt thin ω h)) (e g)) := by
    intro ω
    simp only [hBdef, pl_D]
    rw [prod_insert hnot]
    unfold pl_rho pl_mu
    rw [← hgdef]
    ring
  rw [Ex_congr e1]
  refine (P.pl_Ex_mix hP wt hthin g (P.pl_not_mem_sdown g) hBdep hB0 (e g) t).trans (le_of_eq ?_)
  simp only [mul_add]
  rw [Ex_add]
  congr 1
  · rw [P.pl_reduce hP wt hthin hwt hok (P.pl_sdown_closed hP _) (P.pl_muC_dep hP wt thin t)]
    rfl
  · by_cases ht : t = e g
    · simp only [ht, ite_true]
      exact (P.pl_reduce hP wt hthin hwt hok (P.pl_sdown_closed hP g)
        (P.pl_C_dep hP wt thin g (φ := fun L => P.pl_exc hthin (P.nPar hP g) L (e g)))).symm
    · simp only [ht, ite_false, mul_zero]
      simp [Ex]

lemma pl_excAt_nonneg (e : G → Tree Pc) (ω : P.Tape hP) (g : G) :
    0 ≤ P.pl_excAt hP wt hthin e ω g :=
  P.pl_exc_nonneg hthin _ _ _

omit hthin in
lemma pl_Ex_ite {Ω : Type*} [Fintype Ω] (c : Prop) [Decidable c] (f : Ω → ℝ) :
    Ex (fun ω => if c then f ω else 0) = if c then Ex f else 0 := by
  by_cases h : c
  · simp [h]
  · simp [h, Ex]

omit hthin in
open Classical in
lemma pl_liveMass_eq (ℓ : V →ₗ[F] W) (g : G) {L : List (Tree Pc × ℝ)}
    (hL : ∀ p ∈ L, p.1 ∈ P.parses hP g) :
    liveMass P.vec ℓ L = ∑ t ∈ P.parses hP g, if ℓ (P.vec t) ≠ 0 then meas L t else 0 := by
  classical
  unfold liveMass
  have := pl_sum_filter_eq (P.parses hP g) (fun t => decide (ℓ (P.vec t) ≠ 0)) L hL
  simp only [decide_eq_true_eq] at this
  convert this using 2

open Classical in
/-- `a_g ≤ B_g(L)/K` for every linear test `L` live on the planted parse (display (3)). -/
theorem pl_a_le (hK : 0 < K) {Q : Finset G} {e : G → Tree Pc} (g : G) (ℓ : V →ₗ[F] W)
    (hℓ : ℓ (P.vec (e g)) ≠ 0) :
    Ex (fun ω => P.pl_D hP wt thin Q e ω * P.pl_excAt hP wt hthin e ω g) ≤
      (∑ t ∈ P.parses hP g, if ℓ (P.vec t) ≠ 0 then
        Ex (fun ω => P.pl_D hP wt thin Q e ω * P.pl_muC hP wt thin ω t) else 0) / K := by
  classical
  have h1 : ∀ ω, P.pl_D hP wt thin Q e ω * P.pl_excAt hP wt hthin e ω g ≤
      (∑ t ∈ P.parses hP g, if ℓ (P.vec t) ≠ 0 then
        P.pl_D hP wt thin Q e ω * P.pl_muC hP wt thin ω t else 0) / K := by
    intro ω
    have hc := (P.procX_good hP wt hthin ω g).2
    have hle := P.pl_exc_le hthin hK (P.nPar hP g) hc.1 (e g) ℓ hℓ
    rw [P.pl_liveMass_eq hP ℓ g hc.2.1] at hle
    refine (mul_le_mul_of_nonneg_left hle (P.pl_D_nonneg hP wt hthin Q e ω)).trans (le_of_eq ?_)
    rw [mul_div_assoc', mul_sum]
    congr 1
    refine sum_congr rfl fun t ht => ?_
    have hgt : P.gate t = g := ((P.mem_parses hP).1 ht).2
    by_cases hl : ℓ (P.vec t) ≠ 0
    · simp only [hl, ne_eq, not_false_eq_true, ite_true]
      unfold pl_muC; rw [hgt]
    · simp only [hl, ite_false, mul_zero]
  refine (Ex_mono h1).trans (le_of_eq ?_)
  rw [Ex_div_const, Ex_sum]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  exact pl_Ex_ite _ _

end Program

end FilteredWords
