module

public import TreeCut
public import ChargedWitness
import Mathlib.Tactic.Ring

@[expose] public section
namespace AdaptiveMCSP
open Finset Classical
noncomputable section

/-! ## Section 1: Proof-Tree Unfolding and Subcube Omission Bound for `DNNF` -/

namespace DNNF
variable {Gate X : Type}

private theorem ProofFrag.lits_cast' {C : DNNF Gate X} {g : Gate} {hs₁ hs₂ : List Gate}
    (h : hs₁ = hs₂) (F : ProofFrag C g hs₁) :
    (h ▸ F : ProofFrag C g hs₂).lits = F.lits := by
  subst h; rfl

private theorem exists_proofFragList_nil (C : DNNF Gate X) (f : X → Bool) :
    ∀ cs : List Gate,
      (∀ c ∈ cs, ∃ P : C.ProofFrag c [], P.Satisfies f) →
      ∃ (hss : List (List Gate)) (Fs : C.ProofFragList cs hss),
        hss.flatten = [] ∧ ∀ p ∈ Fs.lits, f p.1 = p.2
  | [], _ => ⟨[], .nil, rfl, fun _ hp => by simp [ProofFragList.lits] at hp⟩
  | c :: cs, hcs => by
    obtain ⟨P, hP⟩ := hcs c (List.mem_cons_self ..)
    obtain ⟨hss, Fs, hflat, hFs⟩ :=
      exists_proofFragList_nil C f cs (fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc'))
    refine ⟨[] :: hss, .cons P Fs, by simpa using hflat, fun p hp => ?_⟩
    rcases mem_union.mp hp with hp₁ | hp₂
    · exact hP p hp₁
    · exact hFs p hp₂

/-- Proof-tree unfolding for a gate of a `DNNF`: if `C.eval f g = true`, there exists
a closed proof tree rooted at `g` satisfied by `f`. -/
theorem exists_proofFrag_of_eval (C : DNNF Gate X) (f : X → Bool) (g : Gate)
    (heval : C.eval f g = true) :
    ∃ P : C.ProofFrag g [], P.Satisfies f := by
  suffices aux : ∀ k : ℕ, ∀ g : Gate, C.rank g = k → C.eval f g = true →
      ∃ P : C.ProofFrag g [], P.Satisfies f from
    aux (C.rank g) g rfl heval
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro g hrank hg
    cases hk : C.kind g with
    | const b =>
      rw [C.eval_const hk] at hg
      subst hg
      exact ⟨.constTrue g hk, fun _ hp => by simp [ProofFrag.lits] at hp⟩
    | lit x b =>
      rw [C.eval_lit hk, decide_eq_true_iff] at hg
      refine ⟨.lit g x b hk, fun p hp => ?_⟩
      simp only [ProofFrag.lits, mem_singleton] at hp
      subst hp
      exact hg
    | orGate cs =>
      obtain ⟨c, hc, hce⟩ := (C.eval_or_eq_true hk).mp hg
      have hlt : C.rank c < k := hrank ▸ C.acyclic g c (by simp [hk, GateKind.children, hc])
      obtain ⟨sub, hsub⟩ := ih (C.rank c) hlt c rfl hce
      exact ⟨.orStep cs hk hc sub, hsub⟩
    | andGate cs =>
      have hall := (C.eval_and_eq_true hk).mp hg
      have hcs : ∀ c ∈ cs, ∃ P : C.ProofFrag c [], P.Satisfies f := fun c hc =>
        ih (C.rank c) (hrank ▸ C.acyclic g c (by simp [hk, GateKind.children, hc])) c rfl (hall c hc)
      obtain ⟨hss, Fs, hflat, hFs⟩ := exists_proofFragList_nil C f cs hcs
      refine ⟨hflat ▸ ProofFrag.andStep hk Fs, fun p hp => ?_⟩
      rw [ProofFrag.lits_cast' hflat] at hp
      exact hFs p hp

/-- Proof-tree unfolding at the root of a `DNNF`: if `C.Accepts f`, there exists
a closed proof tree `P : C.ProofFrag C.root []` satisfied by `f`. -/
theorem exists_proofFrag_of_accepts (C : DNNF Gate X) {f : X → Bool}
    (hacc : C.Accepts f) :
    ∃ P : C.ProofFrag C.root [], P.Satisfies f :=
  C.exists_proofFrag_of_eval f C.root hacc

/-- Subcube omission bound for `DNNF`: a closed proof tree `P` satisfied by `f`
certifies a subcube of size `2 ^ (Fintype.card X - P.litVars.card)` inside `allowed`. -/
theorem omitted_pow_le_card [Fintype X] (C : DNNF Gate X) {allowed : Finset (X → Bool)}
    (sound : ∀ g, C.Accepts g → g ∈ allowed)
    {f : X → Bool} (P : C.ProofFrag C.root []) (hsat : P.Satisfies f) :
    2 ^ (Fintype.card X - P.litVars.card) ≤ allowed.card := by
  let U : Finset X := P.litVarsᶜ
  let fill : (↥U → Bool) → (X → Bool) := fun φ x =>
    if hx : x ∈ U then φ ⟨x, hx⟩ else f x
  have hinj : Function.Injective fill := by
    intro φ ψ hEq
    funext ⟨x, hx⟩
    have := congrFun hEq x
    simpa [fill, hx] using this
  have hmem : ∀ φ, fill φ ∈ allowed := by
    intro φ
    apply sound
    have hsat' : P.Satisfies (fill φ) :=
      (P.satisfies_congr fun x hx => by
        have hnot : x ∉ U := by simp [U, hx]
        simp [fill, hnot]).mpr hsat
    exact P.eval_of_satisfies hsat' (fun _ h => by cases h)
  have hsub : univ.image fill ⊆ allowed := by
    intro g hg
    obtain ⟨φ, _, rfl⟩ := mem_image.mp hg
    exact hmem φ
  have hcard : (univ.image fill).card ≤ allowed.card := card_le_card hsub
  rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_coe, card_compl] at hcard
  exact hcard

/-- If `allowed.card < 2 ^ (O + 1)`, every satisfied closed proof tree omits at most `O` variables. -/
theorem omitted_le_of_card_lt [Fintype X] (C : DNNF Gate X) {allowed : Finset (X → Bool)} {O : ℕ}
    (sound : ∀ g, C.Accepts g → g ∈ allowed)
    (hallow : allowed.card < 2 ^ (O + 1))
    {f : X → Bool} (P : C.ProofFrag C.root []) (hsat : P.Satisfies f) :
    Fintype.card X - P.litVars.card ≤ O := by
  have hpow := (C.omitted_pow_le_card sound P hsat).trans_lt hallow
  exact Nat.lt_succ_iff.mp ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow)

end DNNF

/-! ## Section 2: End-to-End Binary-AND `DNNF` Lower Bound -/

/-- Eliminate the free cutoff `l` from the history bound `(s - G * l) * l ^ m ≤ R`. -/
theorem history_power_bound {s G m R : ℕ} (hG : 1 ≤ G) (hsR : s ≤ R)
    (hstep : ∀ l : ℕ, (s - G * l) * l ^ m ≤ R) :
    s ^ (m + 1) ≤ (4 * G) ^ m * (2 * R) := by
  let b := 2 * G
  have hb : 0 < b := Nat.mul_pos (by decide) hG
  rw [pow_succ]
  by_cases hsmall : s < b
  · have hs1 : s ≤ 4 * G := by omega
    have hs2 : s ≤ 2 * R := by omega
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hs1 m) hs2
  · let l := s / b
    have hl : 1 ≤ l := Nat.div_pos (Nat.le_of_not_lt hsmall) hb
    have hround : s ≤ 4 * G * l := by
      calc
        s ≤ b * (l + 1) := (Nat.lt_mul_div_succ s hb).le
        _ ≤ b * (l + l) := Nat.mul_le_mul_left b (Nat.add_le_add_left hl l)
        _ = 4 * G * l := by unfold b; ring
    have hhalf : 2 * (G * l) ≤ s := by
      calc
        2 * (G * l) = l * b := by unfold b; ring
        _ ≤ s := Nat.div_mul_le_self s b
    have hsub : s ≤ 2 * (s - G * l) := by omega
    calc
      s ^ m * s
        ≤ (4 * G * l) ^ m * (2 * (s - G * l)) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hround m) hsub
      _ = (4 * G) ^ m * (2 * ((s - G * l) * l ^ m)) := by rw [mul_pow]; ring
      _ ≤ (4 * G) ^ m * (2 * R) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 (hstep l))

/-- General finite lower bound for any binary-AND `DNNF Gate X` accepting a coherent family `Z`
inside `allowed`. -/
theorem dnnf_lower_bound {Gate X : Type} [Fintype Gate] [Fintype X] [Nonempty X]
    {U B O q H : ℕ} (C : DNNF Gate X) (hbin : C.IsBinaryAnd)
    (Z allowed : Finset (X → Bool))
    (hZ : Z.Nonempty)
    (hU : 1 ≤ U) (hB : 1 ≤ B) (hq : 1 ≤ q) (hH : 1 ≤ H)
    (hBO : 3 * B + O < Fintype.card X)
    (hsmall : q ^ 2 * (3 * B + O) ≤ U ^ 2 * Fintype.card X)
    (hlarge : 2 * H * Fintype.card X < q * B)
    (hallow : allowed.card < 2 ^ (O + 1))
    (coh : ∀ f ∈ Z, ∀ g ∈ Z, f ≠ g →
      (2 : ℤ) * (U : ℤ) ^ 2 * |dot univ f g| ≤ Fintype.card X)
    (sound : ∀ f, C.Accepts f → f ∈ allowed)
    (accepts : ∀ f ∈ Z, C.Accepts f) :
    ∃ m : ℕ,
      Fintype.card X - O ≤ (m + 1) * (3 * B) ∧
      m + 1 ≤ Fintype.card X / B ∧
      1 ≤ m ∧
      Z.card ^ (m + 1 - (m + 1) / H) ≤
        ((Fintype.card X / B) * (2 * ((m + 1) * (2 * U ^ 2)) + 1)) ^ (m + 1 - (m + 1) / H) *
        (4 * (Fintype.card Gate * (m + 1))) ^ m *
        (2 * (m + 1) ^ m * allowed.card * (m + 1) ^ ((m + 1) / H) * (H * (m + 1)) ^ (m + 1)) := by
  have hB_pos : 0 < B := hB
  -- Step 1: Unfold and cut a proof tree for every f ∈ Z
  have hcut_ex : ∀ f ∈ Z, ∃ (m : ℕ) (d : C.TreeDecomp m),
      (∀ v : Fin (m + 1), B ≤ (d.frags v).litVars.card ∧ (d.frags v).litVars.card ≤ 3 * B) ∧
      (∀ v : Fin (m + 1), B ≤ (d.mask v).card ∧ (d.mask v).card ≤ 3 * B + O) ∧
      Fintype.card X - O ≤ (m + 1) * (3 * B) ∧
      m + 1 ≤ Fintype.card X / B ∧
      1 ≤ m ∧
      d.Satisfies f := by
    intro f hf
    obtain ⟨P, hP⟩ := C.exists_proofFrag_of_accepts (accepts f hf)
    have homit := C.omitted_le_of_card_lt sound hallow P hP
    have hP_ge : B ≤ P.litVars.card := by omega
    obtain ⟨m, d, hbounds, _, htested, hsat⟩ := C.cutProofTree hbin B hB P hP_ge
    have hcbounds := C.treeFrag_count_bounds d.T d.gate d.frags hbounds
    have huniv_sdiff : (univ \ d.testedVars).card = Fintype.card X - P.litVars.card := by
      rw [htested, card_sdiff_of_subset (subset_univ _), card_univ]
    have hmask : ∀ v : Fin (m + 1), B ≤ (d.mask v).card ∧ (d.mask v).card ≤ 3 * B + O := by
      intro v
      have hm := C.treeFragMask_card_bounds d.T d.gate d.frags hbounds v
      exact ⟨hm.1, hm.2.trans (Nat.add_le_add_left (huniv_sdiff ▸ homit) _)⟩
    have hm_lo : Fintype.card X - O ≤ (m + 1) * (3 * B) := by
      have h1 := hcbounds.2.2.2
      change Fintype.card X ≤ (m + 1) * (3 * B) + (univ \ d.testedVars).card at h1
      omega
    have hm_hi : m + 1 ≤ Fintype.card X / B :=
      (Nat.le_div_iff_mul_le hB_pos).mpr hcbounds.2.2.1
    have hm_pos : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0] at hm_lo
      omega
    exact ⟨m, d, hbounds, hmask, hm_lo, hm_hi, hm_pos, hsat f hP⟩
  -- Step 2: Pigeonhole over the fragment count m ∈ Icc 1 (N / B - 1)
  let mOf : (X → Bool) → ℕ := fun f =>
    if hf : f ∈ Z then (hcut_ex f hf).choose else 1
  let M : Finset ℕ := Icc 1 (Fintype.card X / B - 1)
  have hmOf_mem : ∀ f ∈ Z, mOf f ∈ M := by
    intro f hf
    have hspec := (hcut_ex f hf).choose_spec
    obtain ⟨_, _, _, _, hm_hi, hm_pos, _⟩ := hspec
    simp only [mOf, dite_eq_left hf, M, mem_Icc]
    exact ⟨hm_pos, by omega⟩
  have hM_nonempty : M.Nonempty := by
    obtain ⟨f₀, hf₀⟩ := hZ
    exact ⟨mOf f₀, hmOf_mem f₀ hf₀⟩
  obtain ⟨m, hmM, hmax⟩ := exists_max_image M (fun k => (Z.filter (fun f => mOf f = k)).card)
    hM_nonempty
  let Z' := Z.filter (fun f => mOf f = m)
  have hZ_le : Z.card ≤ M.card * Z'.card := by
    calc
      Z.card = ∑ k ∈ M, (Z.filter (fun f => mOf f = k)).card :=
        card_eq_sum_card_fiberwise hmOf_mem
      _ ≤ ∑ _k ∈ M, Z'.card := sum_le_sum fun k hk => hmax k hk
      _ = M.card * Z'.card := by simp
  have hM_card : M.card ≤ Fintype.card X / B := by
    have hdiv : 1 ≤ Fintype.card X / B := Nat.div_pos (by omega) hB_pos
    dsimp only [M]
    rw [Nat.card_Icc]
    omega
  have hZ'_le : Z.card ≤ (Fintype.card X / B) * Z'.card :=
    hZ_le.trans (Nat.mul_le_mul_right _ hM_card)
  have hZ'_pos : 0 < Z'.card := by
    by_contra h0
    have hz : Z'.card = 0 := Nat.eq_zero_of_not_pos h0
    rw [hz, mul_zero] at hZ'_le
    exact absurd hZ'_le (not_le_of_gt hZ.card_pos)
  -- Extract a `C.TreeDecomp m` for every f ∈ Z'
  have hdecomp_ex : ∀ f ∈ Z', ∃ d : C.TreeDecomp m,
      (∀ v : Fin (m + 1), B ≤ (d.mask v).card ∧ (d.mask v).card ≤ 3 * B + O) ∧
      Fintype.card X - O ≤ (m + 1) * (3 * B) ∧
      m + 1 ≤ Fintype.card X / B ∧
      1 ≤ m ∧
      d.Satisfies f := by
    intro f hf
    have hfZ : f ∈ Z := (mem_filter.mp hf).1
    have hmf : (hcut_ex f hfZ).choose = m := by
      have := (mem_filter.mp hf).2
      simpa only [mOf, dite_eq_left hfZ] using this
    obtain ⟨d, _, hmask, hm_lo, hm_hi, hm_pos, hsat⟩ := (hcut_ex f hfZ).choose_spec
    exact hmf ▸ ⟨d, hmask, hm_lo, hm_hi, hm_pos, hsat⟩
  obtain ⟨f₀, hf₀⟩ := card_pos.mp hZ'_pos
  obtain ⟨d₀, _, hm_lo, hm_hi, hm_pos, _⟩ := hdecomp_ex f₀ hf₀
  let decomp : (X → Bool) → C.TreeDecomp m := fun f =>
    if hf : f ∈ Z' then (hdecomp_ex f hf).choose else d₀
  have hdecomp_spec : ∀ f ∈ Z',
      (∀ v : Fin (m + 1), B ≤ ((decomp f).mask v).card ∧ ((decomp f).mask v).card ≤ 3 * B + O) ∧
      (decomp f).Satisfies f := by
    intro f hf
    have hs := (hdecomp_ex f hf).choose_spec
    simpa only [decomp, dite_eq_left hf] using ⟨hs.1, hs.2.2.2.2⟩
  -- Step 3: Clean subset of Z'
  obtain ⟨s, hsZ', hclean_price, hclean⟩ :=
    clean_subset id (fun i f => (decomp f).mask i) Z' hq hU
      (fun a ha b hb hne => coh a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne)
      (fun f hf v => (Nat.mul_le_mul_left _ ((hdecomp_spec f hf).1 v).2).trans hsmall)
  simp only [Fintype.card_fin] at hclean_price
  have hZ_s : Z.card ≤ ((Fintype.card X / B) * (2 * ((m + 1) * (2 * U ^ 2)) + 1)) * s.card := by
    calc
      Z.card ≤ (Fintype.card X / B) * Z'.card := hZ'_le
      _ ≤ (Fintype.card X / B) * ((2 * ((m + 1) * (2 * U ^ 2)) + 1) * s.card) :=
        Nat.mul_le_mul_left _ hclean_price
      _ = _ := by ring
  have hs_pos : 0 < s.card := by
    by_contra h0
    have hs0 : s.card = 0 := Nat.eq_zero_of_not_pos h0
    rw [hs0, mul_zero] at hZ_s
    exact absurd hZ_s (not_le_of_gt hZ.card_pos)
  -- Step 4: Apply `DNNF.history_bound` for all l
  have hhist : ∀ l : ℕ,
      (s.card - (Fintype.card Gate * (m + 1)) * l) * l ^ m ≤
        (m + 1) ^ m *
          (allowed.card * (s.card * (m + 1)) ^ ((m + 1) / H) * (H * (m + 1)) ^ (m + 1)) := by
    intro l
    have hb := C.history_bound decomp s id allowed l hH hclean
      (fun f hf => (hdecomp_spec f (hsZ' hf)).2)
      sound
      (fun f hf v => hlarge.trans_le (Nat.mul_le_mul_left q ((hdecomp_spec f (hsZ' hf)).1 v).1))
    simpa only [DNNF.DecLabel, Fintype.card_prod, Fintype.card_fin] using hb
  -- Step 5: Eliminate l and cancel s.card ^ ((m + 1) / H)
  have hG_pos : 1 ≤ Fintype.card Gate * (m + 1) :=
    Nat.mul_pos (Fintype.card_pos_iff.mpr ⟨C.root⟩) (Nat.succ_pos m)
  have hs_allow : s.card ≤ allowed.card := by
    apply card_le_card
    intro f hf
    exact sound f (accepts f (mem_filter.mp (hsZ' hf)).1)
  let R := (m + 1) ^ m *
    (allowed.card * (s.card * (m + 1)) ^ ((m + 1) / H) * (H * (m + 1)) ^ (m + 1))
  have hsR : s.card ≤ R := by
    have h1 : 1 ≤ (m + 1) ^ m := Nat.one_le_pow _ _ (Nat.succ_pos m)
    have h2 : 1 ≤ (s.card * (m + 1)) ^ ((m + 1) / H) :=
      Nat.one_le_pow _ _ (Nat.mul_pos hs_pos (Nat.succ_pos m))
    have h3 : 1 ≤ (H * (m + 1)) ^ (m + 1) :=
      Nat.one_le_pow _ _ (Nat.mul_pos hH (Nat.succ_pos m))
    calc
      s.card ≤ allowed.card := hs_allow
      _ = 1 * (allowed.card * 1 * 1) := by ring
      _ ≤ (m + 1) ^ m * (allowed.card * (s.card * (m + 1)) ^ ((m + 1) / H) *
            (H * (m + 1)) ^ (m + 1)) :=
        Nat.mul_le_mul h1 (Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) h3)
  have hpow := history_power_bound hG_pos hsR hhist
  have hdiv_le : (m + 1) / H ≤ m + 1 := Nat.div_le_self _ _
  have hs_cancel :
      s.card ^ (m + 1 - (m + 1) / H) ≤
        (4 * (Fintype.card Gate * (m + 1))) ^ m *
        (2 * (m + 1) ^ m * allowed.card * (m + 1) ^ ((m + 1) / H) * (H * (m + 1)) ^ (m + 1)) := by
    have hmul_pos : 0 < s.card ^ ((m + 1) / H) := Nat.pow_pos hs_pos
    apply Nat.le_of_mul_le_mul_right _ hmul_pos
    calc
      s.card ^ (m + 1 - (m + 1) / H) * s.card ^ ((m + 1) / H)
        = s.card ^ (m + 1 - (m + 1) / H + (m + 1) / H) := (pow_add _ _ _).symm
      _ = s.card ^ (m + 1) := by rw [Nat.sub_add_cancel hdiv_le]
      _ ≤ (4 * (Fintype.card Gate * (m + 1))) ^ m * (2 * R) := hpow
      _ = (4 * (Fintype.card Gate * (m + 1))) ^ m *
          (2 * (m + 1) ^ m * allowed.card * (m + 1) ^ ((m + 1) / H) * (H * (m + 1)) ^ (m + 1)) *
          s.card ^ ((m + 1) / H) := by
        simp only [R, mul_pow]
        ring
  refine ⟨m, hm_lo, hm_hi, hm_pos, ?_⟩
  let D := (Fintype.card X / B) * (2 * ((m + 1) * (2 * U ^ 2)) + 1)
  calc
    Z.card ^ (m + 1 - (m + 1) / H)
      ≤ (D * s.card) ^ (m + 1 - (m + 1) / H) := Nat.pow_le_pow_left hZ_s _
    _ = D ^ (m + 1 - (m + 1) / H) * s.card ^ (m + 1 - (m + 1) / H) := mul_pow _ _ _
    _ ≤ D ^ (m + 1 - (m + 1) / H) *
        ((4 * (Fintype.card Gate * (m + 1))) ^ m *
        (2 * (m + 1) ^ m * allowed.card * (m + 1) ^ ((m + 1) / H) * (H * (m + 1)) ^ (m + 1))) :=
      Nat.mul_le_mul_left _ hs_cancel
    _ = _ := by dsimp only [D]; ring

private theorem address_nonempty' {g L r h X Y d Q : ℕ}
    (P_pad : Type) [Nonempty P_pad] (H : Budget g L r h X Y d Q) :
    Nonempty (Address X Y P_pad) := by
  have hQ : 0 < Q := H.positive
  have hh : 0 < h := Nat.pos_of_ne_zero fun e => by simpa [e] using H.marks
  have hl : 0 < L := H.columns
  have hx : 0 < X := lt_of_lt_of_le (by positivity) H.windows
  have hy : 0 < Y := lt_of_lt_of_le (by positivity) H.seeds
  exact ⟨((⟨0, hx⟩, ⟨0, hy⟩), Classical.arbitrary P_pad)⟩

/-- End-to-end finite binary-AND `DNNF` size lower bound: any binary-AND `DNNF`
accepting all `witnessCost`-computable functions from `addressBank X Y w u P_pad`
while staying inside `allowed` satisfies the explicit lower bound on `Fintype.card Gate`. -/
theorem dnnf_lower_charged {g L r h X Y d Q w u t : ℕ}
    (P_pad Gate : Type) [Fintype P_pad] [Nonempty P_pad] [Fintype Gate]
    (H_bud : Budget g L r h X Y d Q)
    (hx : X ≤ 2 ^ w) (hy : Y ≤ 2 ^ u) (hl : L ≤ 2 ^ t)
    (B O q H : ℕ)
    (hB : 1 ≤ B) (hq : 1 ≤ q) (hH : 1 ≤ H)
    (hBO : 3 * B + O < Fintype.card (Address X Y P_pad))
    (hsmall : q ^ 2 * (3 * B + O) ≤ Q ^ 2 * Fintype.card (Address X Y P_pad))
    (hlarge : 2 * H * Fintype.card (Address X Y P_pad) < q * B)
    (allowed : Finset (Address X Y P_pad → Bool))
    (hallow : allowed.card < 2 ^ (O + 1))
    (C : DNNF Gate (Address X Y P_pad)) (hbin : C.IsBinaryAnd)
    (sound : ∀ f, C.Accepts f → f ∈ allowed)
    (covers : ∀ f, Cost (addressBank X Y w u P_pad) (witnessCost g L r h X Y w u t) {f} →
      C.Accepts f) :
    ∃ m : ℕ,
      Fintype.card (Address X Y P_pad) - O ≤ (m + 1) * (3 * B) ∧
      m + 1 ≤ Fintype.card (Address X Y P_pad) / B ∧
      1 ≤ m ∧
      2 ^ (h * r * (g * L) * (m + 1 - (m + 1) / H)) ≤
        ((Fintype.card (Address X Y P_pad) / B) * (2 * ((m + 1) * (2 * Q ^ 2)) + 1)) ^
          (m + 1 - (m + 1) / H) *
        (4 * (Fintype.card Gate * (m + 1))) ^ m *
        (2 * (m + 1) ^ m * allowed.card * (m + 1) ^ ((m + 1) / H) * (H * (m + 1)) ^ (m + 1)) *
        2 ^ ((g * L + h * r * d) * (m + 1 - (m + 1) / H)) := by
  let _ : Nonempty (Address X Y P_pad) := address_nonempty' P_pad H_bud
  obtain ⟨Z, zcard, zcost, zcoh⟩ := charged_witness P_pad H_bud hx hy hl
  have hZpos : 0 < Z.card := by
    by_contra hz
    have h0 : Z.card = 0 := Nat.eq_zero_of_not_pos hz
    rw [h0, zero_mul] at zcard
    exact absurd zcard (not_le_of_gt (Nat.two_pow_pos _))
  obtain ⟨m, hm_lo, hm_hi, hm_pos, hbound⟩ :=
    dnnf_lower_bound C hbin Z allowed (card_pos.mp hZpos) H_bud.positive hB hq hH
      hBO hsmall hlarge hallow zcoh sound (fun f hf => covers f (zcost f hf))
  refine ⟨m, hm_lo, hm_hi, hm_pos, ?_⟩
  let e := m + 1 - (m + 1) / H
  calc
    2 ^ (h * r * (g * L) * e)
      = (2 ^ (h * r * (g * L))) ^ e := by rw [pow_mul]
    _ ≤ (Z.card * 2 ^ (g * L + h * r * d)) ^ e := Nat.pow_le_pow_left zcard _
    _ = Z.card ^ e * 2 ^ ((g * L + h * r * d) * e) := by rw [mul_pow, pow_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ hbound

/-! ## Section 3: AND-Gate Binarization for Arbitrary-Fan-In `DNNF` -/

namespace DNNF
variable {Gate X : Type}

/-- Gate kind of the binarized NNF on `Gate × Fin W`.
Each AND gate with child list `cs` (`cs.length ≤ W`) is expanded into a right-associated
binary chain `(g, 0), (g, 1), ..., (g, cs.length - 1)`. -/
def binarizeKind (C : DNNF Gate X) (W : ℕ) (hW1 : 1 ≤ W)
    (hW : ∀ g cs, C.kind g = .andGate cs → cs.length ≤ W)
    (p : Gate × Fin W) : GateKind (Gate × Fin W) X :=
  let zero : Fin W := ⟨0, hW1⟩
  match hk : C.kind p.1 with
  | .const b => .const b
  | .lit x b => .lit x b
  | .orGate cs => .orGate (cs.map fun c => (c, zero))
  | .andGate cs =>
    match hdrop : cs.drop p.2.val with
    | [] => .andGate []
    | [c] => .andGate [(c, zero)]
    | c :: _ :: _ =>
      have hlt : p.2.val + 1 < W := by
        have hlen := congrArg List.length hdrop
        simp only [List.length_drop, List.length_cons] at hlen
        have := hW p.1 cs hk
        omega
      .andGate [(c, zero), (p.1, ⟨p.2.val + 1, hlt⟩)]

/-- Rank function for `binarizeNNF`: strictly decreases across original edges and
along binary AND chains. -/
def binarizeRank (C : DNNF Gate X) (W : ℕ) (p : Gate × Fin W) : ℕ :=
  C.rank p.1 * W + (W - 1 - p.2.val)

theorem binarize_acyclic (C : DNNF Gate X) (W : ℕ) (hW1 : 1 ≤ W)
    (hW : ∀ g cs, C.kind g = .andGate cs → cs.length ≤ W)
    (p q : Gate × Fin W) (hq : q ∈ (binarizeKind C W hW1 hW p).children) :
    binarizeRank C W q < binarizeRank C W p := by
  have hstep : ∀ c : Gate, C.rank c < C.rank p.1 →
      binarizeRank C W (c, ⟨0, hW1⟩) < binarizeRank C W p := by
    intro c hlt
    simp only [binarizeRank]
    have hmul : C.rank c * W + W ≤ C.rank p.1 * W := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right W hlt
    omega
  unfold binarizeKind at hq
  split at hq
  · simp [GateKind.children] at hq
  · simp [GateKind.children] at hq
  · next cs hk =>
    simp only [GateKind.children, List.mem_map] at hq
    obtain ⟨c, hc, rfl⟩ := hq
    exact hstep c (C.acyclic p.1 c (by simp [hk, GateKind.children, hc]))
  · next cs hk =>
    split at hq
    · simp [GateKind.children] at hq
    · next c hdrop =>
      simp only [GateKind.children, List.mem_singleton] at hq
      subst hq
      have hc : c ∈ cs := List.mem_of_mem_drop (by rw [hdrop]; exact List.mem_cons_self ..)
      exact hstep c (C.acyclic p.1 c (by simp [hk, GateKind.children, hc]))
    · next c c' rest hdrop =>
      simp only [GateKind.children, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · have hc : c ∈ cs := List.mem_of_mem_drop (by rw [hdrop]; exact List.mem_cons_self ..)
        exact hstep c (C.acyclic p.1 c (by simp [hk, GateKind.children, hc]))
      · simp only [binarizeRank]
        have hlen := congrArg List.length hdrop
        simp only [List.length_drop, List.length_cons] at hlen
        have := hW p.1 cs hk
        omega

private theorem binarizeKind_const (C : DNNF Gate X) (W : ℕ) (hW1 : 1 ≤ W)
    (hW : ∀ g cs, C.kind g = .andGate cs → cs.length ≤ W) {p : Gate × Fin W} {b : Bool}
    (hk : C.kind p.1 = .const b) :
    binarizeKind C W hW1 hW p = .const b := by
  unfold binarizeKind; split <;> simp_all

private theorem binarizeKind_lit (C : DNNF Gate X) (W : ℕ) (hW1 : 1 ≤ W)
    (hW : ∀ g cs, C.kind g = .andGate cs → cs.length ≤ W) {p : Gate × Fin W} {x : X} {b : Bool}
    (hk : C.kind p.1 = .lit x b) :
    binarizeKind C W hW1 hW p = .lit x b := by
  unfold binarizeKind; split <;> simp_all

private theorem binarizeKind_or (C : DNNF Gate X) (W : ℕ) (hW1 : 1 ≤ W)
    (hW : ∀ g cs, C.kind g = .andGate cs → cs.length ≤ W) {p : Gate × Fin W} {cs : List Gate}
    (hk : C.kind p.1 = .orGate cs) :
    binarizeKind C W hW1 hW p = .orGate (cs.map fun c => (c, ⟨0, hW1⟩)) := by
  unfold binarizeKind; split <;> simp_all

private theorem binarizeKind_and_nil (C : DNNF Gate X) (W : ℕ) (hW1 : 1 ≤ W)
    (hW : ∀ g cs, C.kind g = .andGate cs → cs.length ≤ W) {p : Gate × Fin W} {cs : List Gate}
    (hk : C.kind p.1 = .andGate cs) (hdrop : cs.drop p.2.val = []) :
    binarizeKind C W hW1 hW p = .andGate [] := by
  unfold binarizeKind
  split
  · simp_all
  · simp_all
  · simp_all
  · next cs' hk' =>
    have hcs : cs' = cs := by rw [hk] at hk'; cases hk'; rfl
    subst hcs
    split <;> simp_all

private theorem binarizeKind_and_singleton (C : DNNF Gate X) (W : ℕ) (hW1 : 1 ≤ W)
    (hW : ∀ g cs, C.kind g = .andGate cs → cs.length ≤ W) {p : Gate × Fin W}
    {cs : List Gate} {c : Gate}
    (hk : C.kind p.1 = .andGate cs) (hdrop : cs.drop p.2.val = [c]) :
    binarizeKind C W hW1 hW p = .andGate [(c, ⟨0, hW1⟩)] := by
  unfold binarizeKind
  split
  · simp_all
  · simp_all
  · simp_all
  · next cs' hk' =>
    have hcs : cs' = cs := by rw [hk] at hk'; cases hk'; rfl
    subst hcs
    split <;> simp_all

private theorem binarizeKind_and_cons_cons (C : DNNF Gate X) (W : ℕ) (hW1 : 1 ≤ W)
    (hW : ∀ g cs, C.kind g = .andGate cs → cs.length ≤ W) {p : Gate × Fin W}
    {cs : List Gate} {c c' : Gate} {rest : List Gate}
    (hk : C.kind p.1 = .andGate cs) (hdrop : cs.drop p.2.val = c :: c' :: rest)
    (hlt : p.2.val + 1 < W) :
    binarizeKind C W hW1 hW p = .andGate [(c, ⟨0, hW1⟩), (p.1, ⟨p.2.val + 1, hlt⟩)] := by
  unfold binarizeKind
  split
  · simp_all
  · simp_all
  · simp_all
  · next cs' hk' =>
    have hcs : cs' = cs := by rw [hk] at hk'; cases hk'; rfl
    subst hcs
    split <;> simp_all

/-- Underlying NNF of the AND-binarization of `C`. -/
def binarizeNNF (C : DNNF Gate X) (W : ℕ) (hW1 : 1 ≤ W)
    (hW : ∀ g cs, C.kind g = .andGate cs → cs.length ≤ W) : NNF (Gate × Fin W) X where
  root := (C.root, ⟨0, hW1⟩)
  kind := binarizeKind C W hW1 hW
  rank := binarizeRank C W
  acyclic := binarize_acyclic C W hW1 hW

private theorem mem_foldr_union' {α : Type} {x : α} (ls : List (Finset α)) :
    x ∈ ls.foldr (· ∪ ·) ∅ ↔ ∃ s ∈ ls, x ∈ s := by
  induction ls with
  | nil => simp
  | cons s ls ih => simp [ih]

private theorem binarizeNNF_support_aux (C : DNNF Gate X) (W : ℕ) (hW1 : 1 ≤ W)
    (hW : ∀ g cs, C.kind g = .andGate cs → cs.length ≤ W) :
    ∀ k : ℕ, ∀ p : Gate × Fin W, binarizeRank C W p = k →
      (p.2.val = 0 → (binarizeNNF C W hW1 hW).support p = C.support p.1) ∧
      (∀ cs, C.kind p.1 = .andGate cs →
        (binarizeNNF C W hW1 hW).support p = ((cs.drop p.2.val).map C.support).foldr (· ∪ ·) ∅) := by
  let B := binarizeNNF C W hW1 hW
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro p hrank
    have hchild_zero : ∀ c : Gate, c ∈ (C.kind p.1).children →
        B.support (c, ⟨0, hW1⟩) = C.support c := by
      intro c hc
      have hlt : C.rank c < C.rank p.1 := C.acyclic p.1 c hc
      have hr : binarizeRank C W (c, ⟨0, hW1⟩) < k := by
        rw [← hrank]
        simp only [binarizeRank]
        have hmul : C.rank c * W + W ≤ C.rank p.1 * W := by
          rw [← Nat.succ_mul]
          exact Nat.mul_le_mul_right W hlt
        omega
      exact (ih _ hr (c, ⟨0, hW1⟩) rfl).1 rfl
    have hand : ∀ cs, C.kind p.1 = .andGate cs →
        B.support p = ((cs.drop p.2.val).map C.support).foldr (· ∪ ·) ∅ := by
      intro cs hk
      cases hdrop : cs.drop p.2.val with
      | nil =>
        have hbk : B.kind p = .andGate [] := binarizeKind_and_nil C W hW1 hW hk hdrop
        ext x
        simp [B.mem_support_and hbk]
      | cons c tail =>
        cases tail with
        | nil =>
          have hbk : B.kind p = .andGate [(c, ⟨0, hW1⟩)] :=
            binarizeKind_and_singleton C W hW1 hW hk hdrop
          have hc : c ∈ cs := List.mem_of_mem_drop (by rw [hdrop]; exact List.mem_cons_self ..)
          have hsc := hchild_zero c (by simp [hk, GateKind.children, hc])
          ext x
          simp [B.mem_support_and hbk, hsc]
        | cons c' rest =>
          have hlt : p.2.val + 1 < W := by
            have hlen := congrArg List.length hdrop
            simp only [List.length_drop, List.length_cons] at hlen
            have := hW p.1 cs hk
            omega
          have hbk : B.kind p = .andGate [(c, ⟨0, hW1⟩), (p.1, ⟨p.2.val + 1, hlt⟩)] :=
            binarizeKind_and_cons_cons C W hW1 hW hk hdrop hlt
          have hc : c ∈ cs := List.mem_of_mem_drop (by rw [hdrop]; exact List.mem_cons_self ..)
          have hsc := hchild_zero c (by simp [hk, GateKind.children, hc])
          have hnext_lt : binarizeRank C W (p.1, ⟨p.2.val + 1, hlt⟩) < k := by
            rw [← hrank]
            simp only [binarizeRank]
            omega
          have hnext : B.support (p.1, ⟨p.2.val + 1, hlt⟩) =
              ((cs.drop (p.2.val + 1)).map C.support).foldr (· ∪ ·) ∅ :=
            (ih _ hnext_lt (p.1, ⟨p.2.val + 1, hlt⟩) rfl).2 cs hk
          have hdrop_next : cs.drop (p.2.val + 1) = c' :: rest := by
            rw [← List.drop_drop, hdrop]; rfl
          rw [hdrop_next] at hnext
          ext x
          simp [B.mem_support_and hbk, hsc, hnext]
    refine ⟨?_, hand⟩
    intro hp0
    cases hk : C.kind p.1 with
    | const b =>
      have hbk : B.kind p = .const b := binarizeKind_const C W hW1 hW hk
      rw [B.support_const hbk, C.support_const hk]
    | lit x b =>
      have hbk : B.kind p = .lit x b := binarizeKind_lit C W hW1 hW hk
      rw [B.support_lit hbk, C.support_lit hk]
    | orGate cs =>
      have hbk : B.kind p = .orGate (cs.map fun c => (c, ⟨0, hW1⟩)) :=
        binarizeKind_or C W hW1 hW hk
      ext x
      rw [B.mem_support_or hbk, C.mem_support_or hk]
      constructor
      · rintro ⟨q, hq, hxq⟩
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hq
        rw [hchild_zero c (by simp [hk, GateKind.children, hc])] at hxq
        exact ⟨c, hc, hxq⟩
      · rintro ⟨c, hc, hxc⟩
        refine ⟨(c, ⟨0, hW1⟩), List.mem_map.mpr ⟨c, hc, rfl⟩, ?_⟩
        rwa [hchild_zero c (by simp [hk, GateKind.children, hc])]
    | andGate cs =>
      rw [hand cs hk, hp0, List.drop_zero]
      ext x
      rw [mem_foldr_union', C.mem_support_and hk]
      simp

/-- AND-gate binarization of an arbitrary-fan-in `DNNF`: preserves decomposability,
satisfies `IsBinaryAnd`, preserves `Accepts`, and multiplies gate count by `W`. -/
def binarize (C : DNNF Gate X) (W : ℕ) (hW1 : 1 ≤ W)
    (hW : ∀ g cs, C.kind g = .andGate cs → cs.length ≤ W) : DNNF (Gate × Fin W) X where
  toNNF := binarizeNNF C W hW1 hW
  decomp p cs' hbk := by
    change binarizeKind C W hW1 hW p = .andGate cs' at hbk
    unfold binarizeKind at hbk
    split at hbk
    · cases hbk
    · cases hbk
    · cases hbk
    · next cs hk =>
      split at hbk
      · cases hbk; exact .nil
      · cases hbk; exact List.pairwise_singleton _ _
      · next c c' rest hdrop =>
        cases hbk
        simp only [List.pairwise_cons, List.mem_singleton, forall_eq]
        refine ⟨?_, by simp⟩
        have hsup1 := (binarizeNNF_support_aux C W hW1 hW _ (c, ⟨0, hW1⟩) rfl).1 rfl
        have hlt : p.2.val + 1 < W := by
          have hlen := congrArg List.length hdrop
          simp only [List.length_drop, List.length_cons] at hlen
          have := hW p.1 cs hk
          omega
        have hsup2 := (binarizeNNF_support_aux C W hW1 hW _ (p.1, ⟨p.2.val + 1, hlt⟩) rfl).2 cs hk
        have hdrop_next : cs.drop (p.2.val + 1) = c' :: rest := by
          rw [← List.drop_drop, hdrop]; rfl
        rw [hdrop_next] at hsup2
        rw [hsup1, hsup2]
        have hpw : (cs.drop p.2.val).Pairwise (fun c₁ c₂ => Disjoint (C.support c₁) (C.support c₂)) :=
          (C.decomp p.1 cs hk).drop
        rw [hdrop, List.pairwise_cons] at hpw
        refine disjoint_left.mpr fun x hxc hxrest => ?_
        obtain ⟨s, hs, hxs⟩ := (mem_foldr_union' _).mp hxrest
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hs
        exact disjoint_left.mp (hpw.1 d hd) hxc hxs

theorem binarize_isBinaryAnd (C : DNNF Gate X) (W : ℕ) (hW1 : 1 ≤ W)
    (hW : ∀ g cs, C.kind g = .andGate cs → cs.length ≤ W) :
    (C.binarize W hW1 hW).IsBinaryAnd := by
  intro p cs' hbk
  change binarizeKind C W hW1 hW p = .andGate cs' at hbk
  unfold binarizeKind at hbk
  split at hbk
  · cases hbk
  · cases hbk
  · cases hbk
  · split at hbk <;> cases hbk <;> simp

private theorem binarize_eval_aux (C : DNNF Gate X) (W : ℕ) (hW1 : 1 ≤ W)
    (hW : ∀ g cs, C.kind g = .andGate cs → cs.length ≤ W) (f : X → Bool) :
    ∀ k : ℕ, ∀ p : Gate × Fin W, binarizeRank C W p = k →
      (p.2.val = 0 → (C.binarize W hW1 hW).eval f p = C.eval f p.1) ∧
      (∀ cs, C.kind p.1 = .andGate cs →
        ((C.binarize W hW1 hW).eval f p = true ↔ ∀ c ∈ cs.drop p.2.val, C.eval f c = true)) := by
  let B := C.binarize W hW1 hW
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro p hrank
    have hchild_zero : ∀ c : Gate, c ∈ (C.kind p.1).children →
        B.eval f (c, ⟨0, hW1⟩) = C.eval f c := by
      intro c hc
      have hlt : C.rank c < C.rank p.1 := C.acyclic p.1 c hc
      have hr : binarizeRank C W (c, ⟨0, hW1⟩) < k := by
        rw [← hrank]
        simp only [binarizeRank]
        have hmul : C.rank c * W + W ≤ C.rank p.1 * W := by
          rw [← Nat.succ_mul]
          exact Nat.mul_le_mul_right W hlt
        omega
      exact (ih _ hr (c, ⟨0, hW1⟩) rfl).1 rfl
    have hand : ∀ cs, C.kind p.1 = .andGate cs →
        (B.eval f p = true ↔ ∀ c ∈ cs.drop p.2.val, C.eval f c = true) := by
      intro cs hk
      cases hdrop : cs.drop p.2.val with
      | nil =>
        have hbk : B.kind p = .andGate [] := binarizeKind_and_nil C W hW1 hW hk hdrop
        simp [B.eval_and_eq_true hbk]
      | cons c tail =>
        cases tail with
        | nil =>
          have hbk : B.kind p = .andGate [(c, ⟨0, hW1⟩)] :=
            binarizeKind_and_singleton C W hW1 hW hk hdrop
          have hc : c ∈ cs := List.mem_of_mem_drop (by rw [hdrop]; exact List.mem_cons_self ..)
          have hec := hchild_zero c (by simp [hk, GateKind.children, hc])
          simp [B.eval_and_eq_true hbk, hec]
        | cons c' rest =>
          have hlt : p.2.val + 1 < W := by
            have hlen := congrArg List.length hdrop
            simp only [List.length_drop, List.length_cons] at hlen
            have := hW p.1 cs hk
            omega
          have hbk : B.kind p = .andGate [(c, ⟨0, hW1⟩), (p.1, ⟨p.2.val + 1, hlt⟩)] :=
            binarizeKind_and_cons_cons C W hW1 hW hk hdrop hlt
          have hc : c ∈ cs := List.mem_of_mem_drop (by rw [hdrop]; exact List.mem_cons_self ..)
          have hec := hchild_zero c (by simp [hk, GateKind.children, hc])
          have hnext_lt : binarizeRank C W (p.1, ⟨p.2.val + 1, hlt⟩) < k := by
            rw [← hrank]
            simp only [binarizeRank]
            omega
          have hnext : B.eval f (p.1, ⟨p.2.val + 1, hlt⟩) = true ↔
              ∀ d ∈ cs.drop (p.2.val + 1), C.eval f d = true :=
            (ih _ hnext_lt (p.1, ⟨p.2.val + 1, hlt⟩) rfl).2 cs hk
          have hdrop_next : cs.drop (p.2.val + 1) = c' :: rest := by
            rw [← List.drop_drop, hdrop]; rfl
          rw [hdrop_next] at hnext
          simp [B.eval_and_eq_true hbk, hec, hnext]
    refine ⟨?_, hand⟩
    intro hp0
    cases hk : C.kind p.1 with
    | const b =>
      have hbk : B.kind p = .const b := binarizeKind_const C W hW1 hW hk
      rw [B.eval_const hbk, C.eval_const hk]
    | lit x b =>
      have hbk : B.kind p = .lit x b := binarizeKind_lit C W hW1 hW hk
      rw [B.eval_lit hbk, C.eval_lit hk]
    | orGate cs =>
      have hbk : B.kind p = .orGate (cs.map fun c => (c, ⟨0, hW1⟩)) :=
        binarizeKind_or C W hW1 hW hk
      apply Bool.eq_iff_iff.mpr
      rw [B.eval_or_eq_true hbk, C.eval_or_eq_true hk]
      constructor
      · rintro ⟨q, hq, hqe⟩
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hq
        rw [hchild_zero c (by simp [hk, GateKind.children, hc])] at hqe
        exact ⟨c, hc, hqe⟩
      · rintro ⟨c, hc, hce⟩
        refine ⟨(c, ⟨0, hW1⟩), List.mem_map.mpr ⟨c, hc, rfl⟩, ?_⟩
        rwa [hchild_zero c (by simp [hk, GateKind.children, hc])]
    | andGate cs =>
      apply Bool.eq_iff_iff.mpr
      rw [hand cs hk, hp0, List.drop_zero, C.eval_and_eq_true hk]

theorem binarize_accepts_iff (C : DNNF Gate X) (W : ℕ) (hW1 : 1 ≤ W)
    (hW : ∀ g cs, C.kind g = .andGate cs → cs.length ≤ W) (f : X → Bool) :
    (C.binarize W hW1 hW).Accepts f ↔ C.Accepts f := by
  unfold NNF.Accepts
  have h := (binarize_eval_aux C W hW1 hW f _ (C.root, ⟨0, hW1⟩) rfl).1 rfl
  change (C.binarize W hW1 hW).eval f (C.root, ⟨0, hW1⟩) = true ↔ C.eval f C.root = true
  rw [h]

end DNNF

/-- End-to-end finite lower bound for an arbitrary-fan-in `DNNF` (with AND-gate fan-in
bounded by `W ≥ 1`), obtained by applying `dnnf_lower_charged` to `C.binarize W`. -/
theorem dnnf_general_lower_charged {g L r h X Y d Q w u t : ℕ}
    (P_pad Gate : Type) [Fintype P_pad] [Nonempty P_pad] [Fintype Gate]
    (H_bud : Budget g L r h X Y d Q)
    (hx : X ≤ 2 ^ w) (hy : Y ≤ 2 ^ u) (hl : L ≤ 2 ^ t)
    (B O q H W : ℕ)
    (hB : 1 ≤ B) (hq : 1 ≤ q) (hH : 1 ≤ H) (hW1 : 1 ≤ W)
    (hBO : 3 * B + O < Fintype.card (Address X Y P_pad))
    (hsmall : q ^ 2 * (3 * B + O) ≤ Q ^ 2 * Fintype.card (Address X Y P_pad))
    (hlarge : 2 * H * Fintype.card (Address X Y P_pad) < q * B)
    (allowed : Finset (Address X Y P_pad → Bool))
    (hallow : allowed.card < 2 ^ (O + 1))
    (C : DNNF Gate (Address X Y P_pad))
    (hW : ∀ v cs, C.kind v = .andGate cs → cs.length ≤ W)
    (sound : ∀ f, C.Accepts f → f ∈ allowed)
    (covers : ∀ f, Cost (addressBank X Y w u P_pad) (witnessCost g L r h X Y w u t) {f} →
      C.Accepts f) :
    ∃ m : ℕ,
      Fintype.card (Address X Y P_pad) - O ≤ (m + 1) * (3 * B) ∧
      m + 1 ≤ Fintype.card (Address X Y P_pad) / B ∧
      1 ≤ m ∧
      2 ^ (h * r * (g * L) * (m + 1 - (m + 1) / H)) ≤
        ((Fintype.card (Address X Y P_pad) / B) * (2 * ((m + 1) * (2 * Q ^ 2)) + 1)) ^
          (m + 1 - (m + 1) / H) *
        (4 * (Fintype.card Gate * W * (m + 1))) ^ m *
        (2 * (m + 1) ^ m * allowed.card * (m + 1) ^ ((m + 1) / H) * (H * (m + 1)) ^ (m + 1)) *
        2 ^ ((g * L + h * r * d) * (m + 1 - (m + 1) / H)) := by
  have h := dnnf_lower_charged P_pad (Gate × Fin W) H_bud hx hy hl B O q H hB hq hH
    hBO hsmall hlarge allowed hallow (C.binarize W hW1 hW) (C.binarize_isBinaryAnd W hW1 hW)
    (fun f hf => sound f ((C.binarize_accepts_iff W hW1 hW f).mp hf))
    (fun f hf => (C.binarize_accepts_iff W hW1 hW f).mpr (covers f hf))
  simpa only [Fintype.card_prod, Fintype.card_fin] using h

#check DNNF.exists_proofFrag_of_eval
#check DNNF.exists_proofFrag_of_accepts
#check DNNF.omitted_pow_le_card
#check DNNF.omitted_le_of_card_lt
#check history_power_bound
#check dnnf_lower_bound
#check dnnf_lower_charged
#check DNNF.binarize
#check DNNF.binarize_isBinaryAnd
#check DNNF.binarize_accepts_iff
#check dnnf_general_lower_charged
#print axioms DNNF.exists_proofFrag_of_accepts
#print axioms DNNF.omitted_pow_le_card
#print axioms dnnf_lower_bound
#print axioms dnnf_lower_charged
#print axioms DNNF.binarize
#print axioms DNNF.binarize_accepts_iff
#print axioms dnnf_general_lower_charged
end
end AdaptiveMCSP
