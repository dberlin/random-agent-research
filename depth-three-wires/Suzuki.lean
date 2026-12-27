import Mathlib
import MinimalSimple

/-!
# Proposition 16(c): the Suzuki groups have a label class

Mathlib has no Suzuki groups.  The paper's proof of Proposition 16(c) uses of `Sz(q)` only a short
list of structural facts cited from the literature.  `SuzukiFacts G q` records exactly these facts
for an abstract group `G`, and `hasLabelClass_of_suzukiFacts` proves, from them alone, that `G`
has a label class.  The argument is the one of the paper: the label class consists of the
involutions of `G` and the conjugates of a fixed non-identity element `h` of the cyclic group `H`.
-/

namespace DepthThree

/-- The structural facts about the Suzuki group `G = Sz(q)`, `q = 2^(2k+1) ≥ 8`, used in the proof
of Proposition 16(c).  They are cited, not proved (Mathlib has no Suzuki groups), from

* M. Suzuki, *On a class of doubly transitive groups*, Ann. of Math. 75 (1962), 105–145;
* L. Héthelyi, E. Horváth, F. Petényi, *The depth of subgroups of Suzuki groups*,
  arXiv:1404.1523, Section 2.

The cited list is: `G` is a finite simple group; for a Sylow `2`-subgroup `F` of `G` with centre
`V`, the group `V` has order `q` and consists of the identity and the involutions of `F`; the
normalizer of `F` is `F H` with `H` cyclic of order `q - 1`; no non-identity element of `H`
commutes with a non-identity element of `F`; the normalizer of `H` is a dihedral group of order
`2 (q - 1)`.  The fields:

* `finite`, `simple`: `Sz(q)` is a finite simple group.
* `q_even`, `q_ge`: `q = 2^(2k+1)` with `k ≥ 1` is even and at least `8`.
* `exists_data` gives a Sylow `2`-subgroup `F` and subgroups `V`, `H` with, in this order:
  - `Nat.card V = q`: the centre `V` of `F` has order `q`;
  - `x ∈ V ↔ x ∈ F ∧ x * x = 1`: `V` consists of the identity and the involutions of `F`
    (that `V` is the centre of `F` is not used and not recorded);
  - `Nat.card H = q - 1` and `IsCyclic H`: `H` is cyclic of order `q - 1`;
  - `h * x * h⁻¹ ∈ F` for `h ∈ H`, `x ∈ F`: `H` lies in the normalizer `F H` of `F`;
  - `h * x ≠ x * h` for `1 ≠ h ∈ H`, `1 ≠ x ∈ F`: no non-identity element of `H` commutes with a
    non-identity element of `F`;
  - an element `a ∉ H` with `a * a = 1` and `a * h * a⁻¹ = h⁻¹` for `h ∈ H`: the normalizer of `H`
    is dihedral of order `2 (q - 1)`; since `q - 1 ≥ 7` is odd, its cyclic subgroup `H` of order
    `q - 1` is the rotation subgroup, and every element outside it is an involution inverting it.

Nothing else about `Sz(q)` is assumed.  The hypotheses are jointly satisfiable, because `Sz(q)`
satisfies them by the cited sources; a formal witness is not available since Mathlib does not
contain the Suzuki groups. -/
structure SuzukiFacts (G : Type) [Group G] (q : ℕ) : Prop where
  finite : Finite G
  simple : IsSimpleGroup G
  q_even : Even q
  q_ge : 8 ≤ q
  exists_data : ∃ (F : Sylow 2 G) (V H : Subgroup G),
    Nat.card V = q ∧
    (∀ x : G, x ∈ V ↔ x ∈ F ∧ x * x = 1) ∧
    Nat.card H = q - 1 ∧ IsCyclic H ∧
    (∀ h ∈ H, ∀ x ∈ F, h * x * h⁻¹ ∈ F) ∧
    (∀ h ∈ H, h ≠ 1 → ∀ x ∈ F, x ≠ 1 → h * x ≠ x * h) ∧
    (∃ a : G, a ∉ H ∧ a * a = 1 ∧ ∀ h ∈ H, a * h * a⁻¹ = h⁻¹)

namespace Suzuki

variable {G : Type} [Group G]

/-- The word `[b a b⁻¹, a]` commutes with conjugation. -/
theorem conj_word (g a b : G) :
    (g * b * g⁻¹ * (g * a * g⁻¹) * (g * b * g⁻¹)⁻¹) * (g * a * g⁻¹) *
        (g * b * g⁻¹ * (g * a * g⁻¹) * (g * b * g⁻¹)⁻¹)⁻¹ * (g * a * g⁻¹)⁻¹ =
      g * ((b * a * b⁻¹) * a * (b * a * b⁻¹)⁻¹ * a⁻¹) * g⁻¹ := by
  group

/-- For an involution `a` inverting `r` and `b = r a`: `[b a b⁻¹, a] = r⁴`. -/
theorem refl_word (r a : G) (h1 : a * r⁻¹ * a⁻¹ = r) (h2 : a * a = 1) :
    (r * a * a * (r * a)⁻¹) * a * (r * a * a * (r * a)⁻¹)⁻¹ * a⁻¹ = r ^ 4 := by
  have e : (r * a * a * (r * a)⁻¹) * a * (r * a * a * (r * a)⁻¹)⁻¹ * a⁻¹ =
      r * (a * r⁻¹ * a⁻¹) * (a * a) * r * (a * a)⁻¹ * (a * r⁻¹ * a⁻¹) := by group
  rw [e, h1, h2]
  simp [pow_succ]

/-- `[b a b⁻¹, a] = [[b, a], a]`. -/
theorem comm_word (a b : G) :
    (b * a * b⁻¹) * a * (b * a * b⁻¹)⁻¹ * a⁻¹ =
      (b * a * b⁻¹ * a⁻¹) * a * (b * a * b⁻¹ * a⁻¹)⁻¹ * a⁻¹ := by
  group

theorem conj_sq (g x : G) (hx : x * x = 1) : g * x * g⁻¹ * (g * x * g⁻¹) = 1 := by
  have e : g * x * g⁻¹ * (g * x * g⁻¹) = g * (x * x) * g⁻¹ := by group
  rw [e, hx]
  group

end Suzuki

open Suzuki in
/-- **Proposition 16(c).**  A group with the cited structural properties of the Suzuki group
`Sz(q)` has a label class: the involutions together with the conjugates of a non-identity element
of `H`. -/
theorem hasLabelClass_of_suzukiFacts {G : Type} [Group G] {q : ℕ} (hS : SuzukiFacts G q) :
    HasLabelClass G := by
  obtain ⟨hfin, hsimple, hqe, hq, F, V, H, hVq, hV, hHq, -, hHF, hfree, a, haH, haa, hinv⟩ := hS
  have := hfin
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hVsq : ∀ x ∈ V, x * x = 1 := fun x hx => ((hV x).1 hx).2
  have hVF : ∀ x ∈ V, x ∈ F := fun x hx => ((hV x).1 hx).1
  have hVncard : (V : Set G).ncard = q := by
    rw [← Nat.card_coe_set_eq]; exact hVq
  -- `H` normalizes `V`
  have hHV : ∀ k ∈ H, ∀ x ∈ V, k * x * k⁻¹ ∈ V := by
    intro k hk x hx
    rw [hV] at hx ⊢
    exact ⟨hHF k hk x hx.1, conj_sq k x hx.2⟩
  -- `H` is transitive on the involutions of `V`
  have htrans : ∀ x ∈ V, x ≠ 1 → ∀ y ∈ V, y ≠ 1 → ∃ k ∈ H, k * x * k⁻¹ = y := by
    intro x hx hx1 y hy hy1
    let f : H → G := fun k => (k : G) * x * (k : G)⁻¹
    have hf : Function.Injective f := by
      intro k k' hkk
      by_contra hne
      have hkk' : (k : G) * x * (k : G)⁻¹ = (k' : G) * x * (k' : G)⁻¹ := hkk
      have h1 : ((k' : G)⁻¹ * k) * x = x * ((k' : G)⁻¹ * k) := by
        calc ((k' : G)⁻¹ * k) * x = (k' : G)⁻¹ * ((k : G) * x * (k : G)⁻¹) * k := by group
          _ = x * ((k' : G)⁻¹ * k) := by rw [hkk']; group
      refine hfree _ (H.mul_mem (H.inv_mem k'.2) k.2) ?_ x (hVF x hx) hx1 h1
      intro h0
      exact hne (Subtype.ext (inv_mul_eq_one.mp h0).symm)
    have hsub : Set.range f ⊆ (V : Set G) \ {1} := by
      rintro _ ⟨k, rfl⟩
      refine ⟨hHV k k.2 x hx, ?_⟩
      intro h0
      exact hx1 (conj_eq_one_iff.mp h0)
    have e1 : (Set.range f).ncard = q - 1 := by
      rw [Set.ncard_range_of_injective hf, hHq]
    have e2 : ((V : Set G) \ {1}).ncard = q - 1 := by
      rw [Set.ncard_sdiff_singleton_of_mem V.one_mem, hVncard]
    have heq := Set.eq_of_subset_of_ncard_le hsub (by rw [e1, e2]) (Set.toFinite _)
    have hy' : y ∈ Set.range f := by rw [heq]; exact ⟨hy, hy1⟩
    obtain ⟨k, hk⟩ := hy'
    exact ⟨k, k.2, hk⟩
  -- by Sylow, every involution is conjugate to one in `V`
  have hinvol : ∀ u : G, u * u = 1 → u ≠ 1 → ∃ g : G, ∃ x ∈ V, x ≠ 1 ∧ u = g * x * g⁻¹ := by
    intro u huu hu1
    have hord : orderOf u = 2 := orderOf_eq_prime (by rw [pow_two]; exact huu) hu1
    have hp : IsPGroup 2 (Subgroup.zpowers u) :=
      IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hord]; rfl)
    obtain ⟨Q, hQ⟩ := hp.exists_le_sylow
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G F Q
    have huQ : u ∈ ((g • F : Sylow 2 G) : Set G) := by
      rw [hg]; exact hQ (Subgroup.mem_zpowers u)
    rw [Sylow.coe_smul, Set.mem_smul_set] at huQ
    obtain ⟨x, hxF, hxu⟩ := huQ
    have hxu' : g * x * g⁻¹ = u := by simpa [MulAut.smul_def] using hxu
    subst hxu'
    have hx1 : x ≠ 1 := fun h0 => hu1 (by rw [h0]; group)
    have hxx : x * x = 1 := by
      have e : x * x = g⁻¹ * (g * x * g⁻¹ * (g * x * g⁻¹)) * g := by group
      rw [e, huu]; group
    exact ⟨g, x, (hV x).2 ⟨hxF, hxx⟩, hx1, rfl⟩
  -- `V` has an element other than `1` and a given `x`
  have hpick : ∀ x : G, ∃ y ∈ V, y ≠ 1 ∧ y ≠ x := by
    intro x
    have hlt : ({1, x} : Set G).ncard < (V : Set G).ncard := by
      have h2 := Set.ncard_insert_le (1 : G) {x}
      rw [Set.ncard_singleton] at h2
      omega
    obtain ⟨y, hy, hy'⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hlt (Set.toFinite _)
    exact ⟨y, hy, fun h => hy' (by simp [h]), fun h => hy' (by simp [h])⟩
  -- every involution is a product of two involutions
  have hprod : ∀ u : G, u * u = 1 → u ≠ 1 →
      ∃ v w : G, (v * v = 1 ∧ v ≠ 1) ∧ (w * w = 1 ∧ w ≠ 1) ∧ u = v * w := by
    intro u huu hu1
    obtain ⟨g, x, hx, hx1, rfl⟩ := hinvol u huu hu1
    obtain ⟨y, hy, hy1, hyx⟩ := hpick x
    have hyxV : y * x ∈ V := V.mul_mem hy hx
    refine ⟨g * y * g⁻¹, g * (y * x) * g⁻¹, ⟨conj_sq g y (hVsq y hy), ?_⟩,
      ⟨conj_sq g _ (hVsq _ hyxV), ?_⟩, ?_⟩
    · exact fun h0 => hy1 (conj_eq_one_iff.mp h0)
    · intro h0
      have h1 : y * x = 1 := conj_eq_one_iff.mp h0
      exact hyx (mul_right_cancel (h1.trans (hVsq x hx).symm))
    · have e : g * y * g⁻¹ * (g * (y * x) * g⁻¹) = g * ((y * y) * x) * g⁻¹ := by group
      rw [e, hVsq y hy, one_mul]
  -- a non-identity element of `H`
  obtain ⟨h, hh, h1⟩ : ∃ h ∈ H, h ≠ 1 := by
    by_contra hcon
    push Not at hcon
    have hbot : H = ⊥ := (Subgroup.eq_bot_iff_forall H).2 hcon
    rw [hbot, Subgroup.card_bot] at hHq
    omega
  -- commutators with `h` stay in `V` and are non-trivial
  have hL1 : ∀ x ∈ V, x ≠ 1 → x * h * x⁻¹ * h⁻¹ ∈ V ∧ x * h * x⁻¹ * h⁻¹ ≠ 1 := by
    intro x hx hx1
    constructor
    · have e : x * h * x⁻¹ * h⁻¹ = x * (h * x⁻¹ * h⁻¹) := by group
      rw [e]
      exact V.mul_mem hx (hHV h hh _ (V.inv_mem hx))
    · intro h0
      have h2 : x * h * x⁻¹ = h := mul_inv_eq_one.mp h0
      have h3 : x * h = h * x := mul_inv_eq_iff_eq_mul.mp h2
      exact hfree h hh h1 x (hVF x hx) hx1 h3.symm
  -- reflections
  have ha1 : a ≠ 1 := fun h0 => haH (h0 ▸ H.one_mem)
  have hrefl : ∀ k ∈ H, (k * a) * (k * a) = 1 ∧ k * a ≠ 1 := by
    intro k hk
    constructor
    · have e : k * a * (k * a) = k * (a * k * a⁻¹) * (a * a) := by group
      rw [e, hinv k hk, haa]; group
    · intro h0
      apply haH
      rw [eq_inv_of_mul_eq_one_right h0]
      exact H.inv_mem hk
  let C : Set G := {u | (u * u = 1 ∧ u ≠ 1) ∨ ∃ g : G, u = g * h * g⁻¹}
  have hCinv : ∀ u : G, u * u = 1 → u ≠ 1 → u ∈ C := fun u h2 h3 => Or.inl ⟨h2, h3⟩
  -- one involution of `V` of the form `[b h b⁻¹, h]`
  obtain ⟨b0, hb0, hb01, -⟩ := hpick 1
  obtain ⟨hcV, hc1⟩ := hL1 b0 hb0 hb01
  obtain ⟨hu0V, hu01⟩ := hL1 _ hcV hc1
  -- every involution is `[b a b⁻¹, a]` with `a, b ∈ C`
  have hcommInv : ∀ u : G, u * u = 1 → u ≠ 1 →
      ∃ a ∈ C, ∃ b ∈ C, (b * a * b⁻¹) * a * (b * a * b⁻¹)⁻¹ * a⁻¹ = u := by
    intro u huu hu1
    obtain ⟨g, x, hx, hx1, rfl⟩ := hinvol u huu hu1
    obtain ⟨k, -, hkx⟩ := htrans _ hu0V hu01 x hx hx1
    refine ⟨g * k * h * (g * k)⁻¹, Or.inr ⟨g * k, rfl⟩, g * k * b0 * (g * k)⁻¹,
      hCinv _ (conj_sq _ _ (hVsq b0 hb0)) (fun h0 => hb01 (conj_eq_one_iff.mp h0)), ?_⟩
    rw [conj_word, comm_word, ← hkx]
    group
  -- a product of two involutions has the two splitting properties
  have hsplit : ∀ u v w : G, v * v = 1 → v ≠ 1 → w * w = 1 → w ≠ 1 → u = v * w →
      ∃ v w av bv aw bw : G, u = v * w ∧ v * v = 1 ∧ w * w = 1 ∧
        av * bv * av⁻¹ * bv⁻¹ = v ∧ aw * bw * aw⁻¹ * bw⁻¹ = w := by
    intro u v w hvv hv1 hww hw1 huvw
    obtain ⟨a₁, -, b₁, -, e₁⟩ := hcommInv v hvv hv1
    obtain ⟨a₂, -, b₂, -, e₂⟩ := hcommInv w hww hw1
    exact ⟨v, w, b₁ * a₁ * b₁⁻¹, a₁, b₂ * a₂ * b₂⁻¹, a₂, huvw, hvv, hww, e₁, e₂⟩
  have hsplit2 : ∀ u v w : G, v * v = 1 → v ≠ 1 → w * w = 1 → w ≠ 1 → u = v * w →
      ∃ v w c₁ c₂ c₃ c₄ : G, u = v * w ∧ v * v = 1 ∧ w * w = 1 ∧
        c₁ ∈ C ∧ c₂ ∈ C ∧ c₃ ∈ C ∧ c₄ ∈ C ∧ c₁ * c₂ = v ∧ c₃ * c₄ = w := by
    intro u v w hvv hv1 hww hw1 huvw
    obtain ⟨c₁, c₂, ⟨h11, h12⟩, ⟨h21, h22⟩, e₁⟩ := hprod v hvv hv1
    obtain ⟨c₃, c₄, ⟨h31, h32⟩, ⟨h41, h42⟩, e₂⟩ := hprod w hww hw1
    exact ⟨v, w, c₁, c₂, c₃, c₄, huvw, hvv, hww, hCinv _ h11 h12, hCinv _ h21 h22,
      hCinv _ h31 h32, hCinv _ h41 h42, e₁.symm, e₂.symm⟩
  -- a conjugate of `h` is a product of two (conjugated) reflections
  have hhsplit : ∀ g : G, ∃ v w : G, v * v = 1 ∧ v ≠ 1 ∧ w * w = 1 ∧ w ≠ 1 ∧
      g * h * g⁻¹ = v * w := by
    intro g
    obtain ⟨hr1, hr2⟩ := hrefl h hh
    refine ⟨g * (h * a) * g⁻¹, g * a * g⁻¹, conj_sq _ _ hr1,
      fun h0 => hr2 (conj_eq_one_iff.mp h0), conj_sq _ _ haa,
      fun h0 => ha1 (conj_eq_one_iff.mp h0), ?_⟩
    have e : g * (h * a) * g⁻¹ * (g * a * g⁻¹) = g * h * (a * a) * g⁻¹ := by group
    rw [e, haa, mul_one]
  refine ⟨C, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- closed under inverses
    rintro u (⟨huu, hu1⟩ | ⟨g, rfl⟩)
    · refine Or.inl ⟨?_, inv_ne_one.mpr hu1⟩
      rw [← mul_inv_rev, huu, inv_one]
    · refine Or.inr ⟨g * a, ?_⟩
      have e : g * a * h * (g * a)⁻¹ = g * (a * h * a⁻¹) * g⁻¹ := by group
      rw [e, hinv h hh]
      group
  · -- closed under conjugation
    rintro u (⟨huu, hu1⟩ | ⟨g, rfl⟩) g'
    · exact Or.inl ⟨conj_sq _ _ huu, fun h0 => hu1 (conj_eq_one_iff.mp h0)⟩
    · exact Or.inr ⟨g' * g, by group⟩
  · -- commutator form
    rintro u (⟨huu, hu1⟩ | ⟨g, rfl⟩)
    · exact hcommInv u huu hu1
    · have hc : (Nat.card H).Coprime 4 := by
        rw [hHq]
        have hodd : Odd (q - 1) := by
          obtain ⟨m, hm⟩ := hqe
          exact ⟨m - 1, by omega⟩
        exact Nat.Coprime.pow_right 2 (Nat.coprime_two_right.mpr hodd)
      obtain ⟨r, hr⟩ := (powCoprime hc).surjective ⟨h, hh⟩
      have hr4 : (r : G) ^ 4 = h := by
        have := congrArg Subtype.val hr
        simpa using this
      obtain ⟨hr1, hr2⟩ := hrefl r r.2
      have hinvr : a * (r : G)⁻¹ * a⁻¹ = r := by
        rw [hinv _ (H.inv_mem r.2), inv_inv]
      refine ⟨g * a * g⁻¹, hCinv _ (conj_sq _ _ haa) (fun h0 => ha1 (conj_eq_one_iff.mp h0)),
        g * (r * a) * g⁻¹, hCinv _ (conj_sq _ _ hr1) (fun h0 => hr2 (conj_eq_one_iff.mp h0)), ?_⟩
      rw [conj_word, refl_word _ a hinvr haa, hr4]
  · -- product of two involutions that are commutators
    rintro u (⟨huu, hu1⟩ | ⟨g, rfl⟩)
    · obtain ⟨v, w, ⟨hvv, hv1⟩, ⟨hww, hw1⟩, e⟩ := hprod u huu hu1
      exact hsplit u v w hvv hv1 hww hw1 e
    · obtain ⟨v, w, hvv, hv1, hww, hw1, e⟩ := hhsplit g
      exact hsplit _ v w hvv hv1 hww hw1 e
  · -- generation
    have hsubC : Group.conjugatesOfSet C ⊆ C := by
      intro y hy
      obtain ⟨x, hxC, hxy⟩ := Group.mem_conjugatesOfSet_iff.mp hy
      obtain ⟨c, rfl⟩ := isConj_iff.mp hxy
      rcases hxC with ⟨hxx, hx1⟩ | ⟨g, rfl⟩
      · exact Or.inl ⟨conj_sq _ _ hxx, fun h0 => hx1 (conj_eq_one_iff.mp h0)⟩
      · exact Or.inr ⟨c * g, by group⟩
    have hle : Subgroup.normalClosure C ≤ Subgroup.closure C :=
      Subgroup.closure_mono hsubC
    have hhC : h ∈ C := Or.inr ⟨1, by group⟩
    rcases hsimple.eq_bot_or_eq_top_of_normal (Subgroup.normalClosure C) with hb | ht
    · exfalso
      have : h ∈ Subgroup.normalClosure C := Subgroup.subset_normalClosure hhC
      rw [hb, Subgroup.mem_bot] at this
      exact h1 this
    · exact top_le_iff.mp (ht ▸ hle)
  · -- `SplitTwo`
    rintro u (⟨huu, hu1⟩ | ⟨g, rfl⟩)
    · obtain ⟨v, w, ⟨hvv, hv1⟩, ⟨hww, hw1⟩, e⟩ := hprod u huu hu1
      exact hsplit2 u v w hvv hv1 hww hw1 e
    · obtain ⟨v, w, hvv, hv1, hww, hw1, e⟩ := hhsplit g
      exact hsplit2 _ v w hvv hv1 hww hw1 e

end DepthThree

#print axioms DepthThree.hasLabelClass_of_suzukiFacts
