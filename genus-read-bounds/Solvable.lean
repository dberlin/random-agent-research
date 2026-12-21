import Mathlib

/-!
# Monoids all of whose subgroups are solvable, and framed words over `A₅`
-/

namespace GenusReadBounds

/-- The alphabet of the word problem: the alternating group on five points. -/
abbrev A5 : Type := alternatingGroup (Fin 5)

/-- `SolvableSubgroups M`: every group that embeds (as a semigroup, i.e. with its own identity,
which need not be the identity of `M`) into the monoid `M` is solvable.  This is the usual
"`M` contains only solvable groups" condition of Barrington–Straubing–Thérien. -/
def SolvableSubgroups (M : Type) [Monoid M] : Prop :=
  ∀ (H : Type) [Group H] (f : H →ₙ* M), Function.Injective f → Group.IsSolvable H

/-- Key lemma: a multiplicative map from a group `H` into a monoid with only solvable subgroups
is constant (equal to its value at `1`) on some term of the derived series of `H`. -/
theorem SolvableSubgroups.exists_derivedSeries {N : Type} [Monoid N] (hN : SolvableSubgroups N)
    {H : Type} [Group H] (f : H →ₙ* N) :
    ∃ n : ℕ, ∀ h ∈ Subgroup.derivedSeries H n, f h = f 1 := by
  let c : Con H := Con.ker f
  let g : c.Quotient →ₙ* N :=
    { toFun := fun q => Con.liftOn q f (fun _ _ h => h)
      map_mul' := fun a b => Con.induction_on₂ a b (fun x y => map_mul f x y) }
  have hg : Function.Injective g := by
    intro a b
    refine Con.induction_on₂ a b (fun x y h => ?_)
    have h' : f x = f y := h
    exact (Con.eq c).2 h'
  obtain ⟨n, hn⟩ := (hN c.Quotient g hg).solvable
  refine ⟨n, fun h hh => ?_⟩
  have h2 : c.mk' h ∈ Subgroup.derivedSeries c.Quotient n :=
    Subgroup.map_derivedSeries_le_derivedSeries c.mk' n (Subgroup.mem_map_of_mem _ hh)
  rw [hn, Subgroup.mem_bot] at h2
  exact (Con.eq c (a := h) (b := 1)).1 h2

theorem SolvableSubgroups.prod {P Q : Type} [Monoid P] [Monoid Q]
    (hP : SolvableSubgroups P) (hQ : SolvableSubgroups Q) : SolvableSubgroups (P × Q) := by
  intro H _ f hf
  obtain ⟨n₁, h₁⟩ := hP.exists_derivedSeries
    (⟨fun h => (f h).1, fun a b => congrArg Prod.fst (map_mul f a b)⟩ : H →ₙ* P)
  obtain ⟨n₂, h₂⟩ := hQ.exists_derivedSeries
    (⟨fun h => (f h).2, fun a b => congrArg Prod.snd (map_mul f a b)⟩ : H →ₙ* Q)
  refine ⟨⟨max n₁ n₂, ?_⟩⟩
  rw [eq_bot_iff]
  intro h hh
  rw [Subgroup.mem_bot]
  apply hf
  exact Prod.ext (h₁ h (Subgroup.derivedSeries_antitone H (le_max_left n₁ n₂) hh))
    (h₂ h (Subgroup.derivedSeries_antitone H (le_max_right n₁ n₂) hh))

theorem SolvableSubgroups.of_idem {Q : Type} [Monoid Q] (h : ∀ x : Q, x * x = x) :
    SolvableSubgroups Q := by
  intro H _ f hf
  have h1 : ∀ x : H, x = 1 := fun x => by
    have hx : x * x = x := hf (by rw [map_mul]; exact h _)
    exact mul_left_cancel (hx.trans (mul_one x).symm)
  have : Subsingleton H := ⟨fun a b => (h1 a).trans (h1 b).symm⟩
  infer_instance

/-- The opposite of a monoid with only solvable subgroups has only solvable subgroups. -/
theorem SolvableSubgroups.op {M : Type} [Monoid M] (hM : SolvableSubgroups M) :
    SolvableSubgroups Mᵐᵒᵖ := by
  intro H _ f hf
  let f' : H →ₙ* M :=
    { toFun := fun h => MulOpposite.unop (f h⁻¹)
      map_mul' := fun a b => by
        show MulOpposite.unop (f (a * b)⁻¹) = MulOpposite.unop (f a⁻¹) * MulOpposite.unop (f b⁻¹)
        rw [mul_inv_rev, map_mul, MulOpposite.unop_mul] }
  exact hM H f' (fun a b hab => inv_injective (hf (MulOpposite.unop_injective hab)))

/-- A finite product of monoids with only solvable subgroups has only solvable subgroups. -/
theorem SolvableSubgroups.pi {ι : Type} [Finite ι] {N : ι → Type} [∀ i, Monoid (N i)]
    (hN : ∀ i, SolvableSubgroups (N i)) : SolvableSubgroups (∀ i, N i) := by
  intro H _ f hf
  have h1 : ∀ i, ∃ n : ℕ, ∀ h ∈ Subgroup.derivedSeries H n, f h i = f 1 i := fun i =>
    (hN i).exists_derivedSeries
      (⟨fun h => f h i, fun a b => congrFun (map_mul f a b) i⟩ : H →ₙ* N i)
  choose n hn using h1
  obtain ⟨B, hB⟩ := Finite.exists_le n
  refine ⟨⟨B, ?_⟩⟩
  rw [eq_bot_iff]
  intro h hh
  rw [Subgroup.mem_bot]
  apply hf
  funext i
  exact hn i h (Subgroup.derivedSeries_antitone H (hB i) hh)

/-- `A₅` is perfect: every term of its derived series is the whole group. -/
theorem derivedSeries_A5 (n : ℕ) : Subgroup.derivedSeries A5 n = ⊤ := by
  have : IsSimpleGroup A5 := alternatingGroup.isSimpleGroup (by simp)
  have := Subgroup.derivedSeries_normal A5 n
  rcases Subgroup.Normal.eq_bot_or_eq_top (Subgroup.derivedSeries A5 n) with h | h
  · exfalso
    have : Group.IsSolvable A5 := ⟨⟨n, h⟩⟩
    refine Equiv.Perm.not_isSolvable_fin_5 ?_
    exact Group.isSolvable_of_ker_le_range (alternatingGroup (Fin 5)).subtype
      (Equiv.Perm.sign : Equiv.Perm (Fin 5) →* ℤˣ)
      (by rw [Subgroup.range_subtype]; exact le_rfl)
  · exact h

/-- Every element of a finite monoid has an idempotent positive power. -/
theorem exists_idem_pow {T : Type} [Monoid T] [Finite T] (x : T) :
    ∃ k : ℕ, 0 < k ∧ x ^ k * x ^ k = x ^ k := by
  have main : ∀ m d : ℕ, 0 < d → x ^ m = x ^ (m + d) →
      ∃ k : ℕ, 0 < k ∧ x ^ k * x ^ k = x ^ k := by
    intro m d hd h
    have key : ∀ k i : ℕ, x ^ (m + i + k * d) = x ^ (m + i) := by
      intro k
      induction k with
      | zero => intro i; rw [Nat.zero_mul, Nat.add_zero]
      | succ k ih =>
        intro i
        calc x ^ (m + i + (k + 1) * d) = x ^ (m + d) * x ^ (i + k * d) := by
              rw [← pow_add]; congr 1; ring
          _ = x ^ m * x ^ (i + k * d) := by rw [← h]
          _ = x ^ (m + i + k * d) := by rw [← pow_add]; congr 1; ring
          _ = x ^ (m + i) := ih i
    refine ⟨(m + 1) * d, Nat.mul_pos (Nat.succ_pos m) hd, ?_⟩
    obtain ⟨i, hi⟩ : ∃ i, (m + 1) * d = m + i := ⟨(m + 1) * d - m, by
      have : m + 1 ≤ (m + 1) * d := Nat.le_mul_of_pos_right _ hd
      omega⟩
    have e1 : x ^ ((m + 1) * d) = x ^ (m + i) := by rw [hi]
    calc x ^ ((m + 1) * d) * x ^ ((m + 1) * d)
        = x ^ (m + i) * x ^ ((m + 1) * d) := by rw [e1]
      _ = x ^ (m + i + (m + 1) * d) := (pow_add x _ _).symm
      _ = x ^ (m + i) := key (m + 1) i
      _ = x ^ ((m + 1) * d) := e1.symm
  obtain ⟨m, n, hne, h⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => x ^ n)
  have h' : x ^ m = x ^ n := h
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact main m (n - m) (by omega) (by rw [Nat.add_sub_of_le hlt.le]; exact h')
  · exact main n (m - n) (by omega) (by rw [Nat.add_sub_of_le hlt.le]; exact h'.symm)

/-- The local monoid `e T e` at an idempotent `e` of a monoid `T`. -/
structure Loc {T : Type} [Monoid T] (e : T) (he : e * e = e) : Type where
  /-- the underlying element -/
  val : T
  /-- `e` is a left identity -/
  left : e * val = val
  /-- `e` is a right identity -/
  right : val * e = val

namespace Loc

variable {T : Type} [Monoid T] {e : T} {he : e * e = e}

theorem ext' {x y : Loc e he} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

instance : Monoid (Loc e he) where
  mul x y := ⟨x.val * y.val, by rw [← mul_assoc, x.left], by rw [mul_assoc, y.right]⟩
  mul_assoc x y z := ext' (mul_assoc x.val y.val z.val)
  one := ⟨e, he, he⟩
  one_mul x := ext' x.left
  mul_one x := ext' x.right

instance [Finite T] : Finite (Loc e he) :=
  Finite.of_injective (fun x : Loc e he => x.val) (fun _ _ h => ext' h)

end Loc

/-- The set underlying the local monoid `e T e`. -/
def locSet {T : Type} [Monoid T] (e : T) : Set T := {x | e * x = x ∧ x * e = x}

/-- Core lemma: a finite monoid `T` mapping onto a perfect group `G` contains a group mapping
onto `G`; on a deep enough term of its derived series, any multiplicative map into a monoid with
only solvable subgroups is constant, while that term still maps onto `G`. -/
theorem core {T : Type} [Monoid T] [Finite T] {G : Type} [Group G]
    (hG : ∀ n, Subgroup.derivedSeries G n = ⊤) (π : T →* G) (hπ : Function.Surjective π)
    {N : Type} [Monoid N] (hN : SolvableSubgroups N) (φ : T →ₙ* N) :
    ∃ t₀ : N, ∀ g : G, ∃ s : T, φ s = t₀ ∧ π s = g := by
  have : Nonempty {e : T // e * e = e} := ⟨⟨1, mul_one 1⟩⟩
  obtain ⟨⟨e, he⟩, hmin⟩ := Finite.exists_min
    (fun e : {e : T // e * e = e} => (locSet e.1).ncard)
  -- every element of the local monoid at `e` is a unit
  have hunit : ∀ x : Loc e he, IsUnit x := by
    intro x
    obtain ⟨k, hk, hidem⟩ := exists_idem_pow x
    have hf : (x ^ k).val * (x ^ k).val = (x ^ k).val := congrArg Loc.val hidem
    have hsub : locSet (x ^ k).val ⊆ locSet e := by
      rintro y ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · rw [← h1, ← mul_assoc, (x ^ k).left]
      · rw [← h2, mul_assoc, (x ^ k).right]
    have hle : (locSet e).ncard ≤ (locSet (x ^ k).val).ncard := hmin ⟨(x ^ k).val, hf⟩
    have heq : locSet (x ^ k).val = locSet e :=
      Set.eq_of_subset_of_ncard_le hsub hle (Set.toFinite _)
    have hmem : e ∈ locSet (x ^ k).val := by
      rw [heq]; exact ⟨he, he⟩
    have h1 : x ^ k = 1 := Loc.ext' ((x ^ k).right.symm.trans hmem.1)
    exact ⟨⟨x, x ^ (k - 1), by rw [mul_pow_sub_one hk.ne', h1],
      by rw [pow_sub_one_mul hk.ne', h1]⟩, rfl⟩
  have hπe : π e = 1 := by
    have h := congrArg π he
    rw [map_mul] at h
    exact mul_left_cancel (h.trans (mul_one _).symm)
  let ψ : (Loc e he)ˣ →ₙ* N :=
    { toFun := fun u => φ u.val.val
      map_mul' := fun a b => map_mul φ a.val.val b.val.val }
  let π' : (Loc e he)ˣ →* G :=
    { toFun := fun u => π u.val.val
      map_one' := hπe
      map_mul' := fun a b => map_mul π a.val.val b.val.val }
  have hsurj : Function.Surjective π' := by
    intro g
    obtain ⟨t, rfl⟩ := hπ g
    let y : Loc e he :=
      ⟨e * t * e, by rw [← mul_assoc, ← mul_assoc, he], by rw [mul_assoc, he]⟩
    refine ⟨(hunit y).unit, ?_⟩
    show π (e * t * e) = π t
    rw [map_mul, map_mul, hπe, one_mul, mul_one]
  obtain ⟨n, hn⟩ := hN.exists_derivedSeries ψ
  refine ⟨φ e, fun g => ?_⟩
  have hg : g ∈ (Subgroup.derivedSeries (Loc e he)ˣ n).map π' := by
    rw [Subgroup.map_derivedSeries_eq hsurj, hG]; exact Subgroup.mem_top g
  obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.1 hg
  exact ⟨h.val.val, hn h hh, rfl⟩

/-- The block of length `3 * P` carrying the letter `g`, padded with the letter `1`. -/
def bw {G : Type} [One G] (P : ℕ) (g : G) : List G :=
  List.replicate P 1 ++ (g :: (List.replicate (P - 1) 1 ++ List.replicate P 1))

theorem bw_length {G : Type} [One G] (P : ℕ) (g : G) (hP : P ≠ 0) :
    (bw P g).length = 3 * P := by
  simp only [bw, List.length_append, List.length_cons, List.length_replicate]
  omega

/-- Abstract form of the framed-words lemma. -/
theorem framed_abstract {G : Type} [Group G] [Finite G]
    (hG : ∀ n, Subgroup.derivedSeries G n = ⊤)
    {S : Type} [Monoid S] [Finite S] {N : Type} [Monoid N] (hN : SolvableSubgroups N)
    (φ : S →* N) (π : S →* G) (ι : G → S) (hι : ∀ a, π (ι a) = a) :
    ∃ (r : ℕ) (U : G → List G) (t₀ : N), (∀ g, (U g).length = r) ∧
      (∀ g, π ((U g).map ι).prod = g) ∧ (∀ g, φ ((U g).map ι).prod = t₀) := by
  obtain ⟨P, hP, hE⟩ := exists_idem_pow (ι 1)
  have hP0 : P ≠ 0 := hP.ne'
  have hβ : ∀ g, ((bw P g).map ι).prod = ι 1 ^ P * (ι g * (ι 1 ^ (P - 1) * ι 1 ^ P)) := by
    intro g
    simp only [bw, List.map_append, List.prod_append, List.map_cons, List.prod_cons,
      List.map_replicate, List.prod_replicate]
  have hβ1 : ((bw P 1).map ι).prod = ι 1 ^ P := by
    rw [hβ, ← mul_assoc (ι 1), mul_pow_sub_one hP0, hE, hE]
  have hπE : π (ι 1 ^ P) = 1 := by rw [map_pow, hι, one_pow]
  let β' : G → Loc (ι 1 ^ P) hE := fun g =>
    ⟨((bw P g).map ι).prod, by rw [hβ g, ← mul_assoc, hE],
      by rw [hβ g]; simp only [mul_assoc, hE]⟩
  let T : Submonoid (Loc (ι 1 ^ P) hE) := Submonoid.closure (Set.range β')
  let πT : T →* G :=
    { toFun := fun t => π t.1.val
      map_one' := hπE
      map_mul' := fun a b => map_mul π a.1.val b.1.val }
  let φT : T →ₙ* N :=
    { toFun := fun t => φ t.1.val
      map_mul' := fun a b => map_mul φ a.1.val b.1.val }
  have hsurjT : Function.Surjective πT := by
    intro g
    refine ⟨⟨β' g, Submonoid.subset_closure ⟨g, rfl⟩⟩, ?_⟩
    show π ((bw P g).map ι).prod = g
    rw [hβ g]
    simp [hι]
  obtain ⟨t₀, ht₀⟩ := core hG πT hsurjT hN φT
  have hwords : ∀ s : Loc (ι 1 ^ P) hE, s ∈ Submonoid.closure (Set.range β') →
      ∃ (c : ℕ) (w : List G), w.length = c * (3 * P) ∧ (w.map ι).prod = s.val := by
    intro s hs
    refine Submonoid.closure_induction
      (motive := fun s _ => ∃ (c : ℕ) (w : List G),
        w.length = c * (3 * P) ∧ (w.map ι).prod = s.val) ?_ ?_ ?_ hs
    · rintro _ ⟨g, rfl⟩
      exact ⟨1, bw P g, by rw [bw_length P g hP0, one_mul], rfl⟩
    · exact ⟨1, bw P 1, by rw [bw_length P 1 hP0, one_mul], hβ1⟩
    · rintro a b _ _ ⟨c₁, w₁, hl₁, hw₁⟩ ⟨c₂, w₂, hl₂, hw₂⟩
      exact ⟨c₁ + c₂, w₁ ++ w₂, by rw [List.length_append, hl₁, hl₂, Nat.add_mul],
        (by rw [List.map_append, List.prod_append, hw₁, hw₂] :
          ((w₁ ++ w₂).map ι).prod = a.val * b.val)⟩
  have hex : ∀ g : G, ∃ (c : ℕ) (w : List G), w.length = c * (3 * P) ∧
      π (w.map ι).prod = g ∧ φ (w.map ι).prod = t₀ ∧
      (w.map ι).prod * ι 1 ^ P = (w.map ι).prod := by
    intro g
    obtain ⟨s, hs1, hs2⟩ := ht₀ g
    obtain ⟨c, w, hl, hw⟩ := hwords s.1 s.2
    refine ⟨c, w, hl, ?_, ?_, ?_⟩
    · rw [hw]; exact hs2
    · rw [hw]; exact hs1
    · rw [hw]; exact s.1.right
  choose c w hl hπw hφw hEw using hex
  obtain ⟨C, hC⟩ := Finite.exists_le c
  have hpad : ∀ s : S, s * ι 1 ^ P = s → ∀ m : ℕ, s * (ι 1 ^ P) ^ m = s := by
    intro s hs m
    induction m with
    | zero => rw [pow_zero, mul_one]
    | succ m ih => rw [pow_succ, ← mul_assoc, ih, hs]
  have hval : ∀ g, ((w g ++ List.replicate ((C - c g) * (3 * P)) 1).map ι).prod
      = ((w g).map ι).prod := by
    intro g
    rw [List.map_append, List.prod_append, List.map_replicate, List.prod_replicate,
      show (C - c g) * (3 * P) = P * ((C - c g) * 3) by ring, pow_mul]
    exact hpad _ (hEw g) _
  refine ⟨C * (3 * P), fun g => w g ++ List.replicate ((C - c g) * (3 * P)) 1, t₀,
    fun g => ?_, fun g => ?_, fun g => ?_⟩
  · show (w g ++ List.replicate ((C - c g) * (3 * P)) 1).length = C * (3 * P)
    rw [List.length_append, List.length_replicate, hl g, ← Nat.add_mul,
      Nat.add_sub_of_le (hC g)]
  · show π ((w g ++ List.replicate ((C - c g) * (3 * P)) 1).map ι).prod = g
    rw [hval g]; exact hπw g
  · show φ ((w g ++ List.replicate ((C - c g) * (3 * P)) 1).map ι).prod = t₀
    rw [hval g]; exact hφw g

theorem exists_framed_words (M : Type) [Monoid M] [Finite M] (hM : SolvableSubgroups M) :
    ∃ (r : ℕ) (U : A5 → List A5),
      (∀ g, (U g).length = r) ∧
      (∀ g, (U g).prod = g) ∧
      (∀ (τ : A5 → M) (g g' : A5), ((U g).map τ).prod = ((U g').map τ).prod) ∧
      (∀ (τ : A5 → M) (g g' : A5),
        ((U g).reverse.map τ).prod = ((U g').reverse.map τ).prod) := by
  have : Finite Mᵐᵒᵖ := Finite.of_equiv M MulOpposite.opEquiv
  have hN : SolvableSubgroups ((A5 → M) → M × Mᵐᵒᵖ) :=
    SolvableSubgroups.pi (ι := A5 → M) (N := fun _ => M × Mᵐᵒᵖ) (fun _ => hM.prod hM.op)
  let ι : A5 → ((A5 → M) → M × Mᵐᵒᵖ) × A5 :=
    fun a => (fun τ => (τ a, MulOpposite.op (τ a)), a)
  obtain ⟨r, U, t₀, hlen, hπ, hφ⟩ := framed_abstract derivedSeries_A5 hN
    (MonoidHom.fst ((A5 → M) → M × Mᵐᵒᵖ) A5) (MonoidHom.snd ((A5 → M) → M × Mᵐᵒᵖ) A5) ι
    (fun _ => rfl)
  have ha : ∀ l : List A5, ((l.map ι).prod).2 = l.prod := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      calc ((a :: l).map ι).prod.2 = (ι a * (l.map ι).prod).2 := by
            rw [List.map_cons, List.prod_cons]
        _ = a * ((l.map ι).prod).2 := rfl
        _ = (a :: l).prod := by rw [ih, List.prod_cons]
  have hb : ∀ (l : List A5) (τ : A5 → M), (((l.map ι).prod).1 τ).1 = (l.map τ).prod := by
    intro l τ
    induction l with
    | nil => rfl
    | cons a l ih =>
      calc (((a :: l).map ι).prod.1 τ).1 = ((ι a * (l.map ι).prod).1 τ).1 := by
            rw [List.map_cons, List.prod_cons]
        _ = τ a * (((l.map ι).prod).1 τ).1 := rfl
        _ = ((a :: l).map τ).prod := by rw [ih, List.map_cons, List.prod_cons]
  have hc : ∀ (l : List A5) (τ : A5 → M),
      MulOpposite.unop (((l.map ι).prod).1 τ).2 = (l.reverse.map τ).prod := by
    intro l τ
    induction l with
    | nil => rfl
    | cons a l ih =>
      calc MulOpposite.unop (((a :: l).map ι).prod.1 τ).2
          = MulOpposite.unop ((ι a * (l.map ι).prod).1 τ).2 := by
            rw [List.map_cons, List.prod_cons]
        _ = MulOpposite.unop (((l.map ι).prod).1 τ).2 * τ a := rfl
        _ = ((a :: l).reverse.map τ).prod := by rw [ih]; simp
  have key : ∀ g g' : A5, ((U g).map ι).prod.1 = ((U g').map ι).prod.1 :=
    fun g g' => (hφ g).trans (hφ g').symm
  refine ⟨r, U, hlen, fun g => (ha (U g)).symm.trans (hπ g), ?_, ?_⟩
  · intro τ g g'
    rw [← hb (U g) τ, ← hb (U g') τ, key g g']
  · intro τ g g'
    rw [← hc (U g) τ, ← hc (U g') τ, key g g']

end GenusReadBounds
