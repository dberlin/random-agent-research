import FlatLoss

/-! Matching intrinsic Walsh coefficients on pairs and triples of arbitrary affine flats. -/
namespace AffineCoverRank.Flats
open Finset Real
noncomputable section
variable {n : ℕ}

def localSp (f : Cube n → ℝ) (U : Space n) (b : Cube n) :=
  sp (fun x => f (inc (perp U) x + b))

lemma local_le {f g : Cube n → ℝ} {U : Space n} {b : Cube n}
    (h : ∀ x, x+b ∈ perp U → f x = g x) : localSp f U b ≤ sp g := by
  have e : (fun x => f (inc (perp U) x + b)) = fun x => g (inc (perp U) x + b) :=
    funext fun x => h _ (by rw [add_assoc,add_self_cube,add_zero]; exact inc_mem _ _)
  rw [localSp,e]; exact sp_affine _ _ _
lemma local_self (f : Cube n → ℝ) (U : Space n) (b : Cube n) : localSp f U b ≤ sp f :=
  sp_affine _ _ _

lemma plus_mem {U : Space n} {x y z : Cube n} (a : x+y ∈ U) (b : y+z ∈ U) : x+z ∈ U := by
  simpa only [← add_assoc,add_assoc x y y,add_self_cube,add_zero] using U.add_mem a b
lemma chi_flat {U : Space n} {u v x b : Cube n} (hu : u+v ∈ U) (hx : x+b ∈ perp U) :
    chi u x * chi v x = chi u b * chi v b := by
  have e := mem_perp.mp hx _ hu
  rw [dot_comm,dot_add_right] at e
  have eq : ∀ a b : ZMod 2, a+b = 0 → a = b := by decide
  rw [← chi_add_left,← chi_add_left,chi,chi,eq _ _ e]

private lemma cell_transform (g : Cube n → ℝ) (U : Space n) (b u : Cube n) :
    (2:ℝ)^n * walsh (fun x => g (inc (perp U) x + b)) (tr (inc (perp U)) u) =
    2 ^ dim (perp U) * ∑ v ∈ cell (wsupp g) U u, walsh g v * chi v b := by
  classical
  let A := inc (perp U)
  have hk : LinearMap.ker (tr A) = U := perp_perp U
  have h (v : Cube n) : tr A v = tr A u ↔ v+u ∈ U := by
    rw [← add_eq_zero_iff_eq', ← map_add,← LinearMap.mem_ker,hk]
  have e (x : Cube (dim (perp U))) :
      (2:ℝ)^n * (g (A x + b) * chi (tr A u) x) =
      ∑ v, walsh g v * chi v b * chi (tr A v + tr A u) x := by
    rw [← mul_assoc,← walsh_inversion,sum_mul]
    refine sum_congr rfl fun v _ => ?_
    rw [chi_add_right,chi_add_left,show chi v (A x) = chi (tr A v) x from
      congrArg sgn (dot_tr _ _ _).symm]; ring
  change _ * (∑ x, g (A x + b) * chi (tr A u) x) = _
  rw [mul_sum, sum_congr rfl (fun x _ => e x),sum_comm]
  simp_rw [← mul_sum,sum_chi,add_eq_zero_iff_eq',h]
  rw [mul_sum]
  refine (sum_subset (subset_univ (cell (wsupp g) U u)) ?_).symm.trans ?_
  · intro v _ hv
    simp only [mem_cell,wsupp,mem_filter,mem_univ,true_and] at hv
    split
    · next h' =>
      have hv' : walsh g v = 0 := by by_contra hz; exact hv ⟨hz,h'⟩
      rw [hv',zero_mul,zero_mul]
    · rw [mul_zero]
  · refine sum_congr rfl fun v hv => ?_
    rw [ite_eq_left (mem_cell.mp hv).2,mul_comm]

/-- A sparsest ambient extension gives one representative per occupied local frequency. -/
structure Rep (f : Cube n → ℝ) (U : Space n) (b : Cube n) where
  g : Cube n → ℝ
  agree : ∀ x, x+b ∈ perp U → g x = f x
  count : sp g = localSp f U b
  apart : ∀ x ∈ wsupp g, ∀ y ∈ wsupp g, y+x ∈ U → y = x

lemma hasRep (f : Cube n → ℝ) (U : Space n) (b : Cube n) : Nonempty (Rep f U b) := by
  classical
  let A := inc (perp U)
  obtain ⟨g,hg,ha⟩ := extend f A (inc_inj _) b
  rw [show A = inc (perp U) from rfl, inc_range] at ha
  have e : sp g = localSp f U b := le_antisymm hg (local_le fun x hx => (ha x hx).symm)
  have hsub : wsupp (fun x => g (A x + b)) ⊆ (wsupp g).image (tr A) := by
    intro v hv
    obtain ⟨u,rfl⟩ := tr_surj A (inc_inj _) v
    by_contra hn
    have emp : cell (wsupp g) U u = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hx' : x+u ∈ LinearMap.ker (tr A) := by
        rw [show LinearMap.ker (tr A) = U from perp_perp U]; exact (mem_cell.mp hx).2
      rw [LinearMap.mem_ker,map_add,add_eq_zero_iff_eq'] at hx'
      exact hn (mem_image.mpr ⟨x,(mem_cell.mp hx).1,hx'⟩)
    have hz := cell_transform g U b u
    rw [emp,sum_empty,mul_zero] at hz
    exact (mem_filter.mp hv).2 ((mul_eq_zero.mp hz).resolve_left (by positivity))
  have eq : (fun x => g (A x + b)) = fun x => f (A x + b) := funext fun x =>
    ha _ (by rw [add_assoc,add_self_cube,add_zero]; exact inc_mem _ _)
  rw [eq] at hsub
  have hinj := card_image_iff.mp (le_antisymm card_image_le
    (show (wsupp g).card ≤ ((wsupp g).image (tr A)).card from e.le.trans (card_le_card hsub)))
  refine ⟨g,ha,e,fun x hx y hy h => hinj hy hx ?_⟩
  rw [← add_eq_zero_iff_eq',← map_add,← LinearMap.mem_ker,
    show LinearMap.ker (tr A) = U from perp_perp U]; exact h

variable {f : Cube n → ℝ} {U V W : Space n} {b c d : Cube n}

def Isolated (S : Finset (Cube n)) (L : Space n) (x : Cube n) :=
  ∀ y ∈ S, y+x ∈ L → y = x
lemma Isolated.mono {S : Finset (Cube n)} {x} (h : Isolated S V x) (e : U ≤ V) :
    Isolated S U x := fun y hy he => h y hy (e he)
lemma Isolated.single {S : Finset (Cube n)} {x} (h : Isolated S V x) (hx : x ∈ S) :
    cell S V x = {x} := by
  ext y; rw [mem_singleton]
  exact ⟨fun hy => h _ (mem_cell.mp hy).1 (mem_cell.mp hy).2,by rintro rfl; exact self_cell _ hx⟩

lemma bits_zero {S : Finset (Cube n)} (h : ∀ x ∈ S, Isolated S U x) : bits S U = 0 := by
  refine sum_eq_zero fun x hx => ?_
  simp [(h x hx).single hx]

def bad (S : Finset (Cube n)) (L : Space n) : Finset (Cube n) := by
  classical exact S.filter fun x => ¬ Isolated S L x
lemma mem_bad {S : Finset (Cube n)} {x} : x ∈ bad S U ↔ x ∈ S ∧ ¬ Isolated S U x := by
  classical exact mem_filter
lemma bad_bits (S : Finset (Cube n)) (U : Space n) : ((bad S U).card : ℝ) ≤ bits S U := by
  classical
  rw [bad,← sum_boole]
  refine sum_le_sum fun x hx => ?_
  split
  · next h =>
    unfold Isolated at h; push Not at h
    obtain ⟨y,hy,he,hn⟩ := h
    have h2 : 2 ≤ (cell S U x).card := by
      exact one_lt_card.mpr ⟨y, mem_cell.mpr ⟨hy,he⟩, x,self_cell _ hx,hn⟩
    exact (logb_self_eq_one (by norm_num : (1:ℝ)<2)).symm.le.trans
      (logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast h2))
  · exact logb_nonneg (by norm_num) (by exact_mod_cast card_pos.mpr ⟨x,self_cell U hx⟩)

lemma vanishing_bits (f : Cube n → ℝ) (U : Space n) (b : Cube n)
    (h : ∀ x, x+b ∈ perp U → f x = 0) : (sp f : ℝ) ≤ bits (wsupp f) U := by
  have he : bad (wsupp f) U = wsupp f := by
    ext x; rw [mem_bad]
    refine ⟨And.left,fun hx => ⟨hx,fun hi => ?_⟩⟩
    have e := cell_transform f U b x
    have hz : (fun y => f (inc (perp U) y + b)) = 0 := funext fun y =>
      h _ (by rw [add_assoc,add_self_cube,add_zero]; exact inc_mem _ _)
    rw [hi.single hx,sum_singleton,hz] at e
    have he' : (2:ℝ)^dim (perp U) * (walsh f x * chi x b) = 0 := by
      simpa [walsh] using e.symm
    exact (mul_ne_zero (by positivity) (mul_ne_zero (mem_filter.mp hx).2 (chi_ne x b))) he'
  simpa only [he,sp] using bad_bits (wsupp f) U

private lemma common_pt (h : U ⊓ V = ⊥) (b c : Cube n) :
    ∃ e, e+b ∈ perp U ∧ e+c ∈ perp V := by
  have he : b+c ∈ perp U ⊔ perp V := by rw [perp_sum_top h]; trivial
  obtain ⟨u,hu,v,hv,eq⟩ := Submodule.mem_sup.mp he
  refine ⟨u+b,by rwa [add_assoc,add_self_cube,add_zero],?_⟩
  rwa [add_assoc,← eq,← add_assoc,add_self_cube,zero_add]

private lemma restrict_eq (a : Rep f U b) (a' : Rep f V c)
    {e : Cube n} (he : e+b ∈ perp U) (he' : e+c ∈ perp V) (x : Cube n) :
    ∑ y ∈ cell (wsupp a.g) (U ⊔ V) x, walsh a.g y * chi y e =
      ∑ y ∈ cell (wsupp a'.g) (U ⊔ V) x, walsh a'.g y * chi y e := by
  have eq : (fun z => a.g (inc (perp (U ⊔ V)) z + e)) =
      fun z => a'.g (inc (perp (U ⊔ V)) z + e) := by
    funext z
    have h := inc_mem (perp (U ⊔ V)) z
    have h' := (show perp (U ⊔ V) ≤ perp U ⊓ perp V from (perp_sup _ _).le) h
    rw [a.agree _ (by rw [add_assoc]; exact (perp U).add_mem h'.1 he),
      a'.agree _ (by rw [add_assoc]; exact (perp V).add_mem h'.2 he')]
  apply mul_left_cancel₀ (show (2:ℝ)^dim (perp (U ⊔ V)) ≠ 0 by positivity)
  rw [← cell_transform,← cell_transform,eq]

lemma Rep.partner (a : Rep f U b) (a' : Rep f V c) (h : U ⊓ V = ⊥)
    {x} (hx : x ∈ wsupp a.g) (iso : Isolated (wsupp a.g) (U ⊔ V) x) :
    ∃ y ∈ wsupp a'.g, y+x ∈ U ⊔ V := by
  obtain ⟨e,he,he'⟩ := common_pt h b c
  have e' := restrict_eq a a' he he' x
  rw [iso.single hx,sum_singleton] at e'
  obtain ⟨y,hy,_⟩ := exists_ne_zero_of_sum_ne_zero
    (e'.symm.trans_ne (mul_ne_zero (mem_filter.mp hx).2 (chi_ne _ _)))
  exact ⟨y,mem_cell.mp hy⟩

private lemma pair_value (a : Rep f U b) (a' : Rep f V c)
    {x y u} (hx : x ∈ wsupp a.g) (hy : y ∈ wsupp a'.g)
    (ix : Isolated (wsupp a.g) (U ⊔ V) x) (iy : Isolated (wsupp a'.g) (U ⊔ V) y)
    (hx' : x+u ∈ U) (hy' : y+u ∈ V) (h : U ⊓ V = ⊥) :
    walsh a.g x * chi (x+u) b = walsh a'.g y * chi (y+u) c := by
  obtain ⟨e,he,he'⟩ := common_pt h b c
  have e' := restrict_eq a a' he he' x
  have hxy : x+y ∈ U ⊔ V := plus_mem ((le_sup_left : U ≤ U ⊔ V) hx')
    ((le_sup_right : V ≤ U ⊔ V) (by rwa [add_comm]))
  rw [ix.single hx,cell_eq _ hxy,iy.single hy,sum_singleton,sum_singleton] at e'
  rw [chi_add_left,chi_add_left,← chi_flat hx' he,← chi_flat hy' he',← mul_assoc,← mul_assoc,e']

/-- Lift a pair of terms by their common ambient frequency. -/
def lift (a' : Rep f V c) (U : Space n) (x : Cube n) : Cube n := by
  classical
  exact if h : ∃ u, x+u ∈ U ∧ ∃ y ∈ wsupp a'.g, y+u ∈ V then h.choose else 0

private lemma lift_spec (a : Rep f U b) (a' : Rep f V c) (h : U ⊓ V = ⊥)
    {x} (hx : x ∈ wsupp a.g) (ix : Isolated (wsupp a.g) (U ⊔ V) x) :
    x+lift a' U x ∈ U ∧ ∃ y ∈ wsupp a'.g, y+lift a' U x ∈ V := by
  obtain ⟨y,hy,e⟩ := a.partner a' h hx ix
  obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp e
  have ex : ∃ z, x+z ∈ U ∧ ∃ y ∈ wsupp a'.g, y+z ∈ V := by
    refine ⟨x+u,by rwa [← add_assoc,add_self_cube,zero_add],y,hy,?_⟩
    rwa [← add_assoc,← he,add_comm u v,add_assoc,add_self_cube,add_zero]
  unfold lift; rw [dite_eq_left ex]; exact ex.choose_spec

/-- For a direct triple, compatibility on three pairs identifies the lifted term. -/
lemma triple_match (a : Rep f U b) (a' : Rep f V c) (a'' : Rep f W d)
    (h : U ⊓ V = ⊥) (h' : W ⊓ (U ⊔ V) = ⊥) {x} (hx : x ∈ wsupp a.g)
    (ix : Isolated (wsupp a.g) (U ⊔ V ⊔ W) x)
    (jy : ∀ y ∈ wsupp a'.g, y+x ∈ U ⊔ V ⊔ W → Isolated (wsupp a'.g) (U ⊔ V ⊔ W) y)
    (kz : ∀ z ∈ wsupp a''.g, z+x ∈ U ⊔ V ⊔ W → Isolated (wsupp a''.g) (U ⊔ V ⊔ W) z) :
    let u := lift a' U x
    ∃ z ∈ wsupp a''.g, z+u ∈ W ∧ walsh a.g x * chi (x+u) b = walsh a''.g z * chi (z+u) d := by
  intro u
  have huw : U ⊓ W = ⊥ := by
    rw [inf_comm]; exact eq_bot_iff.mpr ((inf_le_inf_left _ le_sup_left).trans h'.le)
  have hvw : V ⊓ W = ⊥ := by
    rw [inf_comm]; exact eq_bot_iff.mpr ((inf_le_inf_left _ le_sup_right).trans h'.le)
  have uw : U ⊔ W ≤ U ⊔ V ⊔ W := sup_le_sup_right le_sup_left _
  have vw : V ⊔ W ≤ U ⊔ V ⊔ W := sup_le_sup_right le_sup_right _
  obtain ⟨xu,y,hy,yu⟩ := lift_spec a a' h hx (ix.mono le_sup_left)
  have yx : y+x ∈ U ⊔ V := plus_mem ((le_sup_right : V ≤ U ⊔ V) yu)
    ((le_sup_left : U ≤ U ⊔ V) (by rwa [add_comm]))
  have iy := jy y hy ((le_sup_left : U ⊔ V ≤ U ⊔ V ⊔ W) yx)
  obtain ⟨z,hz,zx⟩ := a.partner a'' huw hx (ix.mono uw)
  have iz := kz z hz (uw zx)
  obtain ⟨t,ht,ty⟩ := a'.partner a'' hvw hy (iy.mono vw)
  have tz := iz _ ht (plus_mem (vw ty) (plus_mem
    ((le_sup_left : U ⊔ V ≤ U ⊔ V ⊔ W) yx) (by rw [add_comm]; exact uw zx)))
  subst t
  have zu : z+u ∈ W := by
    have hu : z+u ∈ U ⊔ W := plus_mem zx ((le_sup_left : U ≤ U ⊔ W) xu)
    have hv : z+u ∈ V ⊔ W := plus_mem ty ((le_sup_left : V ≤ V ⊔ W) yu)
    obtain ⟨r,hr,s,hs,er⟩ := Submodule.mem_sup.mp hu
    obtain ⟨t,ht,v,hv,et⟩ := Submodule.mem_sup.mp hv
    have he : r+t = s+v := (add_eq_zero_iff_eq' _ _).mp (by
      rw [add_add_add_comm,er,et,add_self_cube])
    have hz' : s+v = 0 := Submodule.disjoint_def.mp (disjoint_iff.mpr h') _
      (W.add_mem hs hv) (Submodule.mem_sup.mpr ⟨_,hr,_,ht,he⟩)
    have rt := (add_eq_zero_iff_eq' _ _).mp (he.trans hz')
    have r0 := Submodule.disjoint_def.mp (disjoint_iff.mpr h) r hr (rt.symm ▸ ht)
    rwa [← er,r0,zero_add]
  exact ⟨z,hz,zu,pair_value a a'' hx hz (ix.mono uw) (iz.mono uw) xu zu huw⟩

end
end AffineCoverRank.Flats
