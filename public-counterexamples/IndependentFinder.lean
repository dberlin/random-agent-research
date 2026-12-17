module
public import Programs
@[expose] public section

noncomputable section
namespace Public
open Filter
variable {C : CircuitSAT} (F : Solver C) (c : ℕ)

/-- One pair of machines works at an unbounded set of lengths. -/
def Wins := ∃ (G : Sampler) (B : Finder C), PPTSampler C G ∧ PPTFinder C B ∧
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 - 1/(n:ℚ)^c ≤ Joint F G B n

/-- Work contrapositively, so we can use one finite choice of proposal instead
of coding its label in a mixture. Each filtered pair is fixed before the length. -/
theorem quiet (no : ¬ Wins F c) {G : Sampler} {H : Finder C}
    (g : PPTSampler C G) (h : PPTFinder C H) : ∀ᶠ n in atTop,
    risk (cap c n) (profile F (G n) (H n)) < tol c (degree F c) n := by
  let a := degree F c
  have hn : ¬ (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      1 - 1/(n:ℚ)^c ≤ Joint F (sample F c a G H) (recover c a H) n) :=
    fun t => no ⟨_,_,sample_fast F c a g h,recover_fast c a h,t⟩
  push Not at hn
  obtain ⟨N,k⟩ := hn
  filter_upwards [eventually_ge_atTop (N+1)] with n hN
  by_contra! loud
  exact (k n (by omega)).not_ge (public_filter F c a G H (by omega) loud)

theorem quiet_image (no : ¬ Wins F c) {D : ∀ n, Law (Word (q F c n))}
    {H : ∀ n, Rival C (q F c n)}
    (g : Fast C (constK (X := At Word (degree F c)) D))
    (h : Fast C (X := At Word (degree F c)) (Y := At (Opt Word) (degree F c)) (fun n => bare (H n))) :
    ∀ᶠ n in atTop, risk (cap c (q F c n)) (profile F (D n) (H n)) < tol c (degree F c) n := by
  have ha : 2 ≤ degree F c := (image F c).ha
  obtain ⟨N,hN⟩ := eventually_atTop.mp (quiet F c no (G_fast _ ha g) (H_fast F _ ha (H := H) h))
  filter_upwards [eventually_ge_atTop (N+1)] with n hn
  have hq : n ≤ q F c n := Nat.le_self_pow (by omega : degree F c ≠ 0) _
  have r := hN (n^degree F c) ((show N ≤ n by omega).trans hq)
  rw [G_eq _ ha,H_eq F _ ha] at r
  exact r.trans_le (price_mono _ _ (by omega) hq)

theorem probe_bounds (no : ¬ Wins F c) (a : Probe) : ∀ᶠ n in atTop, ∀ h : Good F c n,
    let T := stage F c n h
    T.width * T.k * risk T.d (T.pool (T.src a)) ≤ T.γ/16 ∧
    T.width * T.k * risk T.e (T.pool (T.dst a)) ≤ T.γ/16 := by
  filter_upwards [quiet F c no (inner_fast F c a) (play_fast F),
    quiet_image F c no (H := recycle F c a) (outer_fast F c a) (recycle_fast F c a)] with n i j h
  have hn : 0 < n := by have := h.2.1; omega
  have b := budget c (degree F c) hn
  have pos : 0 ≤ (4*n:ℚ)*tapes c n := by positivity
  exact ⟨(mul_le_mul_of_nonneg_left i.le pos).trans b,
    (mul_le_mul_of_nonneg_left ((outer_bound F c h a).trans j.le) pos).trans b⟩

def rootMean (n : ℕ) := value (responses F c n [])

theorem quiet_root (no : ¬ Wins F c) : ∀ᶠ n in atTop,
    Good F c n ∧ rootMean F c n < γ c (degree F c) n := by
  have l := leaves_fast F c
  filter_upwards [eventually_good F c,probe_bounds F c no .same,probe_bounds F c no .left,
    probe_bounds F c no .right,probe_bounds F c no .look,quiet F c no l.1 l.2]
    with n h u v w t r
  refine ⟨h,(stage F c n h).root ?_⟩
  have all (a : Probe) := by
    exact (show ∀ z : Probe, let T := stage F c n h
      T.width * T.k * risk T.d (T.pool (T.src z)) ≤ T.γ/16 ∧
      T.width * T.k * risk T.e (T.pool (T.dst z)) ≤ T.γ/16 from by
        intro z; cases z; exact u h; exact v h; exact w h; exact t h) a
  exact ⟨fun z => (all z).1,fun z => (all z).2,r.trans (tol_small _ _ (by have := h.2.1; omega))⟩

/-- A seed is a fixed finite word built into the code of the finder. Each step
privately generates an independent root, with the preceding pair as its witness. -/
def roots (n : ℕ) := (coinLaw (Rows F c n)).map (paper F c [])

def step : Kernel Pair (At Pair (degree F c)) := fun n z =>
  (roots F c n).map fun x => (x,(image F c).pack n z)

variable {b : ℕ} (seed : Pair b)

def chain (n : ℕ) : Rival C (q F c n) := fun y =>
  (onOrbit (image F c).ha seed (step F c) n).map fun z => attempt y (z.map ((image F c).pack n))

theorem roots_fast : Fast C (constK (X := At Word (degree F c)) (roots F c)) := by
  obtain ⟨_,h⟩ := paper_fast F c
  exact ⟨_,(Runs.wire .emptyHeader).serial h⟩

theorem chain_fast (hb : 2 ≤ b) : Fast C (X := At Word (degree F c)) (Y := At (Opt Word) (degree F c))
    (fun n => bare (chain F c seed n)) := by
  obtain ⟨_,h⟩ := roots_fast F c
  have t : Fast C (step F c) := ⟨_,(Runs.forget.serial h).parallel (Runs.wire (image F c).packing)⟩
  obtain ⟨_,ht⟩ := t
  have r := (Runs.iterate (image F c).ha hb seed ht).mapSome (image F c).packing
  exact ⟨_,(Runs.forget.serial r).checkAt (Poly.size.pow _)⟩

theorem mean_root {n : ℕ} : (roots F c n).avg F.rate = rootMean F c n := by
  apply (coinLaw (Rows F c n)).congr; intro r
  exact (source_value F c [] (by simp) r).symm

abbrev level (b : ℕ) := orbit (q F c) b

def viable (i : ℕ) := chance (traceLaw seed (step F c) i) (C.V _)

theorem step_mean {n : ℕ} (hs : (image F c).start ≤ n) (z : Pair n) :
    chance (step F c n z) (C.V _) = ind (C.V n z) * (1 - F.rate z.1)^tapes c n := by
  rw [← F.missProb, chance,chance,← Law.scale]
  apply (coinLaw (Rows F c n)).congr; intro r
  change ind (C.V _ (paper F c [] r,(image F c).pack n z)) = _
  have eq : C.V _ (paper F c [] r,(image F c).pack n z) = (C.V n z && misses F z.1 r) := by
    apply Bool.eq_iff_iff.mpr
    unfold paper
    rw [(image F c).semantics n hs [] (by simp) r, (image F c).roundtrip n hs]
    simp [body,fits]
  rw [eq,ind_and]

theorem step_lower {n : ℕ} (hs : (image F c).start ≤ n) (z : Pair n) :
    ind (C.V n z) - tapes c n * F.rate z.1 ≤ chance (step F c n z) (C.V _) := by
  rw [step_mean F c hs]
  cases C.V n z with
  | true => simpa [ind] using survive (s := F.rate z.1) (chance1 _ _) (tapes c n)
  | false =>
    have pos : 0 ≤ F.rate z.1 := chance0 _ _
    simp [ind,mul_nonneg (Nat.cast_nonneg (α := ℚ) (tapes c n)) pos]

theorem level_ge (hb : 2 ≤ b) (i : ℕ) : b + i ≤ level F c b i := by
  induction i with
  | zero => simp [level,orbit]
  | succ i ih =>
    have h := grow (image F c).ha (show 2 ≤ level F c b i by omega)
    change _ ≤ q F c (level F c b i)
    exact le_trans (by omega : b+(i+1) ≤ 2*level F c b i) h

theorem telescope {n : ℕ} (hn : 2 ≤ n) :
    (tapes c (q F c n):ℚ) * γ c (degree F c) n + 1/(q F c n:ℚ) ≤ 1/(n:ℚ) := by
  have h : 2*(n:ℚ) ≤ (q F c n:ℚ) := by exact_mod_cast grow (image F c).ha hn
  have hn' : 0 < n := by omega
  have ht := tapes_pos c (show 0 < q F c n by unfold q; positivity)
  apply le_trans (add_le_add_right (one_div_le_one_div_of_le (by positivity) h) _)
  change (tapes c (q F c n):ℚ) * (1/(2*n*(tapes c (q F c n):ℚ))) + _ ≤ _
  field_simp; norm_num

theorem bootstrap (hb : 8 ≤ b) (valid : C.V b seed)
    (bad : tapes c b * F.rate seed.1 ≤ 1/100)
    (small : ∀ n, b ≤ n → Good F c n ∧ rootMean F c n < γ c (degree F c) n) (i : ℕ) :
    3/4 + 1/(level F c b i:ℚ) ≤ viable F c seed (i+1) := by
  induction i with
  | zero =>
    have h := step_lower F c (small b le_rfl).1.1 seed
    rw [valid,show ind true = 1 from rfl] at h
    have h8 : (8:ℚ) ≤ b := by exact_mod_cast hb
    change 3/4 + 1/(b:ℚ) ≤ chance (step F c b seed) (C.V _)
    linarith only [bad,h,one_div_le_one_div_of_le (by norm_num) h8]
  | succ i ih =>
    let n := level F c b i
    let m := q F c n
    have ng : b+i ≤ n := level_ge F c (by omega) i
    have mg : b+(i+1) ≤ m := level_ge F c (by omega) (i+1)
    let D : Law (Pair m) := traceLaw seed (step F c) (i+1)
    have eq : D.avg (fun z => F.rate z.1) = rootMean F c n := by
      change (traceLaw seed (step F c) i).avg (fun _ => (roots F c n).avg F.rate) = _
      rw [Law.const,mean_root]
    have gain := D.mono (step_lower F c (small m (by omega)).1.1)
    rw [Law.sub,Law.scale,eq] at gain
    change viable F c seed (i+1) - (tapes c m:ℚ) * rootMean F c n ≤ viable F c seed (i+1+1) at gain
    have loss := mul_le_mul_of_nonneg_left (small n (by omega)).2.le (Nat.cast_nonneg (α := ℚ) (tapes c m))
    change 3/4 + 1/(m:ℚ) ≤ _
    change 3/4 + 1/(n:ℚ) ≤ _ at ih
    have tel : (tapes c m:ℚ)*γ c (degree F c) n + 1/(m:ℚ) ≤ 1/(n:ℚ) := telescope F c (by omega)
    linarith only [gain,ih,loss,tel]

theorem chain_mean (hb : 2 ≤ b) (i : ℕ) :
    (profile F (roots F c (level F c b i)) (chain F c seed _)).avg Score.h = viable F c seed (i+1) := by
  let n := level F c b i
  let R := roots F c n
  change R.avg (fun y => success (chain F c seed n y)) = _
  unfold chain n level q
  rw [onOrbit_eq (image F c).ha hb seed (step F c) i]
  change R.avg (fun y => (traceLaw seed (step F c) i).avg
    (fun z => ind (verified (C := C) y ((image F c).pack n z)).isSome)) = _
  rw [R.swap]; simp only [verified_some]; rfl

/-- Public dichotomy. The first alternative is written without division, so
there is no special convention at length zero. -/
theorem public_dichotomy : Easy F c ∨ Wins F c := by
  by_cases win : Wins F c
  · exact Or.inr win
  left
  obtain ⟨N,hN⟩ := eventually_atTop.mp (quiet_root F c win)
  refine ⟨N+8,fun b hb x hx => ?_⟩
  by_contra! bad
  obtain ⟨w,hw⟩ := hx
  let z : Pair b := (x,w)
  have h2 : 2 ≤ b := by omega
  have small := fun n (hn : b ≤ n) => hN n (by omega)
  obtain ⟨i,hi⟩ := eventually_atTop.mp (quiet_image F c win (H := chain F c z)
    (roots_fast F c) (chain_fast F c z h2))
  let n := level F c b i
  have ng : b+i ≤ n := level_ge F c h2 i
  have u := hi n (by omega)
  have h : 3/4 ≤ (profile F (roots F c n) (chain F c z n)).avg Score.h := by
    rw [chain_mean F c z h2 i]
    exact (le_add_of_nonneg_right (by positivity)).trans (bootstrap F c z (by omega) hw bad small i)
  have s : (profile F (roots F c n) (chain F c z n)).avg Score.s ≤ cap c (q F c n)/4 := by
    change (roots F c n).avg F.rate ≤ _
    rw [mean_root]
    exact (small n (by omega)).2.le.trans (γ_small _ _ (by omega))
  have hn : 0 < n := by omega
  have high := Menu.many_exposed (Menu.cap_pos c (q F c n) (Nat.pow_pos hn)) h s
  linarith only [high,u,tol_small c (degree F c) hn]

/-- Uniform CircuitSAT, independent public coins and verified answers. Clocks
are explicit polynomial bounds on the worst-case number of uniform block calls. -/
theorem independentFinder (separation : NP ≠ RP) (F : Solver .padded)
    (c : ℕ) (_hc : 1 ≤ c) :
    ∃ (G : Sampler) (B : Finder .padded) (g b : Cost), Poly g ∧ Poly b ∧
      Runs .padded (constK (X := Word) G) g ∧
      Runs .padded (X := Word) (Y := Opt Word) (fun n => bare (B n)) b ∧
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 - 1/(n:ℚ)^c ≤ Joint F G B n := by
  rcases public_dichotomy F c with e | ⟨G,B,⟨g,hg⟩,⟨b,hb⟩,win⟩
  · exact (separation (collapse F e)).elim
  · exact ⟨G,B,g,b,hg.polynomial,hb.polynomial,hg,hb,win⟩

#print axioms public_dichotomy
#print axioms independentFinder
end Public
