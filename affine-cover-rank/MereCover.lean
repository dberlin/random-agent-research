import FlatGluing
import FlatSlicing
import Peeling

/-! Theorem 5‴: intrinsic sparsity on any covering family of affine flats. -/
namespace AffineCoverRank.Flats
open Finset Real
noncomputable section
variable {n w : ℕ} {M : ℝ}

private lemma retained_bound (f : Cube n → ℝ) (W : Cube n → Space n)
    (width : ∀ i, dim (W i) ≤ w) (sparse : ∀ i, (localSp f (W i) i : ℝ) ≤ M)
    (hm : 1 ≤ M) {T : ℝ} (ht : 24*logb 2 (3*M) + 48*w < T) :
    ∃ c : ℕ, (c : ℝ) ≤ T*w+1/2 ∧ (sp f : ℝ) ≤ 4^c * (2*M) := by
  classical
  have hp : 0 < T := by
    linarith [logb_nonneg (by norm_num : (1:ℝ)<2) (show 1 ≤ 3*M by linarith),
      Nat.cast_nonneg (α := ℝ) w]
  let ok (H : Space n) (s : Finset (Cube n)) := ∃ b, (∀ x, x ∈ s ↔ x+b ∈ perp H) ∧
    sp f ≤ 4^dim H * localSp f H b
  have init : ok ⊥ univ := by
    refine ⟨0,fun x => by simp [perp_bot],?_⟩
    simpa [show dim (⊥ : Space n) = 0 by simp [dim]] using local_bottom f 0
  have ne (H s) (ho : ok H s) : s.Nonempty := by
    obtain ⟨b,hb,_⟩ := ho
    exact ⟨b,(hb _).mpr (by simp [add_self_cube])⟩
  have down (H s) (ho : ok H s) (J) (hj : H ≤ J) : ∃ u ⊆ s, ok J u := by
    obtain ⟨b,hb,he⟩ := ho
    obtain ⟨c,hc,hl⟩ := subslice f b hj
    refine ⟨univ.filter fun x => x+c ∈ perp J,?_,c,fun x => by simp,he.trans hl⟩
    exact fun x hx => (hb _).mpr (plus_mem (perp_anti hj (mem_filter.mp hx).2) hc)
  obtain ⟨H,s,⟨b,hb,he⟩,hd,law⟩ := select W width T hp ok init ne down
  refine ⟨dim H,hd,?_⟩
  have he' : (sp f : ℝ) ≤ (4:ℝ)^dim H * localSp f H b := by exact_mod_cast he
  refine he'.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  let A := inc (perp H)
  have single (i : Cube (dim (perp H))) := local_pullback f A b (W (A i+b)) i
  rcases law with h|⟨p,hn,hmass,cap⟩
  · have e : localSp f H b ≤ localSp f (W b) b := by
      let a := (hasRep f (W b) b).some
      exact (local_le (fun x hx => (a.agree _ (perp_anti (show W b ≤ H by rw [h];exact le_top) hx)).symm)).trans a.count.le
    exact (Nat.cast_le.mpr e).trans ((sparse b).trans (by linarith))
  let U (i : s) := (W i).map (tr A)
  have hsp : Spread U T p := spread_transfer (fun i : s => W i) H (tr A)
    (tr_surj _ (inc_inj _)) (perp_perp H) T hp p hn hmass cap
  have ex (i : s) : ∃ x, A x + b = i := by
    have hi := (hb _).mp i.property
    rw [← inc_range (perp H)] at hi
    obtain ⟨x,hx⟩ := hi
    exact ⟨x,by rw [show A x = i.val+b from hx,add_assoc,add_self_cube,add_zero]⟩
  choose t ht' using ex
  have wd (x : Cube n) : dim ((W x).map (tr A)) ≤ w :=
    (Submodule.finrank_map_le _ _).trans (width x)
  apply spread_gluing hsp (fun i => wd i) (fun x => f (A x + b)) (b := t) _ _ hm ht
  · intro i
    have e := single (t i)
    rw [ht' i] at e
    exact (Nat.cast_le.mpr e).trans (sparse i)
  · intro x
    exact ⟨_,wd (A x+b),(Nat.cast_le.mpr (single x)).trans (sparse _)⟩

/-- Pointwise version. No law or bound on the size of the covering family occurs
in the hypotheses. `W` is the normal space of the flat through `x`. -/
theorem mere_cover (f : Cube n → ℝ) (hf : f ≠ 0) (hw : 1 ≤ w) (hm : 1 ≤ M)
    (cover : ∀ x, ∃ W : Space n, dim W ≤ w ∧ (localSp f W x : ℝ) ≤ M) :
    logb 2 (sp f) ≤ 1 + logb 2 M + 2*w*(24*logb 2 (3*M) + 48*w + 1) := by
  choose W width sparse using cover
  let T := 24*logb 2 (3*M) + 48*w + 1/2
  obtain ⟨c,hc,e⟩ := retained_bound f W width sparse hm (T := T) (by unfold T; linarith)
  have hs : 0 < (sp f : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun he => hf (zero_of_sp he))
  have hp : 0 < M := by linarith
  refine (logb_le_logb_of_le (by norm_num) hs e).trans ?_
  rw [logb_mul (by positivity) (by positivity),logb_pow,logb_mul (by norm_num) hp.ne',
    show (4:ℝ) = 2^2 by norm_num,logb_pow,logb_self_eq_one (by norm_num)]
  push_cast
  have hw' : 1 ≤ (w:ℝ) := by exact_mod_cast hw
  unfold T at hc
  linarith only [hw',hc]

/-- **Theorem 5‴** in primal coordinates. The pieces can overlap, repeat, and
have unrelated directions. The Walsh counts are those on the pieces themselves. -/
theorem affine_cover {ι : Type*} (f : Cube n → ℝ) (hf : f ≠ 0)
    (D : ι → Space n) (a : ι → Cube n) (hw : 1 ≤ w) (hm : 1 ≤ M)
    (width : ∀ i, n - dim (D i) ≤ w) (cover : ∀ x, ∃ i, x + a i ∈ D i)
    (sparse : ∀ i, (sp (fun t => f (inc (D i) t + a i)) : ℝ) ≤ M) :
    logb 2 (sp f) ≤ 1 + logb 2 M + 2*w*(24*logb 2 (3*M) + 48*w + 1) := by
  apply mere_cover f hf hw hm
  intro x
  obtain ⟨i,hi⟩ := cover x
  obtain ⟨g,hg,he⟩ := extend f (inc (D i)) (inc_inj _) (a i)
  rw [inc_range] at he
  refine ⟨perp (D i),by have := dim_perp (D i); have := width i; omega,?_⟩
  refine (Nat.cast_le.mpr (le_trans (local_le (g := g) ?_) hg)).trans (sparse i)
  intro y hy
  rw [perp_perp] at hy
  exact (he _ (plus_mem hy hi)).symm

/-- Arbitrary accepting answer sets, allowing dependent or constant parity bits. -/
theorem parity_cover {ι : Type*} (f : Cube n → ℝ) (hf : f ≠ 0)
    (V : ι → Cube n → ℝ) (hw : 1 ≤ w) (hm : 1 ≤ M)
    (width : ∀ i, Peeling.HasWidth w (V i)) (cover : ∀ x, ∃ i, V i x = 1)
    (sparse : ∀ i, (sp (f * V i) : ℝ) ≤ M) :
    logb 2 (sp f) ≤ 1 + logb 2 M + 2*w*(24*logb 2 (3*M) + 48*w + 1) := by
  apply mere_cover f hf hw hm
  intro x
  obtain ⟨i,hi⟩ := cover x
  obtain ⟨a,b,φ,hφ⟩ := width i
  let W := Submodule.span (ZMod 2) (Set.range a)
  have wd : dim W ≤ w := by
    simpa [W,dim,Set.finrank] using (finrank_range_le_card (R := ZMod 2) a)
  refine ⟨W,wd, (Nat.cast_le.mpr (local_le (g := f*V i) ?_)).trans (sparse i)⟩
  intro y hy
  have e : (fun j => dot (a j) y + b j) = fun j => dot (a j) x + b j := by
    funext j
    have h := mem_perp.mp hy (a j) (Submodule.subset_span (Set.mem_range_self j))
    rw [dot_comm,dot_add_right] at h
    have eq : ∀ r s : ZMod 2, r+s = 0 → r = s := by decide
    rw [eq _ _ h]
  rw [Pi.mul_apply,hφ,e,← hφ,hi,mul_one]

end
end AffineCoverRank.Flats
