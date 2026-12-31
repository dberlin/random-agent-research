module

public import CertifiedPrepared
public import CertifiedFamilyPrint
public import CertifiedFamilyGrowth

@[expose] public section
namespace ThresholdCounting.Certified.Cache
open ProductPanel Counted Records Families Finset

variable {F : Type} [DecidableEq F] {K : F → Type} [∀ i, DecidableEq (K i)]
    (ko : ∀ i, Order (K i)) (fo : Order F) (U : ∀ i, K i → ℕ)

/-- Store one measured width dictionary per family before any prefix
work. The fetch includes the family-index scan. -/
def prepareAll : Counted (∀ i, K i → ℕ) :=
  cfillD (Q:=fun i => K i → ℕ) (fun i => Panel.fetch fo.items.length
    (withWidths (ko i) (U i) fun b => pure b)) (fun _ _ => 0) fo.items

lemma prepareAll_val : (prepareAll ko fo U).val = fun i k => extraBits (U i k) := by
  rw [prepareAll,cfillD_val]
  funext i
  exact widths_eq (ko i) (U i)

lemma prepareAll_cost {Y : ℕ} (hy : 2 ≤ Y) (hk : ∀ i, (ko i).items.length ≤ Y)
    (hu : ∀ i k, extraBits (U i k)+1 ≤ Y) :
    (prepareAll ko fo U).cost ≤ (fo.items.length+1)^2 * Y^20 := by
  refine (cfillD_cost _ _ _ (c:=10*fo.items.length + Y^16) ?_).trans ?_
  · intro i
    simp only [Panel.fetch,withWidths,bind_cost,pure_cost,Nat.add_zero]
    exact Nat.add_le_add le_rfl (prepare_cost (ko i) (U i) hy (hk i) (hu i))
  have hp : 1 ≤ fo.items.length+1 := Nat.succ_pos _
  have : Fact (2 ≤ Y) := ⟨hy⟩
  have : Fact (1 ≤ fo.items.length+1) := ⟨hp⟩
  have : Pw Y (fo.items.length+1) Y 1 0 := ⟨by simp⟩
  have : Pw Y (fo.items.length+1) fo.items.length 0 1 := ⟨by simp⟩
  rw [mul_comm ((fo.items.length+1)^2)]
  exact Pw.bound Y (fo.items.length+1) _ hy hp (by decide) (by decide)

private lemma combine {Y H a r s : ℕ} (hy : 2 ≤ Y) (ha : 20 ≤ a)
    (setup : r ≤ (H+1)^2 * Y^20) (main : s ≤ (H+1)^60 * Y^a) :
    r+s ≤ (H+1)^60 * Y^(a+1) := by
  have le := setup.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.succ_pos H) (by decide : 2 ≤ 60))
    (Nat.pow_le_pow_right (by omega) ha))
  rw [pow_succ Y a,← mul_assoc]
  exact (Nat.add_le_add le main).trans ((mul_two _).symm.le.trans (Nat.mul_le_mul_left _ hy))

variable {I : Type} {A : I → Type} [DecidableEq I] [∀ i, DecidableEq (A i)]
    [Fintype I] [∀ i, Fintype (A i)] [Fintype F] [Nonempty F] [∀ i, Fintype (K i)]
    {J : ∀ i, K i → Type} [∀ i k, Fintype (J i k)] {d : ℕ} {ε : ℚ}
    (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (io : Order I)
    (js : ∀ i k, Order (J i k)) (f : ∀ i k, J i k → RationalTable A d)
    (a : ∀ i, K i → ℚ) (D : ∀ i, K i → ℕ) (he : 0 < ε)

/-- Only the input law changes under pinning. All conditional histograms
use their own cached width vector, even on a deterministic prefix. -/
def familyBody (b : ∀ i, K i → ℕ) : Counted (List Packet) :=
  let p := FamilySetup.prepare fo ko io ε
  let est := fun s x i => Panel.fetch fo.items.length (do
    let μ ← Panel.copy w letters io s x
    (program μ letters io (ko i) (js i) (f i) (a i) (D i) (U i)
      (FamilySetup.prepare_pos fo ko io he) (b i)).readout fun _ r =>
        MonoFamilies.cread (ko i) (p.val.po i) r.2)
  let eval := fun i y => Panel.fetch fo.items.length (Close45.cans letters io ko js f a i y)
  let ls := clist fo p.val.po w letters io est eval p.val.rate p.val.listLength
  let run : Counted (List (Word A)) := ⟨ls.val,p.cost+ls.cost⟩
  do
    let xs ← run
    cmapM (emitWord letters io) xs

def computedFamilies := do
  let b ← prepareAll ko fo U
  familyBody ko fo U w letters io js f a D he b

theorem prepared_families (hd : ∀ i, Clears (frac (f i) (a i)) (D i))
    (hu : ∀ i y k, (scores (cleared (frac (f i) (a i)) (D i)) y k).natAbs ≤ U i k)
    (hw : ∀ i b, 0 ≤ w i b) (total : ∀ i, ∑ b, w i b = 1) :
    let out := computedFamilies ko fo U w letters io js f a D he
    let Y := Panel.familySize w letters io ko js f a D U ε
    out.val = (publishFamilies w letters io ko js fo f a D U he).val ∧
      out.cost ≤ (Fintype.card F + 1)^60 * Y^(374410*2^d+2) := by
  intro out Y
  have le (i : F) : Panel.input w letters io (ko i) (js i) (f i) (a i) (D i) (U i) ε ≤ Y := by
    have t := le_sup (f:=fun j => Panel.input w letters io (ko j) (js j) (f j) (a j) (D j) (U j) ε)
      (mem_univ i)
    exact t.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have raw (i : F) : tableInputSize w letters io (ko i) (js i) (f i) (a i) ε ≤ Y := by
    have t := le i
    unfold Panel.input at t
    omega
  obtain ⟨i⟩ := ‹Nonempty F›
  have big := (tis_two w letters io (ko i) (js i) (f i) (a i) ε).trans (raw i)
  have h (j : F) (k : K j) : extraBits (U j k)+1 ≤ Y := by
    have t := le j
    have := certificate_le (D j) (U j) k
    unfold Panel.input at t
    omega
  have cost := prepareAll_cost ko fo U big (fun j =>
    (tis_ko w letters io (ko j) (js j) (f j) (a j) ε).trans (raw j)) h
  rw [fo.length] at cost
  obtain ⟨_,_,_,_,_,_,_,print⟩ := families_printed w letters io ko js fo f a D U he hd hu hw total
  simp only [out,computedFamilies,bind_val,bind_cost,prepareAll_val]
  exact ⟨rfl,combine big (by have := Nat.one_le_two_pow (n:=d); omega) cost print⟩

/-- Polynomial and bounded score regimes, including both measured
preparation and printing. Only per-family width products are used. -/
theorem prepared_family_growth {e : ℕ}
    (hd : ∀ i, Clears (frac (f i) (a i)) (D i))
    (hu : ∀ i y k, (scores (cleared (frac (f i) (a i)) (D i)) y k).natAbs ≤ U i k)
    (hw : ∀ i b, 0 ≤ w i b) (total : ∀ i, ∑ b, w i b = 1)
    (growth : ∀ i, WidthGrowth (U i)
      (Panel.input w letters io (ko i) (js i) (f i) (a i) (D i) (U i) ε) e) :
    let L := Panel.largest w letters io ko js f a D U ε
    (computedFamilies ko fo U w letters io js f a D he).cost ≤
      (Fintype.card F+1)^60 * (L + ⌈1/ε⌉₊)^((e+2)*(374410*2^d+2)) := by
  intro L
  have width := (Panel.growing_families w letters io ko js fo f a D U he hd hu hw total growth).1
  obtain ⟨i⟩ := ‹Nonempty F›
  have h : Panel.input w letters io (ko i) (js i) (f i) (a i) (D i) (U i) ε ≤ L :=
    le_sup (f:=fun j => Panel.input w letters io (ko j) (js j) (f j) (a j) (D j) (U j) ε)
      (mem_univ i)
  have big := (tis_two w letters io (ko i) (js i) (f i) (a i) ε).trans
    (show tableInputSize w letters io (ko i) (js i) (f i) (a i) ε ≤ L by
      unfold Panel.input at h
      omega)
  refine (prepared_families ko fo U w letters io js f a D he hd hu hw total).2.trans
    (Nat.mul_le_mul_left _ ?_)
  unfold Panel.familySize
  rw [Nat.add_right_comm _ (Panel.widest U)]
  exact growth_cost big width

end ThresholdCounting.Certified.Cache
