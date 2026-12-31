module

public import CertifiedRawRange
public import CertifiedAutoStore
import ExecutionArithmetic

@[expose] public section
namespace ThresholdCounting.Certified.Raw
open Counted Finset ProductPanel Automatic
variable {I K : Type} {A : I → Type} {J : K → Type} {d : ℕ}
    [DecidableEq I] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, Fintype (J i)]
    (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (io : Order I) (ko : Order K)
    (js : ∀ i, Order (J i)) (f : ∀ i, J i → RationalTable A d) (a : K → ℚ)

/-- Stop the ordinary comparison setup at the final integer addition.
Only the downstream cached pass will convert scores to bit widths. -/
def pair (i : K) : Counted (ℕ × ℕ) := do
  let ps ← cmapM (fun j => ctableSetup io.items.length letters io (f i j)) (js i).items
  tick (3 * (js i).items.length)
  let P ← cprodM (fun p => pure p.1) ps
  let D ← nmulc (a i).den P
  let q ← ndivc D (a i).den
  let t ← nmulc (a i).num.natAbs q
  let S ← csumN (fun p => do
    let r ← ndivc D p.1
    nmulc p.2 r) ps
  let U ← naddc t S
  pure (D,U)

lemma pair_val (i : K) : (pair letters io js f a i).val =
    (commonDen (frac f a) i,ranges f a (commonDen (frac f a)) i) := by
  let ps := (js i).items.map fun j => ((f i j).den,(f i j).fraction.cap)
  have prod : (ps.map fun x => x.1).prod = ∏ j, (f i j).den := by
    simp only [ps,List.map_map,Function.comp_def]
    exact (js i).prod_eq _
  have sum (C : ℕ) : (ps.map fun x => x.2*(C/x.1)).sum =
      ∑ j, (f i j).fraction.cap*(C/(f i j).den) := by
    simp only [ps,List.map_map,Function.comp_def]
    exact (js i).sum_eq' _
  have rows : (cmapM (fun j => ctableSetup io.items.length letters io (f i j)) (js i).items).val = ps := by
    simp only [cmapM_val,ctableSetup_val,ps]
  rw [exact_range,scoreBound_frac]
  simp only [pair,bind_val,rows,cprodM_val,pure_val,nmulc_val,ndivc_val,csumN_val,
    naddc_val,prod,sum,← commonDen_frac]

omit [∀ i, Fintype (J i)] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] in
lemma pair_cost (i : K) : (pair letters io js f a i).cost ≤
    (ccompSetup io.items.length letters io js f a i).cost := by
  simp only [pair,ccompSetup,bind_cost,pure_cost]
  repeat first | exact Nat.zero_le _ | apply Nat.add_le_add_left

/-- An ordered key scan recovers both arrays. The table maxima are
not recomputed at any prefix, including deterministic pins. -/
def setup : Counted (List (ℕ × ℕ)) := do
  tick ko.items.length
  cmapM (pair letters io js f a) ko.items

lemma setup_val [DecidableEq K] : scales ko (setup letters io ko js f a).val =
    fun i => (commonDen (frac f a) i,ranges f a (commonDen (frac f a)) i) := by
  simp only [setup,bind_val,cmapM_val,pair_val,scales_map]

variable [Fintype I] [Fintype K] (ε : ℚ)

theorem setup_cost : (setup letters io ko js f a).cost ≤ (tableInputSize w letters io ko js f a ε)^60 := by
  let L := tableInputSize w letters io ko js f a ε
  have big : 2 ≤ L := tis_two w letters io ko js f a ε
  have hV : tableBits f a ≤ L^2 := (tis_bits w letters io ko js f a ε).trans
    (by change 2*L ≤ L^2; nlinarith)
  have hi : io.items.length ≤ L := io.length.le.trans (tis_io w letters io ko js f a ε)
  have hk : ko.items.length ≤ L := tis_ko w letters io ko js f a ε
  have cap := (ExecutionArithmetic.tables big hi (le_refl L) hk (le_refl L)
    (Nat.zero_le _) hV (Nat.zero_le _)).2.2.1
  have price := cmapM_cost (pair letters io js f a) ko.items (fun i _ =>
    (pair_cost letters io js f a i).trans (ccompSetup_cost letters io js f a i
      (tis_letters w letters io ko js f a ε) (tis_js w letters io ko js f a ε i)))
  simp only [setup,bind_cost,tick_cost]
  refine le_trans ?_ cap
  rw [Nat.mul_add _ _ 1, Nat.mul_one] at price
  rw [Nat.mul_add _ _ 2, Nat.mul_two, Nat.add_left_comm _ ko.items.length ko.items.length]
  exact Nat.add_le_add_left price _

end ThresholdCounting.Certified.Raw
