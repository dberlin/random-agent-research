module

public import Parameters

@[expose] public section

namespace GeodesicConsensus
open Finset
open scoped Classical
noncomputable section
variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
  {owner : J → Option I} {orig : Word I → Word J} {f : Word J → Bool}
  {K T : ℕ} {c : ℝ}

lemma majority_colour (g : Word I → Bool) : ∃ d, 1/2 ≤ density {x | g x = d} := by
  by_cases yes : 1/2 ≤ density {x | g x = true}
  · exact ⟨true,yes⟩
  have e : {x | g x = false} = {x | g x = true}ᶜ := by ext x; simp
  exact ⟨false,by rw [e,density_compl]; linarith⟩

/-- A single chart suffices whenever a mark of the opposite colour forces
agreement with its label despite any permitted set of sign exceptions. -/
theorem Chart.low_tail (base : Chart owner univ orig) (hc : c ∈ Set.Ioc (0:ℝ) 1)
    (small : bill K c ≤ (2:ℝ)^(-142:ℤ)*T)
    (defeat : ∀ d : Bool, ∃ mark : Word J, ∀ (P : Finset I) (a : Word I), 4*P.card ≤ T →
      f (fun j => if j ∈ bits owner Pᶜ then mark j else orig a j) ≠ d) :
    density {x | W f (orig x) ≤ K} < c := by
  by_contra! mass
  obtain ⟨u,w⟩ := window_exists (weightPrice_ge K hc)
  have src : Source owner orig f {x | W f (orig x) ≤ K} K u c :=
    ⟨base,fun _ e => e,hc,mass,w.fits hc⟩
  obtain ⟨d,live⟩ := majority_colour (fun x => f (orig x))
  obtain ⟨mark,bad⟩ := defeat d
  obtain ⟨P,a,hp,eq⟩ := src.prescribe (d := d) mark ((floorMass_half u).trans live) (w.enough hc)
  apply bad P a _ eq
  have count : (P.card:ℝ) ≤ 2^139*bill K c := (Nat.cast_le.mpr hp).trans w.cost
  have realBound : 4*(P.card:ℝ) ≤ T := by
    norm_num at small
    linarith [show (0:ℝ) ≤ T by positivity]
  exact_mod_cast realBound

/-- Hamming distance to the constant word. -/
def dissent (x : Word J) (b : Bool) := (univ.filter fun j => x j ≠ b).card

def Consensus (f : Word J → Bool) (T : ℕ) := ∀ x b, dissent x b ≤ T → f x = b

lemma singleton_chart (J : Type) [Fintype J] [DecidableEq J] :
    Chart (some : J → Option J) univ (fun x => x) := by
  constructor
  · intro i _ j e x y; exact (Option.some.inj e) ▸ Iff.rfl
  · intro j hj; exact False.elim (hj (mem_filter.mpr ⟨mem_univ _,j,mem_univ _,rfl⟩))

/-- Strict tail on all starts, with no concentration loss for extreme weights. -/
theorem Consensus.fair_tail (h : Consensus f T) (hc : c ∈ Set.Ioc (0:ℝ) 1)
    (small : bill K c ≤ (2:ℝ)^(-142:ℤ)*T) : density {x | W f x ≤ K} < c := by
  apply (singleton_chart J).low_tail hc small
  intro d
  refine ⟨fun _ => !d,?_⟩
  intro P a hp
  let z := fun j => if j ∈ bits some Pᶜ then !d else a j
  have le : dissent z (!d) ≤ P.card := by
    apply card_le_card
    intro j hj
    by_contra out
    have pin : j ∈ bits some Pᶜ := (Slice.owned rfl _).mpr (mem_compl.mpr out)
    exact (mem_filter.mp hj).2 (ite_eq_left pin)
  change f z ≠ d
  rw [h z (!d) (by omega)]
  cases d <;> decide

end
end GeodesicConsensus
