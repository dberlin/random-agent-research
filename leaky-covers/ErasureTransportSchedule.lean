module

public import ErasureTransportTree

@[expose] public section
namespace LeakyCovers.ErasureTransport
open BinaryRadix BinaryVisitCost VisitStorage IncrementCost RowRouter ErasureSource
open ErasureAddress BinaryRemainder GrowingVisit ErasureActivation

variable {A W d k L Q G extra n f g N : ℕ} {hq : Q ≤ 2^d}

/-- The search supplies the modulus tail; the prepared words feed the traversal.
The final data addition uses the two running banks, not the semantic output. -/
def executeTape (A W d k Q L : ℕ) : Option (Running × ℕ × (Option (List Bool) × ℕ)) :=
  let p := prepare A d k Q L
  let a := setup (edge (deliver W) true) d (clear W,true,0)
  match a.1 with
  | some (_ :: bs) =>
    let w := width d k L
    let t := walkTape A W d k Q L p.1 bs w [] (fun _ => word W 0, 0) 0 ([],0)
    let out := drainFlat W w (2^w+1) (t.1.1 .kept) t.2.2.1 [] t.2.2.2
    let u := a.2.1
    let r := ripple (u.1.1 .data) (t.1.1 .data) false
    some (((fun j => if j = Reg.data then r.1 else t.1.1 j),
      t.1.2 + u.1.2.cost + u.2 + r.2.2), t.2.1 + a.2.2.2 + p.2, out)
  | _ => none

/-- Only the specification groups the flat bits into paths and decodes them.
`x` is additional to all of `G`, including the old materialization allowance. -/
def Transported (hq : Q ≤ 2^d) (k L A W extra n f g x : ℕ) : Prop :=
  ∃ (o : Output k L) (us : List (List Bool)),
    execute hq k L W = some o ∧ executeLive A W d k Q L = some (o,f+g) ∧
    o.2.2 = bill W d extra n ∧ (∀ u ∈ us, u.length = width d k L) ∧
    us.map (decode d k L) = o.1 ∧ o.1.length < 2^W ∧
    x = o.1.length * (9*W + 4*width d k L) + 3*W ∧
    executeTape A W d k Q L = some (o.2, f+g, some us.flatten, x)

theorem activated_transport (r : Room A d k Q L) (size : d ≤ A)
    (small : (findBits d).2 < 2^W) (sched : Scheduled hq k L W G extra n N)
    (act : Activated hq k L A W G extra n f g) :
    ∃ x, Transported hq k L A W extra n f g x := by
  obtain ⟨J, _, _, _, card, m, sites, _, s, b, stored, _, _, _, fits, run, _⟩ := sched
  obtain ⟨o, old, _, live, price, _⟩ := act
  rw [run, Option.some.injEq] at old
  subst o
  obtain ⟨us, lens, dec, tape⟩ := deliverTape_spec (hq := hq) r size stored
  let x := s.1.length * (9*W + 4*width d k L) + 3*W
  refine ⟨x, _, us, run, live, price, lens, dec, ?_, ?_, ?_⟩
  · simpa only [List.length_reverse] using (show s.1.length < 2^W from fits .kept)
  · simp only [List.length_reverse, x]
  have hist := source_tree stored 0
  have start : encode W (stateBank (([],0) : State k L) ⟨0,0,0,0,0⟩ Reads.zero 0) =
      fun _ => word W 0 := by funext j; cases j <;> rfl
  rw [start, show balance W 0 ⟨0,0,0,0,0⟩ Reads.zero = 0 from rfl, Nat.zero_add,
    Nat.zero_add] at hist
  have fold := tree_live r size (hq := hq) stored ([], fun _ => word W 0, 0)
  rw [show charge A k 0 ⟨0,0,0,0,0⟩ Reads.zero = 0 from rfl] at fold
  have eq : executeTape A W d k Q L = (executeLive A W d k Q L).map
      (fun z => (z.1.2, z.2, some us.flatten, x)) := by
    simp only [executeTape, executeLive, prepare_spec r, setup_live small, source_setup, m.found,
      fold, Option.map_some]
    unfold nodes
    have bankEq := congrArg Prod.fst tape
    have clocks := congrArg Prod.snd tape
    simp only [deliverTape] at bankEq clocks
    have drain := congrArg Prod.snd clocks
    have ticks := congrArg Prod.fst clocks
    dsimp only at drain ticks hist
    rw [drain, ticks, bankEq, hist]
  rw [eq, live]
  rfl

theorem scheduled_transport (r : Room A d k Q L) (size : d ≤ A)
    (small : (findBits d).2 < 2^W) (sched : Scheduled hq k L W G extra n N)
    (addr : Addressed hq k L A W G extra n f) :
    ∃ g x, Activated hq k L A W G extra n f g ∧ Transported hq k L A W extra n f g x := by
  obtain ⟨g, act⟩ := scheduled_activation r size small sched addr
  obtain ⟨x, sent⟩ := activated_transport r size small sched act
  exact ⟨g, x, act, sent⟩

open Filter GrowingErosion

theorem eventual_transport (C : ℕ) {a : ℝ} (ap : 0 ≤ a) (al : a < 1/2) :
    ∀ᶠ l : ℕ in atTop, ∃ (hq : q l ≤ 2^(l-1)) (G extra n f g x : ℕ),
      let d := l-1
      let w := width d (h l) (steps C a l)
      let W := w + 6*l + 1
      let cost := G + bill W d extra n + f + g + x
      Accounted hq (h l) (steps C a l) G ∧
      Routed hq (h l) (steps C a l) W G extra n ∧
      Scheduled hq (h l) (steps C a l) W G extra n (2^l) ∧
      Addressed hq (h l) (steps C a l) l W G extra n f ∧
      Activated hq (h l) (steps C a l) l W G extra n f g ∧
      Transported hq (h l) (steps C a l) l W extra n f g x ∧
      cost ≤ 2^(w+12*l+1) ∧ cost ≤ 2^(removed C a l / 8) ∧
      ∀ N : ℕ, 2^l ≤ N → cost^2 * 2^(N - removed C a l + 1) ≤ 2^(N - target C a l / 4) := by
  filter_upwards [eventual_activation C ap al, eventual_conditions C ap al, eventually_ge_atTop 10,
    overhead 16, (stages_grow C ap al).eventually (eventually_ge_atTop 13)]
    with l prev ok large cheap enough
  obtain ⟨hq, G, extra, n, f, g, acc, routed, sched, addr, act, r, bound, _⟩ := prev
  let w := width (l-1) (h l) (steps C a l)
  let W := w + 6*l + 1
  have small : (findBits (l-1)).2 < 2^W := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, sm, _⟩ := routed
    exact sm
  obtain ⟨x, sent⟩ := activated_transport r (Nat.sub_le ..) small sched act
  have transfer : x ≤ 2^(w+12*l) := by
    obtain ⟨o, _, _, _, _, _, _, fit, exactFee, _⟩ := sent
    have room : w < 2^l := r.width
    have lin : l < 2^l := Nat.lt_two_pow_self
    change o.1.length < 2^W at fit
    have factor : 9*W + 4*w + 3*W ≤ 2^(l+7) := by
      rw [pow_add, show (2:ℕ)^7 = 128 by decide]
      unfold W; omega
    rw [exactFee]
    calc
      _ ≤ 2^W * (9*W + 4*w + 3*W) := by
        rw [Nat.mul_add (2^W)]
        exact Nat.add_le_add (Nat.mul_le_mul_right _ fit.le)
          (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
      _ ≤ 2^W * 2^(l+7) := Nat.mul_le_mul_left _ factor
      _ ≤ _ := by rw [← pow_add]; apply Nat.pow_le_pow_right (by decide); unfold W; omega
  have combined : G + bill W (l-1) extra n + f + g + x ≤ 2^(w+12*l+1) := by
    rw [pow_succ, Nat.mul_two]
    exact Nat.add_le_add bound transfer
  have cheap' : 8*(2*l)*(h l+1) ≤ q l := by rw [← Nat.mul_assoc]; exact cheap
  have scale : 8*(2*l*((h l+1)*steps C a l)) ≤ removed C a l := by
    simpa only [removed, Nat.mul_assoc] using Nat.mul_le_mul_right (steps C a l) cheap'
  have slack : w + 12*l + 1 ≤ 2*l*((h l+1)*steps C a l) := by
    have thirteen : 13 ≤ (h l+1)*steps C a l := enough.trans (Nat.le_mul_of_pos_left _ (by omega))
    have h₁ := Nat.mul_le_mul_left l thirteen
    have h₂ := Nat.mul_le_mul_right ((h l+1)*steps C a l) (Nat.sub_le l 1)
    unfold w width
    rw [Nat.mul_assoc (l-1), Nat.mul_assoc 2, Nat.two_mul]
    omega
  refine ⟨hq, G, extra, n, f, g, x, acc, routed, sched, addr, act, sent, combined,
    combined.trans (Nat.pow_le_pow_right (by decide) (by omega)), ?_⟩
  intro N hn
  have saving : 2*(2*l*((h l+1)*steps C a l)) + target C a l / 4 + 1 ≤ removed C a l :=
    IteratedErosion.schedule_gap ok.positive ok.scale ok.large cheap'
  have space : removed C a l + M l ≤ 2^l :=
    Nat.add_le_add_right (IteratedErosion.rounded_size (s := target C a l) ok.positive).1 _
      |>.trans ok.space
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left combined 2)).trans
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

#print axioms executeTape
#print axioms activated_transport
#print axioms scheduled_transport
#print axioms eventual_transport
end LeakyCovers.ErasureTransport
