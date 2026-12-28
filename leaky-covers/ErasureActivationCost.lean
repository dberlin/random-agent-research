module

public import ErasureActivationTree

@[expose] public section
namespace LeakyCovers.ErasureActivation
open BinaryRadix BinaryVisitCost VisitStorage IncrementCost RowRouter ErasureSource
open ErasureAddress BinaryRemainder GrowingVisit

variable {A W d k L Q : ℕ} {hq : Q ≤ 2^d}

/-- `f` is the address charge already accounted for in `Addressed`.
`g` is exclusively the new charge. In particular, no conversion of the
bank words to naturals is used to drive `executeLive`. -/
def Activated (hq : Q ≤ 2^d) (k L A W G extra n f g : ℕ) : Prop :=
  ∃ o : Output k L, execute hq k L W = some o ∧ executeBits hq k L A W = some (o,f) ∧
    executeLive A W d k Q L = some (o,f+g) ∧ o.2.2 = bill W d extra n ∧
    g = initCost A d k Q L + 23*(n+(findBits d).2) + stepCost A *
      (value (o.2.1 .rows) + value (o.2.1 .evaluations) + value (o.2.1 .adds)) ∧
    g ≤ initCost A d k Q L + (23 + stepCost A)*(n+(findBits d).2) ∧ 1 ≤ G

theorem scheduled_activation {G extra n N f : ℕ} (r : Room A d k Q L) (size : d ≤ A)
    (small : (findBits d).2 < 2^W) (sched : Scheduled hq k L W G extra n N)
    (addr : Addressed hq k L A W G extra n f) :
    ∃ g, Activated hq k L A W G extra n f g := by
  obtain ⟨J, _, _, _, card, m, sites, _, s, b, stored, num, gen, _, fits, run, _⟩ := sched
  obtain ⟨o, old, bits, cost, address, _⟩ := addr
  rw [run, Option.some.injEq] at old
  subst o
  let a := (RowComparisons.generate sites (m.rank card) k L).2
  let p := bank (BinaryRadix.canonical hq k L).2 s.1.length (2^width d k L) a b
  have valid : a.Valid Q k := (RowComparisons.generate_spec sites (m.rank card) k L).2.2.2
  have req : b.requests < 2^W := fits .requests
  have cells : b.cells < 2^W := fits .cells
  have rowsFit : a.rows < 2^W := fits .rows
  have evalFit : a.evaluations < 2^W := fits .evaluations
  have addsFit : a.adds < 2^W := fits .adds
  have feeEq : f = fee A b := by
    simpa only [encode, bank, value_word req, value_word cells, fee] using address
  let g := initCost A d k Q L + 23*(n+(findBits d).2) + stepCost A*(a.rows+a.evaluations+a.adds)
  refine ⟨g, (s.1.reverse, encode W p, bill W d extra n), run, bits, ?_, cost, ?_, ?_, ?_⟩
  · have fold := tree_live r size (hq := hq) stored ([], fun _ => word W 0, 0)
    rw [show charge A k 0 ⟨0,0,0,0,0⟩ Reads.zero = 0 from rfl] at fold
    have price : charge A k s.2 a b + 23*(findBits d).2 + initCost A d k Q L = f+g := by
      change n = pulses s.2 a b at num
      rw [feeEq, charge, ← num]
      unfold nodeCost g
      rw [valid.2.1]
      ring
    have eq : executeLive A W d k Q L = (execute hq k L W).map (fun out => (out,f+g)) := by
      simp only [executeLive, prepare_spec r, setup_live small]
      simp only [execute, source_setup, m.found, fold, Option.map_some]
      exact congrArg some (Prod.ext rfl price)
    rw [eq, run]
    rfl
  · simp only [encode, p, bank, value_word rowsFit, value_word evalFit, value_word addsFit, g]
  · have le : a.rows+a.evaluations+a.adds ≤ n+(findBits d).2 := by
      change n = pulses s.2 a b at num
      rw [num, pulses, mass]
      simp only [bank]; omega
    unfold g
    rw [Nat.add_mul, ← Nat.add_assoc]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _
  · have leaves : 0 < 2^width d k L := Nat.pow_pos (by decide)
    rw [gen]
    unfold total
    dsimp only
    omega

open Filter GrowingErosion

private theorem activation_factor {l : ℕ} (large : 10 ≤ l) (len : W ≤ 2^l)
    (r : Room l (l-1) k Q L) (pairs : Q.choose 2 ≤ 2^l) :
    1 + (unitCost W + (23 + stepCost l)) * eventFactor Q k +
      (33*l^2 + 11*l) + initCost l (l-1) k Q L ≤ 2^(4*l) := by
  let N := 2^l
  have big : 1024 ≤ N := Nat.pow_le_pow_right (by decide : 0 < 2) large
  have lin : l ≤ N := Nat.lt_two_pow_self.le
  have nodes : Q < N := r.nodes
  have cols : k+1 < N := r.cols
  have rows : L < N := r.rows
  have sq : N ≤ N*N := Nat.le_mul_of_pos_left _ (by omega)
  have cube : N*N ≤ N^3 := by
    rw [pow_succ, pow_two]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have m : Q*k ≤ N*N := Nat.mul_le_mul nodes.le (by omega)
  have f : unitCost W + (23 + stepCost l) ≤ 64*N := by
    unfold unitCost stepCost rate
    change W ≤ N at len
    omega
  have e : eventFactor Q k ≤ 5*(N*N) := by
    unfold eventFactor
    change Q.choose 2 ≤ N at pairs
    omega
  have quad : l^2 ≤ N*N := by rw [pow_two]; exact Nat.mul_le_mul lin lin
  have init : initCost l (l-1) k Q L ≤ 5*N*(4*N) + (6*N+2) := by
    unfold initCost
    exact Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left _ lin) (by omega)) (by omega)
  calc
    _ ≤ 1 + 64*N*(5*(N*N)) + (33*(N*N) + 11*N) + (5*N*(4*N) + (6*N+2)) := by
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul f e) _)
        (Nat.add_le_add (Nat.mul_le_mul_left _ quad) (Nat.mul_le_mul_left _ lin))) init
    _ ≤ 1024*N^3 := by nlinarith
    _ ≤ N*N^3 := Nat.mul_le_mul_right _ big
    _ = _ := by rw [← pow_succ', Nat.mul_comm 4, pow_mul]

/-- Same ordered views, counter bank and semantic consumer as `Scheduled`.
The clock counts activated lines and acknowledges, cursor advances and
parameter construction on top of the address, source and storage charges.
It does not price structural recursion, generation of the modulus search
lists, movement/storage, reading the retained views, replay or scoring. -/
theorem eventual_activation (C : ℕ) {a : ℝ} (ap : 0 ≤ a) (al : a < 1/2) :
    ∀ᶠ l : ℕ in atTop, ∃ (hq : q l ≤ 2^(l-1)) (G extra n f g : ℕ),
      let d := l-1
      let w := width d (h l) (steps C a l)
      let W := w + 6*l + 1
      let cost := G + bill W d extra n + f + g
      Accounted hq (h l) (steps C a l) G ∧
      Routed hq (h l) (steps C a l) W G extra n ∧
      Scheduled hq (h l) (steps C a l) W G extra n (2^l) ∧
      Addressed hq (h l) (steps C a l) l W G extra n f ∧
      Activated hq (h l) (steps C a l) l W G extra n f g ∧
      Room l d (h l) (q l) (steps C a l) ∧ cost ≤ 2^(w+12*l) ∧
      cost ≤ 2^(removed C a l / 8) ∧
      ∀ N : ℕ, 2^l ≤ N → cost^2 * 2^(N - removed C a l + 1) ≤ 2^(N - target C a l / 4) := by
  filter_upwards [eventual_storage C ap al, eventual_conditions C ap al, eventually_ge_atTop 10,
    overhead 16, (stages_grow C ap al).eventually (eventually_ge_atTop 12)]
    with l st ok large cheap enough
  obtain ⟨hq, G, extra, acc, stored, len, _, joint, _, _⟩ := st
  obtain ⟨n, routed, _, pulsesBound⟩ := recorded_routing stored
  let w := width (l-1) (h l) (steps C a l)
  let W := w + 6*l + 1
  have fits : w < 2^l := by change W ≤ 2^l at len; unfold W at len; omega
  have space : removed C a l + M l ≤ 2^l :=
    Nat.add_le_add_right (IteratedErosion.rounded_size (s := target C a l) ok.positive).1 _
      |>.trans ok.space
  have sched := routed_source routed space
  obtain ⟨f, addressed⟩ := scheduled_address fits sched
  have add : f ≤ (33*l^2 + 11*l)*G := by
    obtain ⟨_, _, _, _, _, b⟩ := addressed
    exact b
  have pool : M l < 2^l := Nat.pow_lt_pow_right (by decide) (by omega : l-1 < l)
  have pairs : (q l).choose 2 ≤ M l := by have := ok.collisions; omega
  have cols : h l + 1 ≤ q l := (Nat.le_mul_of_pos_left _ (by omega : 0 < 16*l)).trans cheap
  have stages : steps C a l ≤ removed C a l := Nat.le_mul_of_pos_left _ ok.positive
  have pos : 0 < M l := Nat.pow_pos (by decide)
  have r : Room l (l-1) (h l) (q l) (steps C a l) :=
    ⟨(Nat.sub_le l 1).trans_lt Nat.lt_two_pow_self, cols.trans_lt (hq.trans_lt pool),
      hq.trans_lt pool, by omega, fits⟩
  have small : (findBits (l-1)).2 < 2^W := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, sm, _⟩ := routed
    exact sm
  obtain ⟨g, live⟩ := scheduled_activation r (Nat.sub_le ..) small sched addressed
  have ⟨inc, one⟩ : g ≤ initCost l (l-1) (h l) (q l) (steps C a l) +
      (23 + stepCost l)*(n+(findBits (l-1)).2) ∧ 1 ≤ G := by
    obtain ⟨_, _, _, _, _, _, b⟩ := live
    exact b
  have factor := activation_factor large len r (pairs.trans pool.le)
  have bound : G + bill W (l-1) extra n + f + g ≤ 2^(w+12*l) := by
    let P := n + (findBits (l-1)).2
    let I := initCost l (l-1) (h l) (q l) (steps C a l)
    have p : P ≤ eventFactor (q l) (h l) * (G+extra) :=
      pulsesBound.trans (Nat.mul_le_mul_left _ (Nat.le_add_right ..))
    have i : I ≤ I * (G+extra) := Nat.le_mul_of_pos_right _ (by omega)
    calc
      _ ≤ G + extra + (unitCost W + (23 + stepCost l))*P + f + I := by
        rw [bill, ← Nat.add_assoc G, Nat.add_mul]
        unfold P I
        omega
      _ ≤ (1 + (unitCost W + (23 + stepCost l))*eventFactor (q l) (h l) +
          (33*l^2 + 11*l) + I) * (G + extra) := by
        rw [Nat.add_mul _ _ (G+extra), Nat.add_mul _ _ (G+extra), Nat.add_mul _ _ (G+extra),
          Nat.one_mul, Nat.mul_assoc (unitCost W + (23 + stepCost l))]
        exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ p) _)
          (add.trans (Nat.mul_le_mul_left _ (Nat.le_add_right ..)))) i
      _ ≤ 2^(4*l) * 2^(w+8*l) := Nat.mul_le_mul factor joint
      _ = _ := by rw [← pow_add]; congr 1; omega
  have cheap' : 8*(2*l)*(h l+1) ≤ q l := by rw [← Nat.mul_assoc]; exact cheap
  have scale : 8*(2*l*((h l+1)*steps C a l)) ≤ removed C a l := by
    simpa only [removed, Nat.mul_assoc] using Nat.mul_le_mul_right (steps C a l) cheap'
  have room : w + 12*l ≤ 2*l*((h l+1)*steps C a l) := by
    have twelve : 12 ≤ (h l+1)*steps C a l := enough.trans (Nat.le_mul_of_pos_left _ (by omega))
    unfold w width
    rw [Nat.mul_assoc (l-1), Nat.mul_comm 12, Nat.mul_assoc 2, Nat.two_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.sub_le ..)) (Nat.mul_le_mul_left _ twelve)
  refine ⟨hq, G, extra, n, f, g, acc, routed, sched, addressed, live, r, bound,
    bound.trans (Nat.pow_le_pow_right (by decide) (by omega)), ?_⟩
  intro N hn
  have saving : 2*(2*l*((h l+1)*steps C a l)) + target C a l / 4 + 1 ≤ removed C a l :=
    IteratedErosion.schedule_gap ok.positive ok.scale ok.large cheap'
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left bound 2)).trans
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

#check scheduled_activation
#print axioms scheduled_activation
#check eventual_activation
#print axioms eventual_activation

end LeakyCovers.ErasureActivation
