import SenderLayout

/-! Theorem 22's physical family and Proposition 23 on the very same words.
Shutdown is part of the gate promise, not part of the decoding promise. -/
namespace DepthThree.Sender
open Finset Nested Placement Classical
noncomputable section

variable {n W h k a c ℓ m : ℕ} {V : Type*} {A : V → Type*}

namespace Decoder
variable {w : ℕ → ℕ} {g u : G} {U : Finset (Fin n)} {d : Fin n → ℕ}
  {eval : (Fin n → G) → ℕ → ∀ v, A v} {pack : Packed U d w (script g k h w)}
  {r : Bits a → Bits k} {p : Bits a → Option (Setting a) → Bank.Program k}
  {col : Bits a → Data}

/-- The placement and both data maps are fixed before the optional setting.
Each physical letter reads only the row, the column or the physical program.
The last alternative includes exterior compensators. The itinerary and its
public copies are fixed even before choosing a predicate crossing at `g,u`. -/
def Family (eval : (Fin n → G) → ℕ → ∀ v, A v) (pack : Packed U d w (script g k h w))
    (u : G) (r : Bits a → Bits k) (p : Bits a → Option (Setting a) → Bank.Program k)
    (col : Bits a → Data) : Prop :=
  let z := fun x y s => feed (r x) (p x s) (col y)
  let word := fun x y s => pack.raw (z x y s)
  (∀ i, (∀ x y s y' s', word x y s i = word x y' s' i) ∨
    (∀ y x s x' s', word x y s i = word x' y s' i) ∨
    (∀ x y s x' y' s', p x s = p x' s' → word x y s i = word x' y' s' i)) ∧
  (∀ x y, (List.ofFn (word x y none)).prod = g) ∧
  (∀ x y s, (List.ofFn (word x y (some s))).prod =
    g * (if Match x y s then (if s.2 then 1 else u) else (if s.2 then u else 1))) ∧
  (∀ j < h, ∀ v,
    (∀ x s y y', eval (word x y s) j v = eval (word x y' s) j v) ∨
    (∀ y x s x' s', eval (word x y s) j v = eval (word x' y s') j v)) ∧
  ∃ (chips : List (Chip a)) (I : Finset (Fin k)) (card : I.card = chips.length)
    (Dg : Designation chips), chips.length ≤ 16*a^2+2 ∧ Program h u chips ∧
    Play eval pack chips I card z ∧
    ∀ f : G → Bool, f g ≠ f (g*u) →
      ∃ C : FiveLayers n a (column h w).Path (Itinerary.Nodes h w (Dg.ordered card)),
        C.wires ≤ (h+19)*n ∧ ∀ x y s,
          C.eval (oneHot (word x y (some s))) = f (List.ofFn (word x y (some s))).prod

private theorem Play.family {chips : List (Chip a)} {I : Finset (Fin k)}
    {card : I.card = chips.length}
    (play : Play eval pack chips I card (fun x y s => feed (r x) (p x s) (col y)))
    (hh : 4 ≤ h) (len : chips.length ≤ 16*a^2+2) (prog : Program h u chips)
    (Dg : Designation chips) : Family eval pack u r p col := by
  refine ⟨?_,play.disabled,fun x y s => ?_,play.sides,chips,I,card,Dg,len,prog,play,
    play.aligned hh Dg prog⟩
  · intro i
    by_cases hi : i ∈ pack.chosen
    · simp only [Packed.raw,ite_eq_left hi]
      generalize pack.code i = slot
      rcases slot with ⟨port,read⟩
      cases port with
      | fixed | row => exact .inl fun _ _ _ _ _ => rfl
      | inner | base => exact .inr (.inl fun _ _ _ _ _ => rfl)
      | ctl => exact .inr (.inr fun _ _ _ _ _ _ e => by rw [e]; rfl)
    exact .inl fun _ _ _ _ _ => by simp only [Packed.raw,ite_eq_right hi]
  · rw [play.enabled,prog.run_eq]

end Decoder

namespace Chronology.Funding.Layers
open Pretest First.Frozen Hierarchy
variable {G₀ : Wiring V W} {site : Fin n ↪ V} {P : First G₀ site A}
  [∀ v, CommMonoid (A v)] [DecidableEq V] [Fintype V] [∀ v, Fintype (A v)] (T : Layers P)

/-- No correctness or layout premise. Only the physical program may depend
on both the row and the logical setting. -/
theorem joint_family (hh : 4 ≤ h) (cp : h+2 ≤ c)
    (size : ceilingAt h (divisor c h * (minimum h ℓ + cutoff c + 1000*h*h + allowance h)) < n)
    (wire : W ≤ rate h n / divisor c h * n)
    (count : ∀ v, Fintype.card (A v) ≤ m) (states : 2*m ≤ 2^ℓ)
    (g u : G) (hu : Five u) (ha : 0 < a) (fit : a^100 ≤ n^49) :
    ∃ (w : ℕ → ℕ) (U : Finset (Fin n))
      (pack : Packed U (fun i => pins G₀.src (site i)) w (script g (n / w 0) h w))
      (r : Bits a → Bits (n / w 0)) (p : Bits a → Option (Setting a) → Bank.Program (n / w 0))
      (col : Bits a → Data), Decoder.Family T.eval pack u r p col := by
  obtain ⟨w,U,pack,F,D,eq,len,fund,bill,large,few,space⟩ :=
    T.prepare hh cp size wire count states g ha fit
  obtain ⟨chips,short,prog,⟨Dg⟩⟩ := Decoder.program_itinerary h ha u hu
  obtain ⟨_,r,p,col,I,card,_,play⟩ :=
    D.joint_play_disabled (by omega) len fund bill large few chips (short.trans space)
  rw [← eq]
  exact ⟨w,U,pack,r,p,fun y => F.input (col y),play.family hh short prog Dg⟩

/-- The purged layout at height four also separates the full physical
program from the row, including when the logical program is disabled. -/
theorem split_family (cp : 6 ≤ c)
    (size : ceilingAt 4 (divisor c 4 * (minimum 4 ℓ + cutoff c + 1000*4*4 + allowance 4)) < n)
    (wire : W ≤ rate 4 n / divisor c 4 * n)
    (count : ∀ v, Fintype.card (A v) ≤ m) (states : 2*m ≤ 2^ℓ)
    (g u : G) (hu : Five u) (ha : 0 < a) (fit : a^100 ≤ n^49) :
    ∃ (w : ℕ → ℕ) (U : Finset (Fin n))
      (pack : Packed U (fun i => pins G₀.src (site i)) w (script g (n / w 0) 4 w))
      (r : Bits a → Bits (n / w 0)) (p : Option (Setting a) → Bank.Program (n / w 0))
      (col : Bits a → Data), Decoder.Family T.eval pack u r (fun _ => p) col := by
  obtain ⟨r,scale,U,pack,stops,cut,_,sep⟩ := Conflict.place_four G₀ site cp size wire g
  let w := width 4 r
  obtain ⟨F⟩ := P.hierarchy scale.depth scale.exponent scale.widths scale.shape scale.room
    scale.large wire g pack count states (univ : Finset (Fin (reserve 4 n w))) (l := 0)
    (by rw [card_univ,Fintype.card_fin,add_zero]; exact le_rfl)
  let D : Stack F ℓ := {
    stops := stops, incoming := T.incoming, bias := T.bias, pin := T.pin
    valid := T.valid, level := T.level, first := T.first, later := T.later
    enc := fun v => Classical.choice (Layer.encode (A := A) v (count v) states)
    bounded := bounded_script (by decide) _ _ _ }
  have eq : D.eval = T.eval := by
    funext x j v
    induction j generalizing v with
    | zero => rfl
    | succ j ih =>
      change T.bias j v * ∏ e ∈ T.incoming j v, T.pin j v e (D.eval x j (G₀.src e)) =
        T.bias j v * ∏ e ∈ T.incoming j v, T.pin j v e (T.eval x j (G₀.src e))
      exact congrArg (T.bias j v * ·) (prod_congr rfl fun e _ => congrArg (T.pin j v e) (ih _))
  have many := (outer_numbers scale.widths scale.depth scale.exponent scale.room scale.large).2.2.1
  have space := itinerary_room (by have := scale.huge.2; exact le_trans (by decide) this)
    scale.room ha fit
  obtain ⟨chips,short,prog,⟨Dg⟩⟩ := Decoder.program_itinerary 4 ha u hu
  obtain ⟨_,_,row,p,col,I,card,_,play⟩ := D.split_play_disabled sep
    (leaf_count (h := 4) (w := w) (by decide)) (D.funded scale cut) (D.outer_charge scale cut)
    many chips (short.trans space)
  rw [← eq]
  exact ⟨w,U,pack,row,p,fun y => F.input (col y),play.family (by decide) short prog Dg⟩

/-- The simultaneous promise at the exact integer address length of Theorem 22.
There is no need to specify the length or supply a crossing predicate. -/
theorem simultaneous_family (hh : 4 ≤ h) (cp : h+2 ≤ c)
    (size : ceilingAt h (divisor c h * (minimum h ℓ + cutoff c + 1000*h*h + allowance h)) < n)
    (wire : W ≤ rate h n / divisor c h * n)
    (count : ∀ v, Fintype.card (A v) ≤ m) (states : 2*m ≤ 2^ℓ)
    (g u : G) (hu : Five u) :
    ∃ a : ℕ, 0 < a ∧ a^100 ≤ n^49 ∧ n^49 < (a+1)^100 ∧
    ∃ (w : ℕ → ℕ) (U : Finset (Fin n))
      (pack : Packed U (fun i => pins G₀.src (site i)) w (script g (n / w 0) h w))
      (r : Bits a → Bits (n / w 0)) (p : Bits a → Option (Setting a) → Bank.Program (n / w 0))
      (col : Bits a → Data), (h = 4 → ∀ x x', p x = p x') ∧ Decoder.Family T.eval pack u r p col := by
  have ex : ∃ j : ℕ, n^49 < (j+1)^100 :=
    ⟨n^49,(Nat.lt_succ_self _).trans_le (Nat.le_self_pow (by decide) _)⟩
  let a := Nat.find ex
  have round : n^49 < (a+1)^100 := Nat.find_spec ex
  have ha : 0 < a := by
    by_contra! le
    rw [Nat.eq_zero_of_le_zero le,zero_add,one_pow] at round
    exact (not_lt_of_ge (Nat.one_le_pow _ _ (Nat.zero_lt_of_lt size))) round
  have fit : a^100 ≤ n^49 := by
    have low : ¬ n^49 < (a-1+1)^100 := Nat.find_min ex (show a-1 < a by omega)
    rwa [Nat.sub_add_cancel ha,not_lt] at low
  refine ⟨a,ha,fit,round,?_⟩
  by_cases four : h = 4
  · subst h
    obtain ⟨w,U,pack,r,p,col,ok⟩ := T.split_family cp size wire count states g u hu ha fit
    exact ⟨w,U,pack,r,fun _ => p,col,fun _ _ _ => rfl,ok⟩
  obtain ⟨w,U,pack,r,p,col,ok⟩ := T.joint_family hh cp size wire count states g u hu ha fit
  exact ⟨w,U,pack,r,p,col,fun e => (four e).elim,ok⟩

end Chronology.Funding.Layers
end
end DepthThree.Sender

#print DepthThree.Sender.Decoder.Family
#check DepthThree.Sender.Chronology.Funding.Layers.joint_family
#print axioms DepthThree.Sender.Chronology.Funding.Layers.joint_family
#check DepthThree.Sender.Chronology.Funding.Layers.split_family
#print axioms DepthThree.Sender.Chronology.Funding.Layers.split_family
#check DepthThree.Sender.Chronology.Funding.Layers.simultaneous_family
#print axioms DepthThree.Sender.Chronology.Funding.Layers.simultaneous_family
