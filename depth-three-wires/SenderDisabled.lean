import SenderDecoder
import SenderSplitBank

/-! A single ordered placement for the whole family, including a logical
shutdown. Compensating controls need not be off, even at shutdown. -/
namespace DepthThree.Sender
open Finset Nested Placement Classical
noncomputable section

variable {a h k n : ℕ} {w : ℕ → ℕ} {g : G} {U : Finset (Fin n)}
  {V : Type*} {A : V → Type*}

namespace Decoder

/-- Keep the ordered embedding public, rather than choosing the witnesses
of `Placed` anew for each input. `none` leaves both data strings intact. -/
structure Cells (h : ℕ) (w : ℕ → ℕ) (z : Data) (x y : Bits a) (s : Option (Setting a))
    (chips : List (Chip a)) (I : Finset (Fin k)) (card : I.card = chips.length) : Prop where
  outside : ∀ i ∉ I, compressed h k w z i = 1
  inside : ∀ j : Fin chips.length, let i := (I.orderEmbOfFin card j).val
    z.row i = (chips.get j).r x ∧ output h w z i = (chips.get j).y y ∧
      z.ctl i = s.elim 0 (chips.get j).p

/-- All the products and gate comparisons refer to the same physical words.
The choice of side for each gate also covers comparisons with shutdown. -/
structure Play {d : Fin n → ℕ} (eval : (Fin n → G) → ℕ → ∀ v, A v)
    (pack : Packed U d w (script g k h w)) (chips : List (Chip a))
    (I : Finset (Fin k)) (card : I.card = chips.length)
    (z : Bits a → Bits a → Option (Setting a) → Data) : Prop where
  cells : ∀ x y s, Cells h w (z x y s) x y s chips I card
  installed : ∀ x y s, Installed (pack.raw (z x y s)) (z x y s) (script g k h w)
  placed : ∀ x y s, Placed h k w (z x y (some s)) x y s chips
  enabled : ∀ x y s, (List.ofFn (pack.raw (z x y (some s)))).prod = g * run h x y s chips
  disabled : ∀ x y, (List.ofFn (pack.raw (z x y none))).prod = g
  sides : ∀ j < h, ∀ v,
    (∀ x s y y', eval (pack.raw (z x y s)) j v = eval (pack.raw (z x y' s)) j v) ∨
    (∀ y x s x' s', eval (pack.raw (z x y s)) j v = eval (pack.raw (z x' y s')) j v)

theorem Cells.disabled {z : Data} {x y : Bits a} {chips : List (Chip a)}
    {I : Finset (Fin k)} {card : I.card = chips.length}
    (ok : Cells h w z x y none chips I card) : compressed h k w z = fun _ => 1 := by
  funext i
  by_cases hi : i ∈ I
  · have mem : i ∈ Set.range (I.orderEmbOfFin card) := by rw [I.range_orderEmbOfFin]; exact hi
    obtain ⟨j,rfl⟩ := mem
    have off : z.ctl (I.orderEmbOfFin card j).val = 0 := (ok.inside j).2.2
    rw [compressed,off,act,emit_off]; simp
  · exact ok.outside i hi

end Decoder

namespace Chronology.Stack
open Pretest First.Frozen Hierarchy

variable {W b M l B ℓ : ℕ} [DecidableEq V] [Fintype V] [∀ v, CommMonoid (A v)]
  {G₀ : Wiring V W} {site : Fin n ↪ V} {P : First G₀ site A} {R : Finset (Fin M)}
  {pack : Packed U (fun i => pins G₀.src (site i)) w (script g k h w)}
  {frozen : P.Frozen pack h b l B R} {D : Stack frozen ℓ}

/-- Choose data and patterns before extending any program. Only the extension
step differs between a joint sender and two independent outer senders. -/
private theorem Columns.arrange (Z : Columns D 0 (h-1) k)
    {X : Finset Z.T} (raw : X ⊆ Z.bank.raw) {S J : Finset (Fin k)} (sub : J ⊆ S)
    {Γ : Finset (Bits k)} (sh : ShattersB Γ J)
    (attain : ∀ r ∈ Γ, ∃ u ∈ X, Z.bank.output u = r)
    (pin : ∀ r ∈ Γ, ∀ v ∈ Γ, ∀ i ∉ S, r i = v i)
    (chips : List (Chip a)) (space : chips.length ≤ J.card) :
    ∃ (I : Finset (Fin k)) (card : I.card = chips.length) (r : Bits a → Bits k)
      (u : Bits a → Z.T) (pat : Option (Setting a) → Bank.Program k),
      (∀ x, r x ∈ Γ) ∧ (∀ y, u y ∈ X) ∧ ∀ x y s (p : Bank.Program k),
        (∀ i ∈ S, p i = pat s i) →
        Decoder.Cells h w (feed (r x) p (frozen.input (Z.col (u y)))) x y s chips I card := by
  obtain ⟨I,ij,card⟩ := exists_subset_card_eq space
  let f := I.orderEmbOfFin card
  have loc (j) : f j ∈ I := I.orderEmbOfFin_mem card j
  let rows := fun x => Function.extend f (fun j => (chips.get j).r x) (fun _ => false)
  let cols := fun y => Function.extend f (fun j => (chips.get j).y y) (fun _ => false)
  let pat := fun s : Option (Setting a) =>
    Function.extend f (fun j => s.elim 0 (chips.get j).p) (fun _ => 0)
  choose r mr er using fun x => sh (rows x)
  choose v mv ev using fun y => sh (cols y)
  choose u mu eu using fun y => attain _ (mv y)
  refine ⟨I,card,r,u,pat,mr,mu,fun x y s p ep => ?_⟩
  let z := frozen.input (Z.col (u y))
  have label (i : Fin k) : output h w z i.val = v y i :=
    congrFun ((Z.observe _ (raw (mu y))).trans (eu y)) i
  constructor
  · intro i hi
    rw [compressed_feed,label,act]
    by_cases si : i ∈ S
    · have gap : ¬∃ j, f j = i := by rintro ⟨j,rfl⟩; exact hi (loc _)
      rw [ep i si,show pat s i = 0 from Function.extend_apply' _ _ _ gap,emit_off]
      simp
    · exact ite_eq_left (pin _ (mr x) _ (mv y) _ si)
  · intro j
    have mem := ij (loc j)
    change (feed (r x) p z).row (f j).val = _ ∧ output h w (feed (r x) p z) (f j).val = _ ∧
      (feed (r x) p z).ctl (f j).val = _
    rw [show output h w (feed (r x) p z) = output h w z from feed_output _ _ _ _ _,label]
    simp only [feed,dite_eq_left (f j).isLt,Fin.eta,ep _ (sub mem),er _ _ mem,ev _ _ mem,
      rows,cols,pat,f.injective.extend_apply,and_self]

omit [Fintype V] in
private theorem play_of_cylinder (D : Stack frozen ℓ) (hh : 2 ≤ h)
    {E : Set (Bits b × Data)}
    (split : ∀ j < h, ∀ v,
      (∀ x ∈ E, ∀ y ∈ E, owns 0 x y →
        D.eval (pack.raw (frozen.input x)) j v = D.eval (pack.raw (frozen.input y)) j v) ∨
      (∀ x ∈ E, ∀ y ∈ E, suffix owns pairEq 1 x y →
        D.eval (pack.raw (frozen.input x)) j v = D.eval (pack.raw (frozen.input y)) j v))
    {chips : List (Chip a)} {I : Finset (Fin k)} {card : I.card = chips.length}
    (r : Bits a → Bits k) (p : Bits a → Option (Setting a) → Bank.Program k)
    (col : Bits a → Bits b × Data)
    (live : ∀ x y s, Output.input col (r x) (p x s) y ∈ E)
    (cells : ∀ x y s, Decoder.Cells h w (feed (r x) (p x s) (frozen.input (col y)))
      x y s chips I card) :
    Decoder.Play D.eval pack chips I card (fun x y s => feed (r x) (p x s) (frozen.input (col y))) := by
  have placed (x y s) : Decoder.Placed h k w (feed (r x) (p x (some s)) (frozen.input (col y)))
      x y s chips := ⟨I,card,(cells x y (some s)).outside,(cells x y (some s)).inside⟩
  refine ⟨cells,fun x y s => ?_,placed,fun x y s => ?_,fun x y => ?_,fun j hj v => ?_⟩
  · let z := feed (r x) (p x s) (frozen.input (col y))
    refine ⟨pack.chosen,Eq.trans ?_ (congrArg (List.map (Slot.eval z)) pack.order),
      fun i hi => ite_eq_right hi⟩
    rw [List.map_map]
    exact List.map_congr_left fun i hi => ite_eq_left (by simpa using hi)
  · rw [physical_readout pack hh,(placed x y s).prod_eq]
  · rw [physical_readout pack hh,(cells x y none).disabled]; simp
  · rcases split j hj v with row | column
    · exact .inl fun x s y y' => row _ (live x y s) _ (live x y' s) ⟨rfl,rfl⟩
    right
    intro y x s x' s'
    refine column _ (live x y s) _ (live x' y s') ⟨rfl,?_⟩
    rintro (_|i) hi
    · omega
    · rfl

/-- One transcript, placement and data family at arbitrary funded height.
Here the exterior controls may depend on the row, but never on the column. -/
theorem joint_play_disabled (D : Stack frozen ℓ) (hh : 2 ≤ h)
    (size : leaves h w (h-1) 0 k = b) (fund : D.Funded (h-1) 0 k (2*k))
    (bill : (D.slots (.single 0)).card ≤ k / 4096) (large : 8192 ≤ k)
    (few : 4*(2*(h-1)+1) ≤ k) (chips : List (Chip a)) (space : chips.length ≤ (k/32+1)/4+1) :
    ∃ (t : Bits D.length) (r : Bits a → Bits k) (p : Bits a → Option (Setting a) → Bank.Program k)
      (col : Bits a → Bits b × Data) (I : Finset (Fin k)) (card : I.card = chips.length),
      (∀ x y s, Output.input col (r x) (p x s) y ∈ D.history t h) ∧
      Decoder.Play D.eval pack chips I card (fun x y s => feed (r x) (p x s) (frozen.input (col y))) := by
  let Z := D.assemble 0 (h-1) k (by omega) size
  have pay : Paid Z.bank (2*k) (2*(h-1)+1) 4096 := D.paid (by omega) size fund
  obtain ⟨_,built,room⟩ := release_room Z.bank pay (by rw [Z.outer_slots]; exact bill) large few
  obtain ⟨t,S,_,J,sub,len,Γ,sh,attain,ext,pin⟩ := Bank.nested_release D.outer Z.bank built room
  obtain ⟨I,card,r,u,pat,mr,mu,cells⟩ := Z.arrange (X := Z.bank.live t ∅) (filter_subset _ _)
    sub sh attain pin chips (space.trans_eq len.symm)
  choose p ep ok using fun x s => ext _ (mr x) (pat s)
  let col := fun y => Z.col (u y)
  have live (x y s) : Output.input col (r x) (p x s) y ∈ D.history t h :=
    Z.fibre t ⟨_,_,_,mu y,ok x s _ (mu y),rfl⟩
  exact ⟨t,r,p,col,I,card,live,play_of_cylinder D hh (D.split_all t) r p col live
    (fun x y s => cells x y s _ (ep x s))⟩

section Four
variable {q : Packed U (fun i => pins G₀.src (site i)) w (script g k 4 w)}
  {F : P.Frozen q 4 b l B R}

/-- One doubled cylinder for every address, shift, orientation and shutdown.
Even the compensating controls are chosen just once per optional setting. -/
theorem split_play_disabled (D : Stack F ℓ) (sep : Conflict.Separate G₀ site (D.stops 0) q)
    (size : leaves 4 w 3 0 k = b) (fund : D.Funded 3 0 k (2*k))
    (bill : D.external.card ≤ k / 4096) (large : 8192 ≤ k)
    (chips : List (Chip a)) (space : chips.length ≤ (k/32+1)/4+1) :
    ∃ (t u : Bits D.length) (r : Bits a → Bits k) (p : Option (Setting a) → Bank.Program k)
      (col : Bits a → Bits b × Data) (I : Finset (Fin k)) (card : I.card = chips.length),
      (∀ x y s, Output.input col (r x) (p s) y ∈ D.doubled t u) ∧
      Decoder.Play D.eval q chips I card (fun x y s => feed (r x) (p s) (F.input (col y))) := by
  let Z := D.assemble 0 3 k rfl size
  have pay : Paid Z.bank (2*k) 7 4096 := D.paid rfl size fund
  obtain ⟨loss,built,pos,cap⟩ := pay
  obtain ⟨few,bits⟩ := D.split_budget bill large cap
  obtain ⟨t,u,X,S,raw,sz,J,sub,len,Γ,sh,attain,ext,pin⟩ := Z.split_release sep built pos few bits
  rw [sz] at len
  obtain ⟨I,card,r,z,pat,mr,mz,cells⟩ := Z.arrange raw sub sh attain pin chips (space.trans_eq len.symm)
  choose p ep ok using fun s => ext (pat s)
  let col := fun y => Z.col (z y)
  have live (x y s) : Output.input col (r x) (p s) y ∈ D.doubled t u := ok s _ (mr x) _ (mz y)
  exact ⟨t,u,r,p,col,I,card,live,play_of_cylinder D (by decide) (D.doubled_all t u) r
    (fun _ => p) col live (fun x y s => cells x y s _ (ep s))⟩

end Four

#check Decoder.Cells.disabled
#print axioms Decoder.Cells.disabled
#check joint_play_disabled
#print axioms joint_play_disabled
#check split_play_disabled
#print axioms split_play_disabled

end Chronology.Stack
end
end DepthThree.Sender
