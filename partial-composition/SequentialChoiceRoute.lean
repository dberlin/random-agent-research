module
public import SequentialChoiceReadBatch

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.SequentialSweep.Routing
open BitTime.Addresses.StageSynthesis.IndexConversion.SequentialArithmetic (Path)

/-- Instructions of the fixed wiring. No instruction contains data or an
    address. A turn separates two layers of the expansion. -/
inductive Lane where
  | low | rank | slot

inductive Wire where
  | bit (lane : Lane)
  | mark (lane : Lane)
  | turn

abbrev Buffer := List (Lane × Option Bool)

def put (a : Lane) (v : Option Bool) (f : Fields) : Fields :=
  match a with
  | .low => ⟨f.ranks,f.slots,v::f.lows⟩
  | .rank => ⟨v::f.ranks,f.slots,f.lows⟩
  | .slot => ⟨f.ranks,v::f.slots,f.lows⟩

inductive Router where
  | copy (w : List Wire) (src : List Bool) (rev : Buffer) (dst : Fields)
  | flush (w : List Wire) (src : List Bool) (rev : Buffer) (dst : Fields)
  | halt (seed : Bool) (dst : Fields)

def Router.live : Router → Prop
  | .halt .. => False
  | _ => True

/-- The low-first tape contains the newest stage first. Stack one stage,
    then prepend it to the three outputs while returning the buffer head.
    Stages are reversed, but field order and low-first digits are retained.
    The last input symbol is the leading seed bit. -/
def routeStep : Router → Router
  | .copy (.bit a::w) (b::xs) r f => .copy w xs ((a,some b)::r) f
  | .copy (.mark a::w) xs r f => .copy w xs ((a,none)::r) f
  | .copy (.turn::w) xs r f => .flush w xs r f
  | .flush w xs ((a,v)::r) f => .flush w xs r (put a v f)
  | .flush w xs [] f => .copy w xs [] f
  | .copy [] [c] [] f => .halt c f
  | pc => pc

abbrev Field := Lane × List Bool

def raw (fs : List Field) := fs.flatMap Prod.snd

def cmds (fs : List Field) := fs.flatMap fun p =>
  List.replicate p.2.length (Wire.bit p.1) ++ [.mark p.1]

def tagged (fs : List Field) : Buffer :=
  fs.flatMap fun p => (record p.2).map (Prod.mk p.1)

def place (p : Field) (f : Fields) : Fields :=
  match p.1 with
  | .low => ⟨f.ranks,f.slots,record p.2 ++ f.lows⟩
  | .rank => ⟨record p.2 ++ f.ranks,f.slots,f.lows⟩
  | .slot => ⟨f.ranks,record p.2 ++ f.slots,f.lows⟩

def distribute (fs : List Field) (f : Fields) := fs.foldr place f

private theorem word_run (a : Lane) (bs : List Bool) (w : List Wire) (s : List Bool)
    (r : Buffer) (f : Fields) :
    Path routeStep Router.live (.copy (List.replicate bs.length (.bit a) ++ .mark a :: w) (bs ++ s) r f)
      (bs.length+1) (.copy w s (((record bs).map (Prod.mk a)).reverse ++ r) f) := by
  induction bs generalizing r with
  | nil => exact .more trivial (.nil _)
  | cons b bs ih =>
    rw [List.length_cons,List.replicate_succ,show record (b::bs) = some b :: record bs from rfl,
      List.map_cons,List.reverse_cons,List.append_assoc]
    exact .more trivial (ih ((a,some b)::r))

private theorem copy_run (fs : List Field) (w : List Wire) (s : List Bool) (r : Buffer) (f : Fields) :
    Path routeStep Router.live (.copy (cmds fs ++ w) (raw fs ++ s) r f)
      ((raw fs).length + fs.length) (.copy w s ((tagged fs).reverse ++ r) f) := by
  induction fs generalizing r with
  | nil => exact .nil _
  | cons p fs ih =>
    have step := word_run p.1 p.2 (cmds fs ++ w) (raw fs ++ s) r f
    have rest := ih (((record p.2).map (Prod.mk p.1)).reverse ++ r)
    simp only [cmds,raw,tagged,List.flatMap_cons,List.append_assoc,List.reverse_append,
      List.length_append,List.length_cons]
    rw [show p.2.length+(List.flatMap Prod.snd fs).length+(fs.length+1) =
      p.2.length+1+((List.flatMap Prod.snd fs).length+fs.length) by omega]
    exact step.trans rest

private theorem flush_word (a : Lane) (xs : Track) (w : List Wire) (s : List Bool)
    (r : Buffer) (f : Fields) :
    Path routeStep Router.live (.flush w s ((xs.map (Prod.mk a)).reverse ++ r) f) xs.length
      (.flush w s r (xs.foldr (put a) f)) := by
  induction xs generalizing r with
  | nil => exact .nil _
  | cons v xs ih =>
    rw [List.map_cons,List.reverse_cons,List.append_assoc]
    exact (ih ((a,v)::r)).last trivial

private theorem flush_run (fs : List Field) (w : List Wire) (s : List Bool) (r : Buffer) (f : Fields) :
    Path routeStep Router.live (.flush w s ((tagged fs).reverse ++ r) f) ((raw fs).length+fs.length)
      (.flush w s r (distribute fs f)) := by
  induction fs generalizing r with
  | nil => exact .nil _
  | cons p fs ih =>
    have step := ih (((record p.2).map (Prod.mk p.1)).reverse ++ r)
    have last := flush_word p.1 (record p.2) w s r (distribute fs f)
    have eq (xs : Track) (a : Lane) (g : Fields) : xs.foldr (put a) g =
        match a with
        | .low => ⟨g.ranks,g.slots,xs ++ g.lows⟩
        | .rank => ⟨xs ++ g.ranks,g.slots,g.lows⟩
        | .slot => ⟨g.ranks,xs ++ g.slots,g.lows⟩ := by
      cases a <;> induction xs with
      | nil => rfl
      | cons v xs ih => rw [List.foldr_cons,ih]; rfl
    rw [eq,show (record p.2).length = p.2.length+1 by simp [record]] at last
    simp only [tagged,raw,List.flatMap_cons,List.length_cons,List.length_append,List.reverse_append,
      List.append_assoc]
    rw [show p.2.length+(List.flatMap Prod.snd fs).length+(fs.length+1) =
      (List.flatMap Prod.snd fs).length+fs.length+(p.2.length+1) by omega]
    exact step.trans last

/-- A block of any number of words, including empty slots and ranks. -/
theorem route_block (fs : List Field) (w : List Wire) (s : List Bool) (f : Fields) :
    Path routeStep Router.live (.copy (cmds fs ++ .turn::w) (raw fs ++ s) [] f)
      (2*((raw fs).length+fs.length)+2) (.copy w s [] (distribute fs f)) := by
  have p := copy_run fs (.turn::w) s [] f
  have q := flush_run fs w s [] f
  rw [show 2*((raw fs).length+fs.length)+2 = (raw fs).length+fs.length+1+((raw fs).length+fs.length)+1 by omega]
  exact ((p.last trivial).trans q).last trivial

#check route_block
#print axioms route_block
end PartialComposition.Secret.Linear.Sweep.SequentialSweep.Routing
