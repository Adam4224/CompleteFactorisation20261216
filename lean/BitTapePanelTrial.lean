module

public import BitTapePanel

@[expose] public section

namespace BitTape.Panel
noncomputable section
open BitTape.Compact (Stack bin setup source output)
open BitXHeap (encode)
open BitZPrice (index)
open BitYCutoff (f)
open BitZFair (readPrefix)
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

structure Shot where
  coins : List Bool
  out : Option ℕ
  cost : ℕ

structure Runs (B : Draw.Block Stack) (N : ℕ) (m : Store Stack Cell) (w : Stream) (s : Shot) : Prop where
  exec : B.Exec m (Compact.output N s.out) s.coins s.cost
  reads : Draw.Covers w 0 s.coins
  safe : ∀ d, s.out=some d → BitXHeap.Safe N d

def add (x : List Bool) (n : ℕ) (z : Shot) : Shot := ⟨x++z.coins,z.out,n+1+z.cost⟩

theorem run_seq {B D : Draw.Block Stack} {N : ℕ} {m u : Store Stack Cell}
    {w : Stream} {s : Shot} {x : List Bool} {n : ℕ} (a : B.Exec m u x n)
    (c : Draw.Covers w 0 x) (b : Runs D N u (Fair.drop x.length w) s) :
    Runs (B.seq D) N m w (add x n s) := by
  refine ⟨a.seq b.exec,Draw.covers_append.mpr ⟨c,?_⟩,b.safe⟩
  simpa using (Fair.covers_drop x.length 0 w s.coins).mp b.reads

theorem covers (w : Stream) (n : ℕ) : Draw.Covers w 0 (readPrefix n w) := by
  rw [readPrefix,Fair.covers_ofFn]
  funext i; simp [BitZFair.cut,Fair.drop]

def ready (v : View Stack Cell) := (v .clock).isSome
def runBlock (P : Engine) :=
  Draw.Block.choose ready ((Block.clear .clock).draw.seq (P.block)) reject.draw

def run (P : Engine) (N k : ℕ) (go : Bool) (w : Stream) : Shot :=
  if go then ⟨P.coins N k w,P.out N k w,3+1+P.scale N k * 2^width P N k+2⟩
  else ⟨[],none,(index k N).size+(f k N).size+7+2⟩

theorem run_exec (P : Engine) (N k : ℕ) (pos : 0<N) (go : Bool) (w : Stream) :
    Runs (runBlock P) N (active N (index k N) (f k N) go) w (run P N k go w) := by
  cases go
  · exact ⟨Draw.Block.choose_no rfl (reject_exec N _ _).draw,True.intro,by intro d e; cases e⟩
  · have c := Block.clear_exec (m:=active N (index k N) (f k N) true)
      (s:=source N (index k N) (f k N)) (a:=[.mark]) .clock rfl rfl
      (by intro i h; cases i <;> first | rfl | cases (h rfl))
    exact ⟨Draw.Block.choose_yes rfl (c.draw.seq (P.exec N k pos w)),P.reads N k pos w,
      P.safe N k pos w⟩

def trial (P : Engine) := (prepare P).seq (runBlock P)
def attempt (P : Engine) (N k : ℕ) (w : Stream) : Shot :=
  let x := readPrefix (width P N k) w
  add x (prepCost N k) (run P N k (Thin.wins x) (Fair.drop x.length w))

theorem trial_exec (P : Engine) (N k : ℕ) (pos : 0<N) (w : Stream) :
    Runs (trial P) N (load N k) w (attempt P N k w) :=
  run_seq (prep P N k pos (readPrefix (width P N k) w) (by simp [readPrefix])) (covers w (width P N k)) (run_exec P N k pos _ _)

end
end BitTape.Panel
#print axioms BitTape.Panel.trial_exec
