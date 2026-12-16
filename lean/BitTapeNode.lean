module

public import BitTapeNodeDivide
public import BitTapeRestartRun

@[expose] public section

namespace BitTape.Node
open BitTape.Compact (Stack bin setup)
open BitXHeap (Safe encode)
open NativeLiteralPrimeTest (test)
set_option maxHeartbeats 2300000
set_option maxRecDepth 18000

def resolved (_N d : ℕ) := setup [] [] [] [] (bin d) []
def normalize := (Block.clear (.flag : Stack)).seq
  ((Panel.unitLink .d).subcall (SampleWord.block false true).dry)

theorem normalized (N : ℕ) (u : Option ℕ) (le : ∀ d, u=some d → d<N) :
    normalize.Exec (Panel.win N u) (resolved N (u.getD 0)) (2*N.size+7) := by
  let x := match u with
    | none => []
    | some d => encode N.size d
  have hx : Arena.payload N.size u=bits x := by cases u <;> rfl
  have len : x.length≤N.size := by cases u <;> simp [x]
  have v : BitXHeap.value x=u.getD 0 := by
    cases u with
    | none => rfl
    | some d => exact BitXHeap.value_encode ((le _ rfl).trans (Nat.lt_size_self _))
  let mid := setup [] [] [] [] (Arena.payload N.size u) []
  have c := Block.clear_exec (m:=Panel.win N u) (s:=mid) (a:=[.bit true]) .flag rfl rfl
    (by intro i e; cases i <;> first | rfl | cases (e rfl))
  have h := SampleWord.canonical x
  rw [v] at h
  have j := (Panel.unitLink .d).subrun h (m:=mid) (s:=resolved N (u.getD 0))
    (by intro i; exact hx.symm) (by intro i; rfl)
    (by intro i e; cases i <;> first | rfl | cases e)
  apply (c.seq j).mono
  simp only [List.length_singleton]
  omega

def panelLink : Link Stack DFS.Port where
  toSlot
    | .x => some (.right)
    | .d => some (.left)
    | _ => none
  fromSlot
    | .right => some (.x)
    | .left => some (.d)
    | _ => none
  forward := by intro i t h; cases i <;> cases h <;> rfl
  backward := by intro t i h; cases t <;> cases h <;> rfl

def prepare := Block.copy DFS.Port.input .right (by nofun)
def init (N : ℕ) := DFS.setup (bin N) [] (bin N)

theorem prepare_exec (N : ℕ) :
    prepare.Exec (DFS.source N) (init N) (3*N.size+4) := by
  have h := Block.copy_exec (m:=DFS.source N) (s:=init N) (a:=bin N) .input .right
    (by nofun) rfl rfl rfl (by intro i e; cases i <;> first | rfl | cases (e rfl))
  rwa [Compact.bin_len] at h

noncomputable section
def search (P : Engine) := ((Panel.sample P).again .x).seq normalize.draw
def block (P : Engine) : DFS.Node :=
  (prepare.draw.seq (panelLink.drawSub (search P))).seq finish.draw

def fee (N d : ℕ) := 3*N.size+4+1+(1+(2*N.size+7))+1+splitPrice N d

theorem run {P : Engine} {N : ℕ} {a : ℕ} {u : Option ℕ} {xs : List Bool}
    (h : ((Panel.sample P).again .x).Exec (Panel.start N) (Panel.win N u) xs a)
    (le : ∀ d, u=some d → d<N) :
    (block P).Exec (DFS.source N) (DFS.result N (reply N (u.getD 0))) xs (a+fee N (u.getD 0)) := by
  have b := h.seq (normalized N u le).draw
  rw [List.append_nil] at b
  have j := panelLink.drawRun b (m:=init N) (s:=fromRoot N (u.getD 0))
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by intro i e; cases i <;> first | rfl | cases e)
  have c := ((prepare_exec N).draw.seq j).seq (finish_exec N (u.getD 0)).draw
  rw [List.nil_append,List.append_nil] at c
  exact c.mono (by unfold fee;omega)

theorem small_fee : BitYFeasible.Small BitZGate.len (fun s => fee s.N s.k) := by
  have x : BitYFeasible.Small BitZGate.len (fun s => s.N.size) := .scale
  have a : BitYFeasible.Small BitZGate.len (fun s => splitPrice s.N s.k) :=
    ((((((BitYFeasible.Small.const 3).mul BitZGate.digits).add (.const 4)).add
      (.const 1)).add Pair.gate_small).add (.const 1)).add (.const 3)
  exact ((((((BitYFeasible.Small.const 3).mul x).add (.const 4)).add (.const 1)).add
    ((BitYFeasible.Small.const 1).add (((BitYFeasible.Small.const 2).mul x).add (.const 7)))).add (.const 1)).add a

end
end BitTape.Node
#print axioms BitTape.Node.run
#print axioms BitTape.Node.small_fee
