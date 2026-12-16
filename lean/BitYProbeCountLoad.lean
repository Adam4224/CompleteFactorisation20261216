module

public import BitYProbeCountTape

@[expose] public section

/-! Construction of the packed-tape reader. A short input and a complete
packet receive the same upper bound. -/
namespace BitYProbeCount
open BitXCode BitYCost BitYFeasible NativeProbeFairBits
open NativeProbeLiteralProposal (Tape)
set_option maxRecDepth 6000

def Loaded {x d b : ℕ} (K : ℕ) :
    Option (Tape x d b × List Bool) → T → Prop
  | none,v => v = .nil
  | some (t,tail),v => ∃ u, v = .pair (.pair u (.bits tail)) .nil ∧ TapeCalls t u K

theorem Loaded.mono {x d b K K' : ℕ} {r : Option (Tape x d b × List Bool)} {v : T}
    (h : Loaded K r v) (le : K ≤ K') : Loaded K' r v := by
  rcases r with _ | ⟨a,t⟩
  · exact h
  obtain ⟨u,hv,hu⟩ := h
  exact ⟨u,hv,hu.mono le⟩

theorem Loaded.value {x d b K : ℕ} {r : Option (Tape x d b × List Bool)} {v : T}
    (h : Loaded K r v) : RO (RP (RTape x d b) (RL RB)) r v := by
  rcases r with _ | ⟨a,t⟩
  · exact h
  obtain ⟨u,rfl,hu⟩ := h
  exact ⟨_,rfl,_,_,rfl,hu.value,bool_bits t⟩

structure Spec where
  N : ℕ
  n : ℕ
  prec : ℕ
  pos : 0 < prec^8

namespace Spec

def layout (s : Spec) : Layout := ⟨s.prec^8,s.n+2,s.N.size^2,s.pos,by omega⟩
def size (s : Spec) := s.N.size+s.n+s.prec
def ctx (s : Spec) := T.pair (num s.N) (.pair (num s.n) (num s.prec))

theorem dims : Dimensions ctx size layout := by
  have sn : Small size Spec.n := Small.scale.mono (by intro s; unfold size; omega)
  have sN : Small size (fun s => s.N.size) := Small.scale.mono (by intro s; unfold size; omega)
  have sp : Small size Spec.prec := Small.scale.mono (by intro s; unfold size; omega)
  have hN : Num ctx size Spec.N :=
    ⟨sN,Fast.left (y:=fun s => .pair (num s.n) (num s.prec)) Fast.input⟩
  have pair : Fast ctx size (fun s => .pair (num s.n) (num s.prec)) :=
    Fast.right (x:=fun s => num s.N) Fast.input
  exact ⟨((sp.pow 8).add (sn.add (.const 2))).add (sN.pow 2),
    (Num.of_small sp pair.right).power 8,(Num.of_small sn pair.left).add (.const 2),
    hN.size.power 2⟩

def actual (s : Spec) (bits : List Bool) :=
  (BitProbePackedReader.read s.layout.cap bits).map fun z => (s.layout.unpack z.1,z.2)

end Spec

def loaded (p : T) : T :=
  .branch .arg (.literal .nil)
    (.mk (.mk (.app (.lam p) (.mk (.fst (.fst (.fst .outer))) (.fst .arg))) (.snd .arg))
      (.literal .nil))

def load (p : T) : T :=
  .app (.lam (loaded p)) (.app (.lam gather)
    (.mk (.snd (.fst .arg)) (.mk (.snd .arg) (.literal .nil))))

def run (prep p : T) : T :=
  .app (.lam (load p)) (.mk (.app (.lam prep) (.fst .arg)) (.snd .arg))

theorem run_uniform : ∃ code : T, ∃ m : ℕ, ∀ (s : Spec) (bits : List Bool) (c : T), ∃ v,
    Within code (.pair (.pair s.ctx (.bits bits)) c) v ((s.size+2)^m) ∧
    Loaded ((s.size+2)^m) (s.actual bits) v := by
  obtain ⟨prep,_,fee,ep⟩ := Spec.dims.ctx.pair Spec.dims.cap.fast
  obtain ⟨p,j,execute⟩ := tape_uniform
  have lim := Spec.dims.smallCap
  have read := (lim.mul (((Small.const 15).mul lim.bits).add (.const 50))).add (.const 13)
  have calls := (Spec.dims.size.add (.const 2)).pow j
  obtain ⟨m,hm⟩ := ((fee.add read).add calls).add (.const 64)
  refine ⟨run prep p,m,?_⟩
  intro s bits c
  have budget := hm s
  dsimp only at budget
  let env := T.pair (.pair s.ctx (.bits bits)) c
  let data := T.pair s.layout.ctx (num s.layout.cap)
  let ctx := T.pair (.pair data (.bits bits)) (.pair (load p) env)
  have ready := Within.mk (Within.app .lam Within.arg.left (ep s (.pair prep env))) Within.arg.right
    (x:=data) (y:=.bits bits)
  have r := gather_count s.layout.cap bits [] ctx
  rw [← read_eq_gather] at r
  have g := Within.app Within.lam
    (Within.arg.left.right.mk (Within.arg.right.mk .literal)) r
  unfold Spec.actual
  rcases eq : BitProbePackedReader.read s.layout.cap bits with _ | ⟨f,t⟩
  · rw [eq,prepared] at g
    refine ⟨_,(Within.app .lam ready (Within.app .lam g
      (Within.no Within.arg .literal))).mono ?_,rfl⟩
    unfold readFee
    omega
  rw [eq,prepared] at g
  let sub := T.pair (.pair (.bits (List.ofFn f)) (.bits t)) (.pair (loaded p) ctx)
  obtain ⟨v,ev,hv⟩ := execute ⟨s.layout,f⟩ (.pair p sub)
  have call := Within.app .lam (Within.outer.left.left.left.mk Within.arg.left) ev
  have endRun := Within.yes Within.arg ((call.mk Within.arg.right).mk (Within.literal (y:=.nil)))
    (a:=.literal .nil)
  refine ⟨_,(Within.app .lam ready (Within.app .lam g endRun)).mono ?_,
    v,rfl,hv.mono ?_⟩
  · dsimp only [readFee,Packet.weight]
    omega
  · dsimp only [Packet.weight]
    omega

end BitYProbeCount

set_option linter.hashCommand false in
#print axioms BitYProbeCount.run_uniform
