module

public import BitYProbeCountSlice

@[expose] public section

/-! The loaded packet returns callable typed tapes. The cost bound covers
construction, every finite index request, and each of the two applications
in an addressed root-word request. -/
namespace BitYProbeCount
open BitXCode BitYCost BitYFeasible NativeProbeFairBits
open NativeProbeLiteralProposal (Tape wordSize)
open NativeProbeLazyRoots (Address)
set_option maxRecDepth 7000

abbrev RTape (x d b : ℕ) :=
  RP (RF (x-x/2)) (RP (Arrow (RF b) (fun _ => RF (2^wordSize x d)))
    (Arrow (RAddr d b) (fun _ => Arrow (RF b) (fun _ => RF (2^wordSize x d)))))

def TapeCalls {x d b : ℕ} (t : Tape x d b) (v : T) (C : ℕ) : Prop :=
  ∃ idx root : T, v = .pair (num t.1.val) (.pair idx root) ∧
    (∀ j, Call idx (num j.val) (num (t.2.1 j).val) C) ∧
    ∀ a, ∃ f, Call root (addrTree a) f C ∧ ∀ j, Call f (num j.val) (num (t.2.2 a j).val) C

variable {x d b C K : ℕ} {t : Tape x d b} {v : T}

theorem TapeCalls.mono (h : TapeCalls t v C) (le : C ≤ K) : TapeCalls t v K := by
  obtain ⟨idx,root,rfl,i,r⟩ := h
  refine ⟨_,_,rfl,fun j => (i j).mono le,?_⟩
  intro a
  obtain ⟨f,hf,hj⟩ := r a
  exact ⟨f,hf.mono le,fun j => (hj j).mono le⟩

theorem TapeCalls.value (h : TapeCalls t v C) : RTape x d b t v := by
  obtain ⟨idx,root,rfl,i,r⟩ := h
  refine ⟨_,_,rfl,rfl,_,_,rfl,?_,?_⟩
  · rintro j _ rfl
    exact ⟨_,(i j).value,rfl⟩
  intro a v hv
  rw [addr_eq hv]
  obtain ⟨f,hf,hj⟩ := r a
  refine ⟨f,hf.value,?_⟩
  rintro j _ rfl
  exact ⟨_,(hj j).value,rfl⟩

structure Packet where
  l : Layout
  f : Bits l.cap

def Packet.ctx (u : Packet) := T.pair u.l.ctx (.bits (List.ofFn u.f))
def Packet.weight (u : Packet) := u.l.size

theorem packetDim : Dimensions Packet.ctx Packet.weight Packet.l :=
  Dimensions.of_ctx Small.scale (Fast.left (y:=fun u => .bits (List.ofFn u.f)) Fast.input)

theorem packetData : Fast Packet.ctx Packet.weight (fun u => .bits (List.ofFn u.f)) :=
  Fast.right (x:=fun u => u.l.ctx) Fast.input

abbrev IdxInput := (u : Packet) × Fin u.l.b
def idxCtx (z : IdxInput) := T.pair z.1.ctx (num z.2.val)
theorem packetIdx : Fast idxCtx (fun z => z.1.weight)
    (fun z => num (((z.1.l.unpack z.1.f).2.1 z.2).val)) := by
  let r := fun z : IdxInput => z.1
  have base : Fast idxCtx (fun z => z.1.weight) (fun z => z.1.ctx) :=
    Fast.left (y:=fun z => num z.2.val) Fast.input
  have j : Num idxCtx (fun z => z.1.weight) (fun z => z.2.val) :=
    Num.of_small (Small.scale.mono (by intro z; have := z.2.isLt; unfold Packet.weight Layout.size; omega))
      (Fast.right (x:=fun z => z.1.ctx) Fast.input)
  exact ((packetDim.bind r base).idx (fun z => z.1.f)
    (Fast.bind r base packetData) (fun z => z.2) j).fast

abbrev RootInput := (u : Packet) × u.l.Addr × Fin u.l.b
def rootCtx (z : RootInput) := T.pair z.1.ctx (.pair (addrTree z.2.1) (num z.2.2.val))

theorem packetRoot : Fast rootCtx (fun z => z.1.weight)
    (fun z => num (((z.1.l.unpack z.1.f).2.2 z.2.1 z.2.2).val)) := by
  let r := fun z : RootInput => z.1
  have base : Fast rootCtx (fun z => z.1.weight) (fun z => z.1.ctx) :=
    Fast.left (y:=fun z => .pair (addrTree z.2.1) (num z.2.2.val)) Fast.input
  have both : Fast rootCtx (fun z => z.1.weight) (fun z => .pair (addrTree z.2.1) (num z.2.2.val)) :=
    Fast.right (x:=fun z => z.1.ctx) Fast.input
  have j : Num rootCtx (fun z => z.1.weight) (fun z => z.2.2.val) :=
    Num.of_small (Small.scale.mono (by intro z; have := z.2.2.isLt; unfold Packet.weight Layout.size; omega))
      both.right
  exact ((packetDim.bind r base).root (fun z => z.1.f)
    (Fast.bind r base packetData) (fun z => z.2.1) both.left (fun z => z.2.2) j).fast

theorem tape_uniform : ∃ p : T, ∃ m : ℕ, ∀ (u : Packet) (c : T), ∃ v,
    Within p (.pair u.ctx c) v ((u.weight+2)^m) ∧
    TapeCalls (u.l.unpack u.f) v ((u.weight+2)^m) := by
  obtain ⟨p,_,hp,ep⟩ := (packetDim.choice Packet.f packetData).fast
  obtain ⟨q,_,⟨m,hq⟩,eq⟩ := packetIdx
  obtain ⟨z,_,⟨n,hz⟩,ez⟩ := packetRoot
  let idx := T.app (.lam q) (.mk (.fst .outer) .arg)
  let root := T.app (.lam z) (.mk (BitXCode.index 2) (.mk (BitXCode.index 1) .arg))
  have w := (Small.scale (w:=Packet.weight)).add (.const 2)
  obtain ⟨j,hj⟩ := (((hp.add (w.pow m)).add (w.pow n)).add (.const 20))
  refine ⟨.mk p (.mk (.lam idx) (.lam (.lam root))),j,?_⟩
  intro u c
  have fee := hj u
  dsimp only at fee
  let env := T.pair u.ctx c
  refine ⟨_,((ep u c).mk (Within.lam.mk Within.lam)).mono (by omega),_,_,rfl,?_,?_⟩
  · intro i
    have hi := hq ⟨u,i⟩
    dsimp only at hi
    exact Call.body ((Within.app .lam (Within.outer.left.mk Within.arg)
      (eq ⟨u,i⟩ _)).mono (by omega))
  intro a
  let ctx := T.pair (addrTree a) (.pair (.lam root) env)
  refine ⟨.pair root ctx, Call.body (Within.lam.mono (by omega)),?_⟩
  intro i
  let ρ := T.pair (num i.val) (.pair root ctx)
  have v := exact_cost (BitYTrie.frame_counted 2 u.ctx (ρ:=ρ) rfl)
  have t' := exact_cost (BitYTrie.frame_counted 1 (addrTree a) (ρ:=ρ) rfl)
  have hi := hz ⟨u,a,i⟩
  dsimp only at hi
  exact Call.body ((Within.app .lam (v.mk (t'.mk Within.arg))
    (ez ⟨u,a,i⟩ _)).mono (by omega))

end BitYProbeCount

set_option linter.hashCommand false in
#print axioms BitYProbeCount.tape_uniform
