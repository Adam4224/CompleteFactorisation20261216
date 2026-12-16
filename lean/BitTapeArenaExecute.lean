module

public import BitTapeArenaFinish
public import BitTapeArenaBoot
public import BitTapeDrawSweep
public import BitXStop

@[expose] public section

namespace BitTape.Arena
open BitXHeap (Program encode)
open BitXStop (Path coins)
variable {r l N k n : ℕ} {s t : BitXHeap.State r l} {P : Program r l}
    {tr : List (Option Bool)} {bs : List Bool} {d : Option ℕ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 7000

theorem of_path (a : Path (BitXHeap.step P) s tr d) :
    ∃ t, Walk P s t (coins tr) tr.length ∧ BitXHeap.step P t=.halt d := by
  induction a with
  | halt e => exact ⟨_,.refl _,e⟩
  | work e _ ih =>
    obtain ⟨t,h,z⟩ := ih
    exact ⟨t,.work e h,z⟩
  | fair b e _ ih =>
    obtain ⟨t,h,z⟩ := ih
    exact ⟨t,.draw e b h,z⟩

theorem Walk.input (a : Walk P s t bs n) (v : BitXHeap.Valid s N) : t.input=encode N.size N := by
  induction a with
  | refl => exact v.input
  | work e _ ih =>
    have h := v.step P
    rw [e] at h
    exact ih h.1
  | draw e b _ ih =>
    have h := v.step P
    rw [e] at h
    cases b
    · exact ih h.1.1
    · exact ih h.2.1

theorem terminal (e : BitXHeap.step P t=.halt d) :
    ∃ ans : Bool, P.code t.pc=(if ans then .answer else .fail) ∧
      d=(if ans then t.out.finish t.input else none) := by
  unfold BitXHeap.step at e
  cases eq : P.code t.pc <;> rw [eq] at e <;> cases e
  case fail => exact ⟨false,rfl,rfl⟩
  case answer => exact ⟨true,rfl,rfl⟩

def body (P : Program r l) :=
  ((init P).draw.seq ((flow P).program P.entry)).seq check.draw

def bodyCost (x y n : ℕ) := Boot.price x y + work (x+y) n + 12*(x+1)^2+n+9

theorem body_exec (a : Walk P (BitXHeap.start P N k) t bs n)
    (e : BitXHeap.step P t=.halt d) :
    ∃ u, (body P).Exec (initial P N k) u bs (bodyCost N.size k.size n) ∧
      Sweep.retain keep u=output r (encode N.size N) d := by
  obtain ⟨v,top⟩ := BitXHeap.start_valid P N k
  have input := a.input v
  obtain ⟨o,h,len,p⟩ := a.realize v (o:=[]) rfl
  obtain ⟨ans,q,z⟩ := terminal e
  obtain ⟨u,c,hout⟩ := check_any h ans z
  rw [input] at hout
  refine ⟨u,?_,hout⟩
  have g := (p.trans (go_halt t o ans q).path).exec
  rw [List.append_nil,top] at g
  have j := ((init_exec P N k).draw.seq g).seq c.draw
  rw [List.nil_append,List.append_nil,input,BitXHeap.encode_length] at j
  apply j.mono
  have := Verify.Finish.price_le N.size o.length
  simp only [List.length_nil] at len
  unfold bodyCost
  omega

def program (P : Program r l) := (body P).seq (Sweep.program keep).draw

def cost (x y n : ℕ) := 2*bodyCost x y n+y+2

theorem exec (a : Path (BitXHeap.step P) (BitXHeap.start P N k) tr d) :
    (program P).Exec (initial P N k) (output r (encode N.size N) d) (coins tr)
      (cost N.size k.size tr.length) := by
  obtain ⟨t,h,e⟩ := of_path a
  obtain ⟨m,b,eq⟩ := body_exec h e
  apply b.sweep keep _ eq
  intro i hi; cases i <;> simp [keep,initial,start,bits] at *

theorem paid (a : Path (BitXHeap.step P) (BitXHeap.start P N k) tr d) :
    (program P).Paid (initial P N k) (output r (encode N.size N) d) (coins tr)
      (2*cost N.size k.size tr.length) := (exec a).paid

end BitTape.Arena
#print axioms BitTape.Arena.paid
