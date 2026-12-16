module

public import BitTapeArenaExecute
public import BitTapeArenaBill
public import BitTapeArenaHop

@[expose] public section

namespace BitTape.Arena.Meter
open BitXHeap (Program Valid encode)
open BitXStop (bill)
variable {r l N k n : ℕ} {s t : BitXHeap.State r l} {P : Program r l}
    {o bs : List Bool} {d : Option ℕ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 9000

theorem metered (left : ℕ) (a : Walk P s t bs n) (v : Valid s N) (h : transcript s o) :
    ∃ w, transcript t w ∧ w.length≤o.length+n ∧
      (ctrl P).Path (some (entry s.pc)) (filled (n+left) (bank s o))
        (some (entry t.pc)) (filled left (bank t w)) bs (work s.top n+2*n) := by
  induction a generalizing o with
  | refl s =>
    refine ⟨o,h,le_rfl,?_⟩
    simp only [Arena.work,Nat.zero_mul,Nat.mul_zero,Nat.zero_add]
    exact Flow.Path.refl _ _ _
  | @work s u t n bs e _ ih =>
    have valid := v.step P
    rw [e] at valid
    obtain ⟨w,hw,len,a⟩ := work_one v h e
    obtain ⟨w',hw',len',b⟩ := ih valid.1 hw
    rw [Nat.succ_add n left]
    exact ⟨w',hw',by omega,((hop a (n+left)).trans b).mono (by have := work_succ valid.2 n; omega)⟩
  | @draw s u z t n bs e b _ ih =>
    have valid := v.step P
    rw [e] at valid
    have g : BitXHeap.Progress N s.top (if b then z else u) := by
      cases b
      · exact valid.1
      · exact valid.2
    obtain ⟨hw,a⟩ := draw_one h e b
    obtain ⟨w,hw',len',d⟩ := ih g.1 hw
    rw [Nat.succ_add n left]
    exact ⟨w,hw',by omega,((hop a (n+left)).trans d).mono (by have := work_succ g.2 n; omega)⟩


def pre (P : Program r l) :=
  ((link.subcall (init P)).draw.seq ((ctrl P).program (entry P.entry))).seq
    (link.subcall check).draw

def retain : Port r → Bool
  | none => false
  | some i => keep i

theorem pre_exec (z : ℕ) (a : Walk P (BitXHeap.start P N k) t bs n) (e : End P t z d) :
    ∃ u, (pre P).Exec (filled (n+z) (initial P N k)) u bs (bodyCost N.size k.size n+2*n) ∧
      Sweep.retain retain u=filled 0 (output r (encode N.size N) d) := by
  obtain ⟨v,top⟩ := BitXHeap.start_valid P N k
  have input := a.input v
  obtain ⟨w,h,len,p⟩ := metered z a v (o:=[]) rfl
  obtain ⟨ans,q,hz⟩ := e
  obtain ⟨u,c,hout⟩ := check_any h ans hz
  rw [input] at hout
  refine ⟨filled z u,?_,?_⟩
  · have g := (p.trans (exit P t w z ans q)).exec
    rw [List.append_nil,top] at g
    have j := ((lift_run (n+z) (init_exec P N k)).draw.seq g).seq (lift_run z c).draw
    rw [List.nil_append,List.append_nil,input,BitXHeap.encode_length] at j
    apply j.mono
    have := Verify.Finish.price_le N.size w.length
    simp only [List.length_nil] at len
    unfold bodyCost
    omega
  · funext i
    cases i with
    | none => rfl
    | some j => exact congrFun hout j

def program (P : Program r l) := (pre P).seq (Sweep.program retain).draw
def cost (x y f n : ℕ) := 2*(bodyCost x y n+2*n)+(f+y)+2

def input (P : Program r l) (N k f : ℕ) := filled f (initial P N k)
def result (r N : ℕ) (d : Option ℕ) := filled 0 (output r (encode N.size N) d)

theorem exec (P : Program r l) (N k f : ℕ) (w : List Bool) (room : f≤w.length) :
    let b := bill (BitXHeap.step P) (BitXHeap.start P N k) f w
    (program P).Exec (input P N k f) (result r N b.result) (w.take b.draws)
      (cost N.size k.size f b.paid) := by
  obtain ⟨t,z,eq,h,e⟩ := walk_bill P (BitXHeap.start P N k) f w room
  obtain ⟨m,a,u⟩ := pre_exec z h e
  rw [eq] at a
  apply a.sweep retain _ u
  intro i hi
  cases i with
  | none => change (tally f).length ≤ _; simp
  | some j =>
    change (initial P N k j).length ≤ _
    change keep j=false at hi
    cases j <;> simp [keep,initial,start,bits] at *

theorem paid (P : Program r l) (N k f : ℕ) (w : List Bool) (room : f≤w.length) :
    let b := bill (BitXHeap.step P) (BitXHeap.start P N k) f w
    (program P).Paid (input P N k f) (result r N b.result) (w.take b.draws)
      (2*cost N.size k.size f b.paid) := (exec P N k f w room).paid

end BitTape.Arena.Meter
#print axioms BitTape.Arena.Meter.paid
