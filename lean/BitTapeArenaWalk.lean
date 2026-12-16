module

public import BitTapeArenaJump

@[expose] public section

namespace BitTape.Arena
open BitXHeap (Program Valid logical applyAct)
variable {r l N n : ℕ} {s t u : BitXHeap.State r l} {P : Program r l} {o bs : List Bool}
set_option maxHeartbeats 2600000

inductive Walk (P : Program r l) :
    BitXHeap.State r l → BitXHeap.State r l → List Bool → ℕ → Prop where
  | refl (s : BitXHeap.State r l) : Walk P s s [] 0
  | work {s t u : BitXHeap.State r l} {n : ℕ} {bs : List Bool} (e : BitXHeap.step P s=.work 0 t)
      (rest : Walk P t u bs n) : Walk P s u bs (n+1)
  | draw {s t v u : BitXHeap.State r l} {n : ℕ} {bs : List Bool} (e : BitXHeap.step P s=.fair 0 t v) (b : Bool)
      (rest : Walk P (if b then v else t) u bs n) : Walk P s u (b::bs) (n+1)

theorem work_one (v : Valid s N) (h : transcript s o) (e : BitXHeap.step P s=.work 0 t) :
    ∃ w, transcript t w ∧ w.length≤o.length+1 ∧
      Hop P (some s.pc) (bank s o) (some t.pc) (bank t w) [] (tick s.top) := by
  unfold BitXHeap.step at e
  cases eq : P.code s.pc <;> rw [eq] at e <;> cases e
  case act a j =>
    have hz : transcript {s with pc:=j} o := h
    refine ⟨recordOut s o a,hz.act_ok a,recordOut_length s o a,?_⟩
    rw [show (applyAct logical {s with pc:=j} a).pc=j by cases a <;> rfl]
    exact go_act v o eq
  case test => exact ⟨o,h,Nat.le_succ _,go_test s o eq⟩
  case equal => exact ⟨o,h,Nat.le_succ _,go_equal v o eq⟩

theorem draw_one (h : transcript s o) (e : BitXHeap.step P s=.fair 0 t u) (b : Bool) :
    let z := if b then u else t
    transcript z o ∧ Hop P (some s.pc) (bank s o) (some z.pc) (bank z o) [b] (tick s.top) := by
  unfold BitXHeap.step at e
  cases eq : P.code s.pc <;> rw [eq] at e <;> cases e
  cases b <;> exact ⟨h,go_draw s o eq _⟩

theorem tick_mono {x y : ℕ} (le : x≤y) : tick x≤tick y := by unfold tick price; gcongr

def work (t n : ℕ) := n*tick (t+n)

theorem work_succ {x y : ℕ} (le : y≤x+1) (n : ℕ) :
    tick x + work y n ≤ work x (n+1) := by
  unfold work
  rw [Nat.succ_mul,add_comm (tick x)]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (tick_mono (by omega))) (tick_mono (by omega))

theorem Walk.realize (a : Walk P s t bs n) (v : Valid s N) (h : transcript s o) :
    ∃ w, transcript t w ∧ w.length≤o.length+n ∧
      (flow P).Path (some s.pc) (bank s o) (some t.pc) (bank t w) bs (Arena.work s.top n) := by
  induction a generalizing o with
  | refl s =>
    refine ⟨o,h,le_rfl,?_⟩
    simp only [Arena.work,Nat.zero_mul]
    exact Flow.Path.refl _ _ _
  | @work s u t n bs e _ ih =>
    have valid := v.step P
    rw [e] at valid
    obtain ⟨w,hw,len,a⟩ := work_one v h e
    obtain ⟨w',hw',len',b⟩ := ih valid.1 hw
    exact ⟨w',hw',by omega,(a.path.trans b).mono (work_succ valid.2 n)⟩
  | @draw s u z t n bs e b _ ih =>
    have valid := v.step P
    rw [e] at valid
    have g : BitXHeap.Progress N s.top (if b then z else u) := by
      cases b
      · exact valid.1
      · exact valid.2
    obtain ⟨hw,a⟩ := draw_one h e b
    obtain ⟨w,hw',len',d⟩ := ih g.1 hw
    exact ⟨w,hw',by omega,(a.path.trans d).mono (work_succ g.2 n)⟩

theorem of_steps {P : Program 32 l} {s t : BitXHeap.State 32 l}
    (a : BitXHeap.Tree.Steps P n s t) : Walk P s t [] n := by
  induction a with
  | refl => exact .refl _
  | cons e _ ih => exact .work e ih

end BitTape.Arena
#print axioms BitTape.Arena.Walk.realize
