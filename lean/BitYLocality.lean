module

public import BitXCursorHeapReady

@[expose] public section

/-! A derivation with n visits can only inspect a bounded depth of its
environment. This also covers closures received as arguments, whose body
and capture can both depend on the environment. -/
namespace BitYLocality
open BitXHeap BitXHeap.Tree BitXCode
set_option maxHeartbeats 4000000

inductive Close : ℕ → T → T → Prop where
  | zero {x y} : Close 0 x y
  | nil {n} : Close (n+1) .nil .nil
  | pair {n x y a b} : Close n x a → Close n y b → Close (n+1) (.pair x y) (.pair a b)

namespace Close
variable {m n : ℕ} {x y z : T}

theorem refl (n : ℕ) (x : T) : Close n x x := by
  induction n generalizing x with
  | zero => exact .zero
  | succ n ih => cases x with
    | nil => exact .nil
    | pair a b => exact .pair (ih a) (ih b)

theorem down (h : Close n x y) (le : m ≤ n) : Close m x y := by
  induction m generalizing n x y with
  | zero => exact .zero
  | succ m ih =>
    cases h with
    | zero => omega
    | nil => exact .nil
    | pair a b => exact .pair (ih a (by omega)) (ih b (by omega))

theorem join (a : Close n x y) {u v : T} (b : Close n u v) :
    Close n (.pair x u) (.pair y v) := (.pair a b : Close (n+1) _ _).down (by omega)

theorem split (h : Close (n+1) (.pair x y) z) :
    ∃ a b, z = .pair a b ∧ Close n x a ∧ Close n y b := by
  cases h with | pair a b => exact ⟨_,_,rfl,a,b⟩

theorem isNil (h : Close (n+1) .nil z) : z = .nil := by cases h; rfl

theorem fst (h : Close (n+1) x y) : Close n x.left y.left := by
  cases h with
  | nil => exact refl _ _
  | pair a _ => exact a

theorem snd (h : Close (n+1) x y) : Close n x.right y.right := by
  cases h with
  | nil => exact refl _ _
  | pair _ b => exact b

theorem tag {i : ℕ} (h : Close (i+1) (T.tag i) z) : z = T.tag i := by
  induction i generalizing z with
  | zero => exact h.isNil
  | succ i ih =>
    rw [T.tag] at h ⊢
    obtain ⟨a,b,rfl,ha,hb⟩ := h.split
    rw [ha.isNil,ih hb]

theorem op {i : ℕ} (h : Close (n+1) (.pair (.tag i) x) z) (hi : i+1 ≤ n) :
    ∃ a, z = .pair (.tag i) a ∧ Close n x a := by
  obtain ⟨v,a,rfl,hv,ha⟩ := h.split
  rw [(hv.down hi).tag]
  exact ⟨a,rfl,ha⟩

theorem bits (w : Word) (B : ℕ) : Close B (.bits w) (.bits (w.take B)) := by
  induction B generalizing w with
  | zero => exact .zero
  | succ B ih =>
    cases w with
    | nil => exact .nil
    | cons b t => exact .pair (refl _ _) (ih t)

theorem word {w : Word} (h : Close (w.length+2) (.bits w) z) : z = .bits w := by
  induction w generalizing z with
  | nil => exact h.isNil
  | cons b t ih =>
    change Close (t.length+2+1) (.pair (.bit b) (.bits t)) z at h
    obtain ⟨a,c,rfl,ha,hc⟩ := h.split
    have eq : a = T.bit b := by
      cases b with
      | false => exact ha.isNil
      | true =>
        change Close (t.length+1+1) (.pair .nil .nil) a at ha
        obtain ⟨u,v,rfl,hu,hv⟩ := ha.split
        rw [hu.isNil,hv.isNil]
        rfl
    rw [eq,ih hc]
    rfl

end Close

variable {p x y : T} {n : ℕ}

/-- The constant ten covers the largest opcode and its pair constructor.
The allowance m specifies the observation depth needed on the result. -/
theorem simulate (run : Counted p x y n) {m : ℕ} {p' x' : T}
    (code : Close (10*n+m) p p') (input : Close (10*n+m) x x') :
    ∃ y', Counted p' x' y' n ∧ Close m y y' := by
  induction run generalizing m p' x' with
  | literal =>
    obtain ⟨v,rfl,h⟩ := (code.down (m:=m+10) (by omega)).op (by omega)
    exact ⟨_,.literal,h.down (by omega)⟩
  | env =>
    obtain ⟨v,rfl,h⟩ := (code.down (m:=m+10) (by omega)).op (by omega)
    rw [h.isNil]
    exact ⟨_,.env,input.down (by omega)⟩
  | lam =>
    obtain ⟨v,rfl,h⟩ := (code.down (m:=m+10) (by omega)).op (by omega)
    exact ⟨_,.lam,.join (h.down (by omega)) (input.down (by omega))⟩
  | @fst _ _ _ i _ ih =>
    obtain ⟨e,rfl,h⟩ := (code.down (m:=10*i+m+10) (by omega)).op (by omega)
    obtain ⟨v,hv,cv⟩ := ih (m:=m+1) (h.down (by omega)) (input.down (by omega))
    exact ⟨_,.fst hv,cv.fst⟩
  | @snd _ _ _ i _ ih =>
    obtain ⟨e,rfl,h⟩ := (code.down (m:=10*i+m+10) (by omega)).op (by omega)
    obtain ⟨v,hv,cv⟩ := ih (m:=m+1) (h.down (by omega)) (input.down (by omega))
    exact ⟨_,.snd hv,cv.snd⟩
  | @mk _ _ _ _ _ i j _ _ ia ib =>
    obtain ⟨e,rfl,h⟩ := (code.down (m:=10*(i+j)+m+10) (by omega)).op (by omega)
    obtain ⟨a,b,rfl,ha,hb⟩ := h.split
    obtain ⟨u,hu,cu⟩ := ia (m:=m) (ha.down (by omega)) (input.down (by omega))
    obtain ⟨v,hv,cv⟩ := ib (m:=m) (hb.down (by omega)) (input.down (by omega))
    exact ⟨_,.mk hu hv,.join cu cv⟩
  | @no _ _ _ _ _ i j _ _ ic it =>
    obtain ⟨e,rfl,h⟩ := (code.down (m:=10*(i+j)+m+10) (by omega)).op (by omega)
    obtain ⟨a,b,rfl,ha,hb⟩ := h.split
    obtain ⟨u,v,rfl,hu,_⟩ := hb.split
    obtain ⟨t,ht,ct⟩ := ic (m:=1) (ha.down (by omega)) (input.down (by omega))
    obtain ⟨z,hz,cz⟩ := it (m:=m) (hu.down (by omega)) (input.down (by omega))
    rw [ct.isNil] at ht
    exact ⟨_,.no ht hz,cz⟩
  | @yes _ _ _ _ _ _ _ i j _ _ ic it =>
    obtain ⟨e,rfl,h⟩ := (code.down (m:=10*(i+j)+m+10) (by omega)).op (by omega)
    obtain ⟨a,b,rfl,ha,hb⟩ := h.split
    obtain ⟨u,v,rfl,_,hv⟩ := hb.split
    obtain ⟨t,ht,ct⟩ := ic (m:=1) (ha.down (by omega)) (input.down (by omega))
    obtain ⟨z,hz,cz⟩ := it (m:=m) (hv.down (by omega)) (input.down (by omega))
    obtain ⟨_,_,rfl,_,_⟩ := ct.split
    exact ⟨_,.yes ht hz,cz⟩
  | @app _ _ _ _ _ _ _ i j k _ _ _ fi ai bi =>
    obtain ⟨e,rfl,h⟩ := (code.down (m:=10*(i+j+k)+m+10) (by omega)).op (by omega)
    obtain ⟨f,a,rfl,hf,ha⟩ := h.split
    obtain ⟨g,hg,cg⟩ := fi (m:=10*k+m+1) (hf.down (by omega)) (input.down (by omega))
    obtain ⟨v,hv,cv⟩ := ai (m:=10*k+m) (ha.down (by omega)) (input.down (by omega))
    obtain ⟨b,c,rfl,cb,cc⟩ := cg.split
    obtain ⟨z,hz,cz⟩ := bi (m:=m) cb (.join cv (.join cb cc))
    exact ⟨_,.app hg hv hz,cz⟩

open BitXCursor.Heap (inputCode outputCode)

/-- A successful computation can be repeated on a batch of B bits.
No assumption on the program's treatment of unused bits is necessary. -/
theorem take {w : Word} {N k d B : ℕ}
    (run : Counted p (inputCode N k w) (outputCode (some (some d))) n)
    (fits : 10*n+d.size+4 ≤ B) :
    Counted p (inputCode N k (w.take B)) (outputCode (some (some d))) n := by
  have near : Close B (inputCode N k w) (inputCode N k (w.take B)) :=
    .join (.refl _ _) (.join (.refl _ _) (.bits w B))
  obtain ⟨y,run',hy⟩ := simulate run (m:=d.size+4) (.refl _ _) (near.down (by omega))
  obtain ⟨a,b,rfl,ha,hb⟩ := hy.split
  obtain ⟨c,t,rfl,hc,ht⟩ := ha.split
  have eq : c = T.bits (encode d.size d) := Close.word (by rw [encode_length]; exact hc)
  rw [hb.isNil,ht.isNil,eq] at run'
  exact run'

end BitYLocality

#print axioms BitYLocality.take
