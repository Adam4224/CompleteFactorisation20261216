module

public import BitTapeObserveDepth

@[expose] public section

namespace BitTape.Observe
open BitXCode (T)
open BitXHeap.Tree (Counted)
open BitYCost (Within Call)
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
variable {n d r : ℕ} {p q x y a b u v : T}

theorem observe (h : Counted p x u n)
    (prog : Near (10*n+r) p q) (env : Near (10*n+r) x y) :
    ∃ v, Counted q y v n ∧ Near r u v := by
  induction h generalizing q y r with
  | literal =>
    obtain ⟨_,_,rfl,k,t⟩ := prog.parts (by omega)
    rw [k.tag (by omega)]
    exact ⟨_,.literal,t.le (by omega)⟩
  | env =>
    obtain ⟨_,_,rfl,k,t⟩ := prog.parts (by omega)
    rw [k.tag (by omega),t.empty (by omega)]
    exact ⟨_,.env,env.le (by omega)⟩
  | lam =>
    obtain ⟨_,_,rfl,k,t⟩ := prog.parts (by omega)
    rw [k.tag (by omega)]
    exact ⟨_,.lam,(t.le (by omega)).mk (env.le (by omega))⟩
  | fst _ ih =>
    obtain ⟨_,_,rfl,k,t⟩ := prog.parts (by omega)
    rw [k.tag (by omega)]
    obtain ⟨_,g,l⟩ := ih (r:=r+1) (t.le (by omega)) (env.le (by omega))
    exact ⟨_,.fst g,l.left (by omega)⟩
  | snd _ ih =>
    obtain ⟨_,_,rfl,k,t⟩ := prog.parts (by omega)
    rw [k.tag (by omega)]
    obtain ⟨_,g,l⟩ := ih (r:=r+1) (t.le (by omega)) (env.le (by omega))
    exact ⟨_,.snd g,l.right (by omega)⟩
  | mk _ _ ih jh =>
    obtain ⟨_,_,rfl,k,t⟩ := prog.parts (by omega)
    obtain ⟨_,_,rfl,a,b⟩ := t.parts (by omega)
    rw [k.tag (by omega)]
    obtain ⟨_,g,l⟩ := ih (r:=r) (a.le (by omega)) (env.le (by omega))
    obtain ⟨_,f,m⟩ := jh (r:=r) (b.le (by omega)) (env.le (by omega))
    exact ⟨_,.mk g f,l.mk m⟩
  | no _ _ ih jh =>
    obtain ⟨_,_,rfl,k,t⟩ := prog.parts (by omega)
    obtain ⟨_,_,rfl,c,t'⟩ := t.parts (by omega)
    obtain ⟨_,_,rfl,a,b⟩ := t'.parts (by omega)
    rw [k.tag (by omega)]
    obtain ⟨_,g,l⟩ := ih (r:=1) (c.le (by omega)) (env.le (by omega))
    rw [l.empty (by omega)] at g
    obtain ⟨_,f,m⟩ := jh (r:=r) (a.le (by omega)) (env.le (by omega))
    exact ⟨_,.no g f,m⟩
  | yes _ _ ih jh =>
    obtain ⟨_,_,rfl,k,t⟩ := prog.parts (by omega)
    obtain ⟨_,_,rfl,c,t'⟩ := t.parts (by omega)
    obtain ⟨_,_,rfl,a,b⟩ := t'.parts (by omega)
    rw [k.tag (by omega)]
    obtain ⟨_,g,l⟩ := ih (r:=1) (c.le (by omega)) (env.le (by omega))
    obtain ⟨_,_,rfl,_,_⟩ := l.parts (by omega)
    obtain ⟨_,f,m⟩ := jh (r:=r) (b.le (by omega)) (env.le (by omega))
    exact ⟨_,.yes g f,m⟩
  | @app _ _ _ _ _ _ _ i j z _ _ _ ih jh kh =>
    obtain ⟨_,_,rfl,k,t⟩ := prog.parts (by omega)
    obtain ⟨_,_,rfl,a,b⟩ := t.parts (by omega)
    rw [k.tag (by omega)]
    obtain ⟨_,g,l⟩ := ih (r:=10*z+r+1) (a.le (by omega)) (env.le (by omega))
    obtain ⟨_,_,rfl,o,cap⟩ := l.parts (by omega)
    obtain ⟨_,f,m⟩ := jh (r:=10*z+r) (b.le (by omega)) (env.le (by omega))
    obtain ⟨_,c,w⟩ := kh (r:=r) (o.le (by omega)) (m.mk (l.le (by omega)))
    exact ⟨_,.app g f c,w⟩

end BitTape.Observe
#print axioms BitTape.Observe.observe
