module

public import BitTapePickRewind

@[expose] public section

namespace BitTape.Pick
open ScaleRun (maskRow)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 16384
variable {X : Type}

namespace Filter

theorem walk (W : ℕ) (id : X → Option ℕ) (f : X → List Bool)
    (xs : List X) (rs : List (ℕ × ZMod 2)) (s r i : L) :
    let data := archive W id f xs
    let got := chosen xs rs
    Runs rule .test (bank (tags rs) data [] [] s r i)
      .done (setup [] (s.reverse++data) (r.reverse++bodies f got)
        (i.reverse++batch W (got.filterMap id)))
      (2*rs.length+5*xs.length+5*data.length+s.length+r.length+i.length+5) := by
  dsimp only
  induction xs generalizing rs s r i with
  | nil =>
    have h := exit (tags rs) [] s r i (.inr rfl)
    simp only [tags_length] at h
    simp [chosen,archive,bodies,batch] at h ⊢
    exact h.mono (by omega)
  | cons x xs ih =>
    cases rs with
    | nil =>
      have h := exit [] (archive W id f (x::xs)) s r i (.inl rfl)
      rw [show chosen (x::xs) ([] : List (ℕ × ZMod 2))=[] by simp [chosen]]
      simp only [List.filterMap_nil,bodies,List.flatMap_nil,batch,List.append_nil]
      exact h.mono (by simp only [List.length_nil];omega)
    | cons z rs =>
      let b := decide (z.2=1)
      let y := record W (id x) (f x)
      let a := archive W id f xs
      have h := one b W (id x) (f x) (tags rs) a s r i
      have u := ih rs (y.reverse++s) (keep b (maskRow (f x)) r) (keep b (emit W (id x)) i)
      have er := keep_len b (maskRow (f x)) r
      have ei := keep_len b (emit W (id x)) i
      have eq := emit_len W (id x)
      have k := h.trans u
      have zrun := k.mono (b := 2*(z::rs).length+5*(x::xs).length+5*(y++a).length+
          s.length+r.length+i.length+5) (by
        simp only [List.length_cons,List.length_append,List.length_reverse,y,a,record]; omega)
      have eqi : batch W ((x::chosen xs rs).filterMap id) =
          emit W (id x)++batch W ((chosen xs rs).filterMap id) := by
        rw [List.filterMap_cons]
        cases id x <;> rfl
      rw [show tags (z::rs)=.bit b::.last::tags rs from rfl]
      by_cases hz : z.2=1
      · have hit : chosen (x::xs) (z::rs)=x::chosen xs rs := by simp [chosen,hz]
        rw [hit,eqi,show bodies f (x::chosen xs rs)=maskRow (f x)++bodies f (chosen xs rs) from rfl]
        simp only [b,decide_eq_true hz,keep,ite_true,List.reverse_append,List.reverse_reverse,
          List.append_assoc] at zrun
        rw [show b=true from decide_eq_true hz]
        exact zrun
      · have miss : chosen (x::xs) (z::rs)=chosen xs rs := by simp [chosen,hz]
        rw [miss]
        simp only [b,decide_eq_false hz,keep,Bool.false_eq_true,ite_false,List.reverse_append,
          List.reverse_reverse,List.append_assoc] at zrun
        rw [show b=false from decide_eq_false hz]
        exact zrun

def price (q n size : ℕ) := 2*q+5*n+5*size+5

theorem run (W : ℕ) (id : X → Option ℕ) (f : X → List Bool)
    (xs : List X) (rs : List (ℕ × ZMod 2)) :
    let data := archive W id f xs
    let got := chosen xs rs
    Runs rule .test (setup (tags rs) data [] []) .done
      (setup [] data (bodies f got) (batch W (got.filterMap id))) (price rs.length xs.length data.length) :=
  walk W id f xs rs [] [] []

end Filter
end BitTape.Pick
#print axioms BitTape.Pick.Filter.run
