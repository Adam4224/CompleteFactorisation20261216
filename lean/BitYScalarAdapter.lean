module

public import BitYScalarFold
public import BitXCertifiedPublic

@[expose] public section

/-! Bind the counted fold to the source interface. The zero-modulus case
uses the existing total reference tree. All reached positive moduli use
the counted forward selection and modular product. -/
namespace BitYScalar

open BitXCode BitYCost BitYPre
open BitXCode (index)
open PrivateChronological (Row)
open BitPublicFinalClock (foldRun)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 5000000

def RChron (N : ℕ) : Rel (Row N) := fun x =>
  more (more (RN x.endpoint.a) (more (RI x.endpoint.r) (fun _ => True)))
    (more (RZ N x.scalar) (fun _ => True))

abbrev RScalarRows (N : ℕ) := RL (RP RN (RChron N))

theorem scalar_rows {N : ℕ} {xs : List (ℕ×Row N)} {x : T} (h : RScalarRows N xs x) :
    RL (RP RN (ScalarRow N)) xs x := by
  induction xs generalizing x with
  | nil => exact h
  | cons a xs ih =>
    obtain ⟨r,t,rfl,hr,ht⟩ := h
    obtain ⟨key,row,rfl,hk,hs⟩ := hr
    exact ⟨_,_,rfl,⟨_,_,rfl,hk,hs.2.1⟩,ih ht⟩

abbrev RFold := Arrow RN (fun N => Arrow RN (fun _ => Arrow RN (fun _ => Arrow (RL RN) (fun _ =>
  Arrow (RScalarRows N) (fun _ => RP (RO (RZ N)) RN)))))

theorem fold_repr {N A start : ℕ} {ids : List ℕ} {rows : List (ℕ×Row N)} :
    RP (RO (RZ N)) RN (foldRun A start ids rows) (foldTree A start ids rows) :=
  ⟨_,_,rfl,option_repr (fun _ => rfl),rfl⟩

def app5 (p n a b x y : T) : T := .app (.app (.app (.app (.app p n) a) b) x) y

theorem fold_app {N A start W : ℕ} (pos : 0<N) {ids : List ℕ} {rows : List (ℕ×Row N)}
    {n a b x y is rs ρ : T} {i j k l m : ℕ}
    (hn : Within n ρ (num N) i) (ha : Within a ρ (num A) j) (hb : Within b ρ (num start) k)
    (hx : Within x ρ is l) (hy : Within y ρ rs m)
    (hi : RL RN ids is) (hr : RScalarRows N rows rs)
    (wi : ∀ q∈ids, q.size≤W) (wr : ∀ q∈rows, q.1.size≤W) :
    Within (app5 foldCode n a b x y) ρ (foldTree A start ids rows)
      (i+j+k+l+m+foldPrice N A start ids.length rows.length W+10) := by
  have out := fold_counted (A:=A) (start:=start) pos hi (scalar_rows hr) wi wr ρ
  exact (Within.app (Within.app (Within.app (Within.app (Within.app Within.lam hn Within.lam)
    ha Within.lam) hb Within.lam) hx Within.lam) hy out).mono (by omega)

def guardedFold (fallback : T) : T :=
  .branch (index 4)
    (app5 fallback (index 4) (index 3) (index 2) (index 1) .arg)
    (app5 foldCode (index 4) (index 3) (index 2) (index 1) .arg)

def mountedFold (fallback : T) : T := .lam (.lam (.lam (.lam (.lam (guardedFold fallback)))))

theorem mounted_app {N A start W : ℕ} (pos : 0<N)
    {ids : List ℕ} {rows : List (ℕ×Row N)}
    {n a b x y is rs ρ : T} {i j k l m : ℕ}
    (hn : Within n ρ (num N) i) (ha : Within a ρ (num A) j) (hb : Within b ρ (num start) k)
    (hx : Within x ρ is l) (hy : Within y ρ rs m)
    (hi : RL RN ids is) (hr : RScalarRows N rows rs)
    (wi : ∀ q∈ids, q.size≤W) (wr : ∀ q∈rows, q.1.size≤W) (fallback : T) :
    Within (app5 (mountedFold fallback) n a b x y) ρ (foldTree A start ids rows)
      (i+j+k+l+m+foldPrice N A start ids.length rows.length W+65) := by
  let body := guardedFold fallback
  let push (x b cap : T) := T.pair x (.pair b cap)
  let env := push rs body (push is (.lam body) (push (num start) (.lam (.lam body))
    (push (num A) (.lam (.lam (.lam body))) (push (num N) (.lam (.lam (.lam (.lam body)))) ρ))))
  have nn : Within (index 4) env (num N) 10 := indexed 4 rfl
  have aa : Within (index 3) env (num A) 8 := indexed 3 rfl
  have bb : Within (index 2) env (num start) 6 := indexed 2 rfl
  have xx : Within (index 1) env is 4 := indexed 1 rfl
  have yy : Within .arg env rs 2 := Within.arg
  have call := fold_app pos nn aa bb xx yy hi hr wi wr
  have test := Within.positive (a:=app5 fallback (index 4) (index 3) (index 2) (index 1) .arg) nn pos call
  exact (Within.app (Within.app (Within.app (Within.app (Within.app Within.lam hn Within.lam)
    ha Within.lam) hb Within.lam) hx Within.lam) hy test).mono (by omega)

theorem joint_width (ids : List ℕ) {X : Type} (rows : List (ℕ×X)) :
    ∃ W, (∀ q∈ids,q.size≤W) ∧ (∀ q∈rows,q.1.size≤W) := by
  have cap (xs : List ℕ) : ∃ W, ∀ q∈xs,q≤W := by
    induction xs with
    | nil => exact ⟨0,by simp⟩
    | cons q xs ih =>
      obtain ⟨W,h⟩ := ih
      refine ⟨max q W,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|h'
      · exact le_max_left _ _
      · exact (h _ h').trans (le_max_right _ _)
  obtain ⟨W,h⟩ := cap (ids.map Nat.size ++ rows.map (fun q => q.1.size))
  exact ⟨W,fun q hq => h _ (List.mem_append_left _ (List.mem_map.mpr ⟨q,hq,rfl⟩)),
    fun q hq => h _ (List.mem_append_right _ (List.mem_map.mpr ⟨q,hq,rfl⟩))⟩

theorem mounted_rule {p : T} (fallback : ∀ ρ, Realizes RFold (@foldRun) p ρ) (ρ : T) :
    Realizes RFold (@foldRun) (mountedFold p) ρ := by
  apply Realizes.lam
  rintro N nv rfl
  apply Realizes.lam
  rintro A av rfl
  apply Realizes.lam
  rintro start bv rfl
  apply Realizes.lam
  intro ids is hi
  apply Realizes.lam
  intro rows rs hr
  let body := guardedFold p
  let push (x b cap : T) := T.pair x (.pair b cap)
  let env := push rs body (push is (.lam body) (push (num start) (.lam (.lam body))
    (push (num A) (.lam (.lam (.lam body))) (push (num N) (.lam (.lam (.lam (.lam body)))) ρ))))
  have hn : Within (index 4) env (num N) 10 := indexed 4 rfl
  have ha : Within (index 3) env (num A) 8 := indexed 3 rfl
  have hb : Within (index 2) env (num start) 6 := indexed 2 rfl
  have hx : Within (index 1) env is 4 := indexed 1 rfl
  have hy : Within .arg env rs 2 := Within.arg
  by_cases zero : N=0
  · have call := ((((fallback env).app (a:=N) ⟨_,hn.value,rfl⟩).app (a:=A)
      ⟨_,ha.value,rfl⟩).app (a:=start) ⟨_,hb.value,rfl⟩).app (a:=ids) ⟨_,hx.value,hi⟩
    obtain ⟨v,ev,rep⟩ := call.app (a:=rows) ⟨_,hy.value,hr⟩
    have test : Eval (index 4) env .nil := by simpa only [zero,num_zero] using hn.value
    exact ⟨v,.no test ev,rep⟩
  · have pos := Nat.pos_of_ne_zero zero
    obtain ⟨W,wi,wr⟩ := joint_width ids rows
    have call := fold_app pos hn ha hb hx hy hi hr wi wr
    exact ⟨_,Eval.positive hn.value pos call.value,fold_repr⟩

def mountedFoldCode := mountedFold XPrograms.code.BitPublicFinalClock.foldRun

theorem fold_rule (ρ : T) : Realizes RFold (@foldRun) mountedFoldCode ρ :=
  mounted_rule XPrograms.correct.BitPublicFinalClock.foldRun ρ

end
end BitYScalar

#print axioms BitYScalar.fold_rule
#print axioms BitYScalar.mounted_app
