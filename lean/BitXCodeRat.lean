module

public import BitXCodeIntOps
public import Init.Data.Rat.Lemmas

@[expose] public section

/-! A rational is its reduced integer numerator and positive natural
denominator. Numerical constructors perform normalization once, retaining
the gcd in a local. The proof fields of the record erase. -/
namespace BitXCode
set_option autoImplicit false
set_option maxRecDepth 16000
universe u

def rational (q : Rat) : T := .pair (integer q.num) (num q.den)
abbrev RQ : Rel Rat := fun q v => v=rational q
abbrev RQ₂ := Arrow RQ (fun _=>Arrow RQ (fun _=>RQ))
abbrev RatFrame (body ρ : T) (a b : Rat) := PairFrame body ρ (rational a) (rational b)

theorem Eval.firstRat {body ρ : T} {a b : Rat} :
    Eval (.fst .arg) (RatFrame body ρ a b) (rational a) := Eval.left .arg

theorem Eval.secondRat {body ρ : T} {a b : Rat} :
    Eval (.snd .arg) (RatFrame body ρ a b) (rational b) := Eval.right .arg

theorem binary_rat {body : T} {op : Rat→Rat→Rat}
    (proof : ∀ ρ a b, Eval body (RatFrame body ρ a b) (rational (op a b))) (ρ : T) :
    Realizes RQ₂ op (binary body) ρ := by
  apply Realizes.lam
  rintro a x rfl
  apply Realizes.lam
  rintro b y rfl
  exact ⟨_,.app .lam (.mk (Eval.left .outer) .arg) (proof _ a b),rfl⟩

theorem rat_literal (ρ : T) (q : Rat) : Realizes RQ q (.literal (rational q)) ρ :=
  ⟨_,.literal,rfl⟩

theorem rat_num (ρ : T) :
    Realizes (Arrow RQ (fun _=>RI)) Rat.num (.lam (.fst .arg)) ρ := by
  apply Realizes.lam
  rintro q x rfl
  exact ⟨_,Eval.left .arg,rfl⟩

theorem rat_den (ρ : T) :
    Realizes (Arrow RQ (fun _=>RN)) Rat.den (.lam (.snd .arg)) ρ := by
  apply Realizes.lam
  rintro q x rfl
  exact ⟨_,Eval.right .arg,rfl⟩

theorem rat_ofInt (ρ : T) :
    Realizes (Arrow RI (fun _=>RQ)) Rat.ofInt (.lam (.mk .arg (.literal (num 1)))) ρ := by
  apply Realizes.lam
  rintro q x rfl
  exact ⟨_,.mk .arg .literal,rfl⟩

def ratMkCode : T :=
  let n := T.fst (.snd (.snd (.snd (.snd .outer))))
  let d := T.fst (.snd (.snd .outer))
  .lam (.lam (.lam (.lam (.mk n d))))

theorem rat_mk (ρ : T) :
    Realizes (Arrow RI (fun n=>Arrow RN (fun d=>Arrow (Erased (d≠0)) (fun _=>
      Arrow (Erased (n.natAbs.Coprime d)) (fun _=>RQ))))) (@Rat.mk') ratMkCode ρ := by
  apply Realizes.lam
  rintro n x rfl
  apply Realizes.lam
  rintro d y rfl
  apply Realizes.lam
  intro h z _
  apply Realizes.lam
  intro c w _
  exact ⟨_,.mk (Eval.left (Eval.right (Eval.right (Eval.right (Eval.right .outer)))))
    (Eval.left (Eval.right (Eval.right .outer))),rfl⟩

def ratRecCode : T :=
  .lam (.lam (.app (.app (.app (.app (.fst .outer) (.fst .arg)) (.snd .arg))
    (.literal .nil)) (.literal .nil)))

theorem rat_rec {motive : Rat → Sort u} (R : ∀ q, Rel (motive q)) (ρ : T) :
    Realizes (Arrow (Arrow RI (fun n=>Arrow RN (fun d=>Arrow (Erased (d≠0)) (fun h=>
      Arrow (Erased (n.natAbs.Coprime d)) (fun c=>R ⟨n,d,h,c⟩))))) (fun _=>Arrow RQ R))
      (@Rat.rec motive) ratRecCode ρ := by
  apply Realizes.lam
  intro introRat v hv
  apply Realizes.lam
  rintro ⟨n,d,h,c⟩ x rfl
  obtain ⟨v1,a1,h1⟩ := hv n _ rfl
  obtain ⟨v2,a2,h2⟩ := h1 d _ rfl
  obtain ⟨v3,a3,h3⟩ := h2 h _ rfl
  obtain ⟨v4,a4,h4⟩ := h3 c _ rfl
  exact ⟨v4,a4.run (a3.run (a2.run (a1.run (Eval.left .outer) (Eval.left .arg))
    (Eval.right .arg)) .literal) .literal,h4⟩

def normalizeStep : T :=
  let n := T.fst (.fst .outer)
  let d := T.snd (.fst .outer)
  .mk (.app (.app intDivCode n) (.mk (.literal (.bit false)) .arg))
    (.app (.app divCode d) .arg)

def mkRatBody : T :=
  let n := T.fst .arg
  let d := T.snd .arg
  .branch d (.literal (rational 0)) (.app (.lam normalizeStep)
    (.app (.app gcdCode d) (.app absCode n)))

def mkRatCode := binary mkRatBody

theorem mkRat_body (ρ : T) (n : ℤ) (d : ℕ) :
    Eval mkRatBody (PairFrame mkRatBody ρ (integer n) (num d)) (rational (mkRat n d)) := by
  by_cases hz : d=0
  · subst d
    rw [Rat.mkRat_zero]
    exact .no (Eval.zero (Eval.right .arg)) .literal
  refine Eval.positive (Eval.right .arg) (by omega) ?_
  refine .app .lam (gcd_eval (Eval.right .arg) (abs_eval (Eval.left .arg))) ?_
  rw [rational,Rat.num_mkRat,Rat.den_mkRat,ite_eq_right hz,ite_eq_right hz]
  exact .mk (intDiv_eval (Eval.left (Eval.left .outer)) (Eval.wrapPos .arg))
    (div_eval (Eval.right (Eval.left .outer)) .arg)

theorem mkRat_eval {x y ρ : T} {n : ℤ} {d : ℕ} (a : Eval x ρ (integer n)) (b : Eval y ρ (num d)) :
    Eval (.app (.app mkRatCode x) y) ρ (rational (mkRat n d)) :=
  two_eval (fun cap=>mkRat_body cap n d) a b

theorem rat_mkRat (ρ : T) :
    Realizes (Arrow RI (fun _=>Arrow RN (fun _=>RQ))) mkRat mkRatCode ρ := by
  apply Realizes.lam
  rintro n x rfl
  apply Realizes.lam
  rintro d y rfl
  exact ⟨_,.app .lam (.mk (Eval.left .outer) .arg) (mkRat_body _ n d),rfl⟩

def divIntBody : T :=
  let x := T.fst .arg
  let y := T.snd .arg
  .app (.app mkRatCode (.branch (.fst y) x (.app intNegCode x))) (.app absCode y)

def divIntCode := binary divIntBody

theorem divInt_body (ρ : T) (m n : ℤ) :
    Eval divIntBody (SignedFrame divIntBody ρ m n) (rational (Rat.divInt m n)) := by
  have x := Eval.firstInt (body:=divIntBody) (ρ:=ρ) (m:=m) (n:=n)
  have y := Eval.secondInt (body:=divIntBody) (ρ:=ρ) (m:=m) (n:=n)
  cases n with
  | ofNat d =>
    change Eval _ _ (rational (Rat.divInt m (↑d : ℤ)))
    rw [Rat.divInt_ofNat]
    exact mkRat_eval (.no y.left x) (abs_eval y)
  | negSucc d =>
    change Eval _ _ (rational (Rat.divInt m (-(↑(d+1) : ℤ))))
    rw [Rat.divInt_neg',Rat.divInt_ofNat]
    exact mkRat_eval (.yes y.left (intNeg_eval x)) (abs_eval y)

theorem divInt_eval {x y ρ : T} {m n : ℤ} (a : Eval x ρ (integer m)) (b : Eval y ρ (integer n)) :
    Eval (.app (.app divIntCode x) y) ρ (rational (Rat.divInt m n)) :=
  two_eval (fun cap=>divInt_body cap m n) a b

theorem rat_divInt (ρ : T) :
    Realizes (Arrow RI (fun _=>Arrow RI (fun _=>RQ))) Rat.divInt divIntCode ρ := by
  apply Realizes.lam
  rintro m x rfl
  apply Realizes.lam
  rintro n y rfl
  exact ⟨_,.app .lam (.mk (Eval.left .outer) .arg) (divInt_body _ m n),rfl⟩

end BitXCode
set_option linter.hashCommand false in
#print axioms BitXCode.rat_rec
set_option linter.hashCommand false in
#print axioms BitXCode.rat_divInt
