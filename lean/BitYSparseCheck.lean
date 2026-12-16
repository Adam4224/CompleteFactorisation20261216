module

public import BitYSparseSeek

@[expose] public section

/-! A counted closed adapter for the entire marked dependency check,
including short-circuiting and the final binary sparse multiplication. -/
namespace BitYSparseCode
open BitXCode BitYCost
open BitSparseCorePrice (Packed Vector)
open SparseBitPolynomial (Word)
open SparseSupportTranspose (Table)
open SparseSequentialProducts (edges)
open BitSparsePaidVector (matrix diag advance)
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 22000

variable {m c n w : ℕ} {x y z t ρ : T} {f : Word}

open BitSparsePaidValidation (binRow binMatrix fieldZero binZero)
open BitSparsePaidScan (zero)
open BitSparsePaidFold (charge Paid)
open BitSparseIndexed (tabulate keyed)
variable {B i j k l : ℕ} {p q r s : T}
open BitSparsePaidCheck (check Budget)
variable {v : Vector m w} {d : Fin w} {bw : Table c (List (Fin m))} {a : Fin m}

def guardCode (p q : T) : T :=
  .branch p (flag false) (.branch q (flag true) (flag false))

theorem guard_eval {a b : Bool} (ea : Within p ρ (.bit a) i) (eb : Within q ρ (.bit b) j) :
    Within (guardCode p q) ρ (.bit (a && !b)) (i+j+3) := by
  cases a
  · exact (ea.no .literal).mono (by omega)
  cases b
  · exact (ea.yes (eb.no .literal)).mono (by omega)
  · exact (ea.yes (eb.yes .literal)).mono (by omega)

def checkSum : T := plus (plus (fee (index 2)) (fee (index 1))) (fee .arg)
def checkBranch : T :=
  .branch (guardCode (.fst (index 1)) (.fst .arg))
    (receipt (lit 0) (plus checkSum (lit 4)))
    (walk seekBody (index 3) checkSum)
def checkMark : T := .app (.lam checkBranch)
  (zeroCode (argW (index 2)) (get (argV (index 2)) (argA (index 2))))
def checkField : T := .app (.lam checkMark)
  (fieldCode (argC (index 1)) (argW (index 1)) (.fst .arg))
def checkBody : T := .app (.lam checkField)
  (matrixCall (argC .arg) (argM .arg) (argW .arg) (argB .arg) (argV .arg))

def checkCost (m c S w : ℕ) :=
  let B := Budget m c S w
  matrixCost c m w S+fieldCost c w+zeroCost w+22*m.size+seekCost m c S w B+3*tick B+212

theorem check_body (h : Registered bw a v x) (ρ : T) :
    Checked checkBody (push x checkBody ρ) (checkFull bw a v)
      (checkCost m c (edges bw.get).length w) := by
  let mat := matrix bw v
  let test := fieldZero mat.value
  let mark := zero (v.get a)
  let n := mat.work+test.work+mark.work
  let B := Budget m c (edges bw.get).length w
  have ok : (checkFull bw a v).2≤B := by
    rw [←check_model]
    exact (check bw a v).fits
  let env := push x checkBody ρ
  have s : Within .arg env x 2 := Within.arg
  obtain ⟨u,eu,hu,cu⟩ := matrix_eval h.hb h.hv (h.ec s) (h.em s) (h.ew s)
    s.snd.fst s.snd.snd
  rw [←(matrix bw v).agrees] at hu
  let fenv := push u checkField env
  have cap := idx 1 x (env:=fenv) rfl
  have field := field_counted hu (h.ec cap) (h.ew cap) Within.arg.fst
  let ft := paid (.bit test.value) test.work
  let menv := push ft checkMark fenv
  have first := idx 2 x (env:=menv) rfl
  obtain ⟨d,ed,hd⟩ := get_eval h.hv first.snd.snd a (h.ea first)
  have marked := zero_counted hd (h.ew first) ed
  let mt := paid (.bit mark.value) mark.work
  let out := push mt checkBranch menv
  have et := idx 1 ft (env:=out) rfl
  have mm := (idx 2 u (env:=out) rfl).snd.fst
  rw [cu] at mm
  have cond := guard_eval (a:=test.value) (b:=mark.value) et.left Within.arg.left
  have bill (le : n≤B) : Within checkSum out (num n) (22+2*tick B) := by
    have sub := plusB mm et.right.left (show mat.work+test.work≤B by unfold n at le; omega)
    exact (plusB sub Within.arg.right.left le).mono (by omega)

  change (if test.value && !mark.value then seekCheck bw a v n else (none,n+4)).2≤B at ok
  change Checked _ _ (if test.value && !mark.value then seekCheck bw a v n else (none,n+4)) _
  cases e : test.value && !mark.value with
  | false =>
    rw [e] at cond ok
    simp only [Bool.false_eq_true,ite_false] at ok ⊢
    have ret := paid_eval (Within.literal (y:=.nil)) (plusB (bill (by omega)) .literal ok)
    refine ⟨.nil,(Within.lam.app eu (Within.lam.app field (Within.lam.app marked
      (cond.no ret)))).mono ?_,rfl⟩
    dsimp only [checkCost,B]
    omega
  | true =>
    rw [e] at cond ok
    simp only [ite_true] at ok ⊢
    obtain ⟨le,r,er,hr⟩ := seek_counted h ok out
    have tail := Within.lam.app ((idx 3 x (env:=out) rfl).mk (bill le)) er
    refine ⟨r,(Within.lam.app eu (Within.lam.app field (Within.lam.app marked
      (cond.yes tail)))).mono ?_,hr⟩
    dsimp only [checkCost,B]
    omega

def checkArgs (m c w bw a v : T) := T.mk (.mk (.mk m c) (.mk w a)) (.mk bw v)
def checkCode (m c w bw a v : T) := T.app (.lam checkBody) (checkArgs m c w bw a v)

theorem check_counted {u g : T} {o b : ℕ}
    (hb : RSupport c m bw x) (hv : RVector m w v y)
    (em : Within p ρ (num m) i) (ec : Within q ρ (num c) j) (ew : Within r ρ (num w) k)
    (eb : Within s ρ x l) (ea : Within u ρ (num a.val) o) (ev : Within g ρ y b) :
    ∃ t,Within (checkCode p q r s u g) ρ (paid t (check bw a v).work)
        (i+j+k+l+o+b+checkCost m c (edges bw.get).length w+7) ∧
      RO BinaryRows (check bw a v).value t := by
  let args := T.pair (.pair (.pair (num m) (num c)) (.pair (num w) (num a.val))) (.pair x y)
  have h : Registered bw a v args := ⟨rfl,rfl,rfl,rfl,hb,hv⟩
  have out := check_body h ρ
  rw [←check_model] at out
  obtain ⟨t,et,ht⟩ := out
  exact ⟨_,(Within.lam.app (((em.mk ec).mk (ew.mk ea)).mk (eb.mk ev)) et).mono (by omega),ht⟩

def closeCheck : T := checkCode (index 5) (index 4) (index 3) (index 2) (index 1) .arg

theorem closeCheck_correct (hb : RSupport c m bw x) (hv : RVector m w v y)
    (em : Within (index 5) ρ (num m) 12) (ec : Within (index 4) ρ (num c) 10)
    (ew : Within (index 3) ρ (num w) 8) (eb : Within (index 2) ρ x 6)
    (ea : Within (index 1) ρ (num a.val) 4) (ev : Within .arg ρ y 2) :
    Realizes (RR (RO BinaryRows)) (check bw a v) closeCheck ρ := by
  obtain ⟨_,et,ht⟩ := check_counted (a:=a) hb hv em ec ew eb ea ev
  exact ⟨_,et.value,ht,rfl,rfl,rfl,trivial⟩

end BitYSparseCode
open BitYSparseCode BitXCode
set_option autoImplicit false

def YPrograms.code.BitSparsePaidCheck.check : T :=
  .lam (.lam (.lam (.lam (.lam (.lam closeCheck)))))

theorem YPrograms.correct.BitSparsePaidCheck.check (ρ : T) :
    Realizes (Arrow RN fun {m}=>Arrow RN fun {c}=>Arrow RN fun {w}=>
      Arrow (RSupport c m) fun _bw=>Arrow (RF m) fun _i=>Arrow (RVector m w) fun _z=>
        RR (RO BinaryRows))
      (@_root_.BitSparsePaidCheck.check) YPrograms.code.BitSparsePaidCheck.check ρ := by
  apply Realizes.lam
  rintro m _ rfl
  apply Realizes.lam
  rintro c _ rfl
  apply Realizes.lam
  rintro w _ rfl
  apply Realizes.lam
  intro bw x hx
  apply Realizes.lam
  rintro i _ rfl
  apply Realizes.lam
  intro z y hy
  apply closeCheck_correct (a:=i) hx hy
  all_goals first | exact idx _ _ rfl | exact BitYCost.Within.arg

set_option linter.hashCommand false in
#print axioms YPrograms.correct.BitSparsePaidCheck.check
